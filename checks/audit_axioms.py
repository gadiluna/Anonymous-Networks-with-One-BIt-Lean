#!/usr/bin/env python3
"""Rebuild the project and audit every local theorem's transitive axioms.

Run from any directory with `python3 checks/audit_axioms.py`.
Only Lean's standard propext, Classical.choice, and Quot.sound are allowed.
The emitted Lean file and logs are kept in the project for inspection.
"""
import hashlib
import json
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parents[1]
VERIFY = ROOT / "verification"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def command(args, log):
    proc = subprocess.run(args, cwd=ROOT, text=True, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT)
    (VERIFY / log).write_text(proc.stdout)
    if proc.returncode:
        raise SystemExit(proc.stdout)
    return proc.stdout


def main():
    VERIFY.mkdir(exist_ok=True)
    catalog, hashes = [], {}
    for path in sorted((ROOT / "OneBit").glob("*.lean")):
        if path.name == "AxiomAudit.lean":
            continue
        source = path.read_text()
        scopes = []
        comment_depth = 0
        for line, original in enumerate(source.splitlines(), 1):
            # Track Lean's nested block comments before inspecting commands.
            code, cursor = [], 0
            while cursor < len(original):
                pair = original[cursor:cursor + 2]
                if pair == "/-":
                    comment_depth += 1
                    cursor += 2
                elif pair == "-/" and comment_depth:
                    comment_depth -= 1
                    cursor += 2
                elif not comment_depth and pair == "--":
                    break
                else:
                    if not comment_depth:
                        code.append(original[cursor])
                    cursor += 1
            text = "".join(code)
            if re.search(r"\b(sorry|admit|axiom|native_decide|unsafe)\b", text):
                raise SystemExit(f"Forbidden proof escape in {path}:{line}: {text}")
            scope = re.match(r"^namespace\s+(\S+)", text)
            if scope:
                scopes.append(("namespace", scope.group(1)))
                continue
            if re.match(r"^(?:noncomputable\s+)?section(?:\s|$)", text):
                scopes.append(("section", ""))
                continue
            if re.match(r"^end(?:\s|$)", text):
                if not scopes:
                    raise SystemExit(f"Unmatched end in {path}:{line}")
                scopes.pop()
                continue
            match = re.match(r"(?:@\[[^\n]+\]\s*)?(?:theorem|lemma)\s+(«[^»]+»|[\w.]+)", text)
            if match:
                namespace = ".".join(name for kind, name in scopes if kind == "namespace")
                prefix = namespace + "." if namespace else ""
                catalog.append({"name": prefix + match.group(1).strip("«»"),
                                "lean_name": prefix + match.group(1),
                                "file": str(path.relative_to(ROOT)), "line": line})
        hashes[str(path.relative_to(ROOT))] = hashlib.sha256(path.read_bytes()).hexdigest()
    for relative in ["OneBit.lean", "lakefile.toml", "lake-manifest.json",
                     "lean-toolchain", "checks/audit_axioms.py", "checks/Environment.lean",
                     "COVERAGE.md"]:
        hashes[relative] = hashlib.sha256((ROOT / relative).read_bytes()).hexdigest()
    modules = {name[:-5].replace("/", ".") for name in hashes if name.startswith("OneBit/")}
    imports = set(re.findall(r"^import (OneBit\.\w+)$", (ROOT / "OneBit.lean").read_text(), re.M))
    if modules != imports:
        raise SystemExit("Module coverage mismatch: " + repr(modules ^ imports))
    guide = (ROOT / "COVERAGE.md").read_text()
    links = re.findall(r"\[\x60([\w.]+)\x60\]\((OneBit/\w+\.lean)\)", guide)
    declarations = {(item["name"], item["file"]) for item in catalog}
    for name, file in links:
        if ("OneBit." + name, file) not in declarations:
            raise SystemExit(f"Unresolved guide reference: {name} in {file}")
    numbers = re.findall(r"^\| (?:Theorem|Lemma|Remark|Corollary) (\d+\.\d+) \| (.*)$",
                         guide, re.M)
    expected_numbers = [f"{i}.{j}" for i, count in [(3, 3), (4, 3), (5, 7)]
                        for j in range(1, count + 1)]
    if [n for n, _ in numbers] != expected_numbers or any(
        not re.search(r"\[\x60[\w.]+\x60\]\(OneBit/\w+\.lean\)", row) for _, row in numbers
    ):
        raise SystemExit("Incomplete numbered result index")
    (VERIFY / "theorems.json").write_text(json.dumps(catalog, indent=2) + "\n")
    audit = ROOT / "OneBit" / "AxiomAudit.lean"
    audit.write_text("import OneBit\n\n-- Generated from all local theorem declarations.\n" +
                     "".join("#print axioms " + x["lean_name"] + "\n" for x in catalog))
    command(["lake", "build"], "build.log")
    environment = command(["lake", "env", "lean", "-DwarningAsError=true",
                           "checks/Environment.lean"], "environment.log")
    env_count = re.search(r"Audited (\d+) theorems", environment)
    if not env_count or int(env_count[1]) < len(catalog):
        raise SystemExit("Incomplete environment audit")
    output = command(["lake", "env", "lean", "OneBit/AxiomAudit.lean"], "axioms.log")
    checked, used = set(), set()
    for match in re.finditer(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", output):
        name, axioms = match.groups()
        checked.add(name.replace("«", "").replace("»", ""))
        used.update(x.strip() for x in axioms.split(",") if x.strip())
    for name in re.findall(r"'([^']+)' does not depend on any axioms", output):
        checked.add(name.replace("«", "").replace("»", ""))
    expected = {x["name"] for x in catalog}
    if checked != expected:
        raise SystemExit("Audit coverage mismatch: " + repr(expected.symmetric_difference(checked)))
    if used - ALLOWED:
        raise SystemExit("Unexpected axioms: " + repr(used - ALLOWED))
    # Ensure the source snapshot has not changed during checking.
    for relative, digest in hashes.items():
        if hashlib.sha256((ROOT / relative).read_bytes()).hexdigest() != digest:
            raise SystemExit("Source changed during audit: " + relative)
    result = {"status": "passed", "theorems_and_lemmas": len(catalog),
              "numbered_results_indexed": len(numbers), "guide_links": len(links),
              "environment_including_generated": int(env_count[1]),
              "proof_modules": sum(path.startswith("OneBit/") for path in hashes),
              "axioms_used": sorted(used), "source_sha256": hashes,
              "lean_version": subprocess.check_output(["lake", "env", "lean", "--version"],
                                                       cwd=ROOT, text=True).strip()}
    (VERIFY / "summary.json").write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({k: v for k, v in result.items() if k != "source_sha256"}, indent=2))


if __name__ == "__main__":
    main()
