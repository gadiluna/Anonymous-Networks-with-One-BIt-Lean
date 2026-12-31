# Computing in Anonymous Dynamic Networks with One-Bit Communications

Lean 4 proofs and an exact C++ simulator for the paper by Thibaut Blanc, Giuseppe Antonio Di Luna and Giovanni Viglietta.

In each synchronous round every agent broadcasts one bit and learns how many neighbors sent each bit. The connected undirected graph can change at every round. A one-bit cut test supplies a linear equation in the unknown class sizes. The algorithm chooses the cut so that the new equation increases the rank even if the classes split.

The [proof guide](COVERAGE.md) maps all 13 numbered results of the journal manuscript to Lean declarations. It also covers the local reductions, the comparison of bounds for different input sizes, and the distinction between the two arithmetic implementations. This repository concerns the manuscript with a known upper bound on the population for the terminating algorithms. Other versions of the paper may include additional results.

## Verification snapshot

The [audit record](audit.json) covers **701 explicitly named theorems and lemmas in 58 proof modules**. This count includes supporting lemmas. The independent namespace check also inspects Lean-generated theorems. Both checks accept only the standard axioms listed below.

The simulator regression suite covers 2,500 exact-basis instances, 75 paired literal and macro runs, and eight tests of the campaign runner. These checks are independent of the mathematical proof audit.

## Verify the proofs

Use Git, Python 3.10 or later and [Elan](https://github.com/leanprover/elan). The toolchain file selects Lean 4.32.0. The Lake manifest pins mathlib and its dependencies. Run these commands from the repository root.

```sh
lake exe cache get
python3 checks/audit_axioms.py
```

The first command downloads the mathlib cache. The second runs the strict build, checks that the proof guide references existing declarations, and audits transitive axioms both in the Lean environment and for each indexed theorem. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. The script saves the declaration index, source hashes and logs under `verification/`. This directory is generated locally.

To replay the compiled modules with Lean's kernel, run the following command after the build. Limiting parallelism reduces peak memory use.

```sh
LEAN_NUM_THREADS=2 lake env leanchecker --verbose OneBit
```

## Run the simulator

Install a C++17 compiler, Make, the GMP development libraries including the C++ bindings, and Python 3.10 or later. On Debian or Ubuntu the required packages include `g++`, `make`, `libgmp-dev` and `python3`. See the [simulator guide](simulator/README.md) for Homebrew flags, graph families, trace output and resumable campaigns.

```sh
cd simulator
make test
python3 tests/test_campaign.py
./onebit_sim --n 8 --seed 17 --graph adaptive_ring \
  --inputs skewed --q 3 --bits 16 --u-mult 1 \
  --leaders 1 --task multiset --mode literal --audit full
```

The example runs all 4,060 communication rounds and recovers a population of eight. Literal mode executes each broadcast round. Macro mode uses the proven subroutine contracts to advance the logical clock. The tests compare the modes and validate the solver with an independent rational implementation. The C++ program is tested separately from the Lean proofs.

An additional Python model checks finite instances with exact arithmetic. For a small exhaustive run plus random dynamic executions, use this command from the repository root.

```sh
python3 checks/finite_checks.py --max-n 5 --processes 4 --random-runs 2000
```

## Where to start

- [Input Set lower bound](OneBit/InputSetLowerBound.lean) and [frequency space](OneBit/FrequencySpace.lean)
- [Local one-bit execution of DistinctValues](OneBit/DistinctExecution.lean)
- [Progress sets](OneBit/Algebra.lean) and [ordered rational selection](OneBit/RationalEliminationRREF.lean)
- [Physical frequency protocol](OneBit/FrequencyCommunication.lean) and [multiset and counting protocols](OneBit/MultisetCommunication.lean)
- [Simulator source](simulator/onebit_sim.cpp) and [regression tests](simulator/tests/)
