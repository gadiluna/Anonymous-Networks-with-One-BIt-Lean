# Exact simulator for the one-bit algorithms

This simulator runs InputFrequency, Input Multiset, and Counting on connected dynamic networks. It uses exact integers and rational numbers, checks the computed answers against the generated instance, and records both the algorithm's communication rounds and the simulator's elapsed time. A separate runner executes independent instances in parallel and preserves their results for resumption and analysis.

The C++ implementation is an experimental implementation of the paper's algorithm. It is **not itself formally verified in Lean**. The accompanying Lean development supplies the mathematical protocol and subroutine results used to justify the accelerated mode.

## Build

Requirements: a C++17 compiler, GMP's C++ headers and libraries, and Python 3.10 or later. The Python runner uses the standard library. Linux and macOS are supported; the process management relies on Unix facilities.

On Debian/Ubuntu, the development packages are `g++`, `make`, `libgmp-dev`, and `python3`. Once these are available, run from this directory:

```sh
make -j
```

On Apple Silicon macOS with Homebrew GMP in `/opt/homebrew`:

```sh
make -j CPPFLAGS=-I/opt/homebrew/include LDFLAGS=-L/opt/homebrew/lib
```

For another GMP installation, set `CPPFLAGS` to its include directory and `LDFLAGS` to its library directory. The link libraries are `-lgmpxx -lgmp`. No installation or system configuration is performed by the simulator.

## Run one instance

For a large instance with exact arithmetic and all invariant checks:

```sh
./onebit_sim --n 1024 --seed 17 --graph random_tree \
  --inputs balanced --q 8 --bits 64 --u-mult 1 \
  --leaders 1 --task frequency --mode macro --audit full
```

The program prints one JSON result line. A successful run has `status: "passed"`, `checks_passed: true`, and exit code zero. An invariant failure or invalid argument produces a failure result and a nonzero exit code.

To retain the complete constraint-level trace and periodic progress for a small instance:

```sh
./onebit_sim --n 8 --seed 17 --graph adaptive_ring \
  --inputs skewed --q 3 --bits 16 --u-mult 1 \
  --leaders 1 --task multiset --mode literal --audit full \
  --trace small-trace.json --progress small-progress.json
```

Traces include generated inputs, leaders, labels, canonical witnesses, selected classes, test-round edges, received opposite-bit counts, parent maps, new rows, final solutions, and logical clocks. Trace storage is intended for diagnosis and independent validation; it can become large.

| Option | Meaning |
| --- | --- |
| `--n` | Population, from 1 to 1,000,000. This is an input to the simulation environment and its checks, not an input to the linear solver. |
| `--seed` | Unsigned 64-bit seed. Together with all other options, determines the instance. |
| `--graph` | One of the graph families below. |
| `--inputs` | One of the input patterns below. |
| `--q` | Requested support size for `balanced`, `skewed`, and `random`. It must lie in `1..n`. |
| `--bits` | Positive input values lie in `1..2^bits-1`; range 1 to 16,384. The universe must hold the requested support. |
| `--u-mult` | Positive integer multiplier: the algorithm's known upper bound is `U = n * u_mult`. |
| `--leaders` | Number of flagged agents; selected reproducibly. Multiset and Counting require a positive known count. |
| `--task` | `frequency`, `multiset`, or `counting`. |
| `--mode` | `macro` or `literal`; see below. |
| `--audit` | `full` or `light`; see below. |

Input Multiset encodes each original value `x` and leader flag `b` as `2*x+b`, runs InputFrequency, recovers the population from the known leader count, then recovers original multiplicities. Counting applies the same construction with every original value equal to 1. For these tasks, the JSON `frequency` field is the frequency of **encoded** values; `multiplicities` refers to original values, and `population` is the recovered count.

## What each execution mode simulates

**`literal` executes every Flood round.** Each agent has an outgoing bit; every round builds or evaluates the scheduled graph, computes received neighbor counts, and applies the Flood update. DistinctValues executes its length discovery, continuation tests, and descending bit races using those Flood calls. ConstraintRound executes its test round and the ordered DistinctValues calls. This mode is intended for small instances because the paper's large communication bound is real work in this simulation.

**`macro` accelerates Flood and DistinctValues using their established contracts.** A DistinctValues call returns the exact sorted input set directly. If its support size is `q` and its maximum input has bit length `ell`, it advances the logical clock by exactly

```text
((q + 1) * (ell + 1) + 1) * (U - 1)
```

For the sequential class calls inside ConstraintRound, the count-set plus sentinel determines this same exact charge. Each ConstraintRound test round still evaluates actual outgoing bits and neighbor counts on the graph at the **physical logical clock after all preceding communication**. The simulator then constructs the same compact labels and integer constraint row. Dynamic graph schedules therefore use the charged physical time, rather than the iteration number.

Macro mode does not simulate the internal Flood graph sequence. Its validity relies on connectedness in every round and `U >= n`, the hypotheses of the Flood contract. Both modes centralize common control and arrays in one simulator process; they do not launch a separate operating-system process or duplicate every shared array for every agent. Matching literal/macro traces is checked on small cases by the independent validation suite.

## Exact arithmetic and audits

`ExactBasis` maintains an integer echelon basis incrementally. Refinement retains old column indices and duplicates each new column from its parent. Appending a row uses fraction-free elimination and gcd content normalization; dependent rows are rejected. Back-substitution produces the canonical rational kernel witness with the least free coordinate equal to 1 and every other free coordinate equal to 0. This is the witness specified by rational RREF, without recomputing full RREF every iteration.

The basis and witness use GMP arbitrary-precision integers and rationals. There is no floating-point rank test, tolerance, or approximate output comparison. Class sizes and expected frequencies are used for checking, never to select the witness or compute the solver's output.

Both audit settings check proper progress sets, positive balanced cuts, compact labels, parent/count/origin consistency, the validity of each new constraint, rank increments, termination rank, exact final class masses and frequencies, decoded multiset/counting answers, and the complete communication-round bound.

`full` additionally preserves original constraint rows, checks each witness against them, verifies all lifted constraints against current class sizes, and checks the integer echelon basis against those sizes. `light` omits these repeated historical-row checks to reduce checking overhead. It preserves exact arithmetic and final-output checks. Campaigns record the audit setting, so results with different validation strength remain distinguishable.

The bound checked for encoded maximum input `M` is

```text
5 U n ceil(log2(M + 1)) + 11 U n (n - 1) ceil(log2(n + 2)).
```

## Graph and input families

All graph families are simple, undirected, and connected in every round, including singleton networks.

| Graph | Construction |
| --- | --- |
| `path` | Fixed path in vertex-index order. |
| `ring` | Fixed cycle, with duplicate/self edges removed for tiny populations. |
| `star` | Fixed center determined by the seed. |
| `complete` | All pairs; neighbor counts are evaluated without storing all edges. |
| `barbell` | Two cliques connected by one bridge; neighbor counts have a direct formula. |
| `rotating_star` | A center determined afresh by the seed and logical round. |
| `random_tree` | A shuffled recursive tree, generated from the seed and round. This is not a uniform sample of all labeled trees. |
| `random_sparse` | A shuffled recursive tree plus `2n` attempted random edges, with duplicates and self edges removed. |
| `adaptive_ring` | A shuffled cycle that groups vertices by their current outgoing bit, an adaptive graph adversary. |

Random graph generation is deterministic from the seed and the low 64 bits of the logical clock. The arbitrary-precision clock itself is not truncated. Graph families are test distributions, not an enumeration of every legal dynamic network or adaptive adversary.

| Input pattern | Assignment |
| --- | --- |
| `equal` | One shared value; `q` is ignored for generation. |
| `balanced` | `q` distinct values with frequencies differing by at most one. |
| `skewed` | Every value occurs once, and all remaining agents receive the first value. |
| `random` | Every value occurs once, and the remaining agents choose among the support randomly. |
| `distinct` | `n` distinct values; `q` is ignored for generation. |

Support values come from a reproducible modular construction in the positive input universe, and assignments are shuffled. The generator checks that the intended support size is achieved. It does not claim to sample all input assignments uniformly. Counting overrides the input pattern with its prescribed constant original input.

## Parallel campaigns

Parallelism is across independent experiments. Each native simulation uses one process and one computation thread; the runner starts at most `--workers` native simulations concurrently. It also sets common numerical-library thread variables to 1 to avoid accidental oversubscription.

Create a deterministic manifest, then run it. The following is an example configuration, **not a claim that these experiments have already completed**:

```sh
python3 campaign.py plan runs/example --cases 10000 --seed 20261008 \
  --sizes 64,128,256,512,1024 \
  --graphs path,ring,star,complete,rotating_star,random_tree,random_sparse,barbell,adaptive_ring \
  --inputs equal,balanced,skewed,random,distinct \
  --tasks frequency,multiset,counting --bits 16,32,64 \
  --mode macro --audit full

python3 campaign.py run runs/example --executable ./onebit_sim \
  --source-root . --workers 32 --timeout 1800 --memory-mb 4096

python3 campaign.py status runs/example --compact
```

Choose the worker count and timeout from measured instance costs and available resources. `--memory-mb` limits each worker/native child's address space on Linux; it is a ceiling, not a reservation. Use `--memory-mb 0` on macOS, where this runner disables that limit. A timeout is reported separately and is never counted as a successful correctness check.

The planner cycles through a shuffled size/graph/input/task matrix, varies support size, input bit width, the upper-bound multiplier and leader count, and assigns distinct deterministic seeds. Repetitions provide more seeded instances, not exhaustive coverage of a mathematical family. Inspect `manifest.jsonl` for the exact specifications.

Run the same `run` command to resume: passed cases remain passed, and failed/timed-out cases remain terminal unless `--retry-failed` is supplied. `--limit K` completes at most `K` newly dispatched cases in that invocation. SIGINT or SIGTERM stops new dispatch and lets already dispatched cases finish or reach their timeouts. Case locks and process-incarnation checks prevent a resumed coordinator from starting a second copy of a still-live orphaned simulation. The runner refuses to resume under changed source or executable hashes; use a new campaign for a new implementation.

Each campaign retains:

- `manifest.jsonl`: immutable case IDs, specifications, and ordering.
- `campaign.sqlite3`: authoritative per-case status and attempt history fields.
- `results/`: validated per-case results, invocation details, timing, and error status.
- `logs/`: per-attempt stdout, stderr, and periodic native progress.
- `runs/`: coordinator identity, host information, resource limits, and source/executable hashes.
- `summary.json`: periodically refreshed counts and grouped metrics; `status` reads the database and checks current process identities.

A runner invocation can complete with some `failed` or `timeout` cases. Inspect its counts and result records; “coordinator completed” does not mean “every instance passed.”

## Validation

```sh
make test
python3 tests/test_campaign.py
```

On Homebrew macOS, pass the same `CPPFLAGS` and `LDFLAGS` used for the build. For durable independent trace-validation evidence:

```sh
python3 tests/test_simulator.py --binary ./onebit_sim \
  --work-dir validation/traces --output validation/report.json
```

The solver suite compares incremental results against a separate full rational Gaussian elimination implementation over 2,500 randomized matrices, 50,000 append attempts and 9,662 refinements. It also exercises dependent rows, pivot reordering, invalid refinement maps, positive mass invariants, coefficients beyond 256 bits, and witness values beyond 1,800 bits.

The simulator suite uses Python `fractions.Fraction` and fresh RREF to validate full traces independently. It pairs macro and literal runs across the graph/input families and task reductions, covers singleton and small networks, varying upper bounds and bit lengths, checks exact communication clocks, and rejects deliberately corrupted traces and invalid configurations. Its JSON report records the actual count and outcome of that invocation.

The runner suite checks orchestration with intentionally artificial success, failure, malformed-result and timeout programs. It tests resumption, provenance checks, and live-orphan protection; those fixtures are not mathematical evidence about the algorithm.

## Interpreting results and remaining limitations

`rounds` is the exact simulated communication-round count, stored as a decimal string to preserve arbitrary precision. `explicit_rounds` counts rounds actually evaluated by the simulator: all rounds in literal mode, only ConstraintRound test rounds in macro mode. `elapsed_seconds` is measured simulator wall time. `solver_seconds`, `graph_seconds`, and `audit_seconds` are partial timing categories and need not sum to total wall time. Campaign timing also includes process launch overhead.

`max_num_bits` combines observed rational-witness numerator sizes with peak materialized integer elimination coefficients. `max_den_bits` covers observed witness/solution denominators. These are diagnostics, not measured peak memory usage or a bound on every GMP internal temporary.

Passing thousands of finite experiments can reveal implementation bugs, counterexamples within the tested families, or practical scaling behavior. It does not replace a universal proof, certify all adversarial graph schedules, verify GMP or the C++ compiler, or formally connect this executable to Lean. A failure must be investigated to distinguish an implementation error, an invalid test assumption, and a counterexample to a mathematical claim.

