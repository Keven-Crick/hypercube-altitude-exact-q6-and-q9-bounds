# Exact Altitudes of the Six- and Eight-Dimensional Hypercubes, Infinite Zero-Slack Extensions, and Complete Structural Barriers in Pure-Init Lean 4

Version `2.0.0` (2026-12-30, Apache-2.0, Copyright 2026 Keven Crick).
Concept DOI: `10.5281/zenodo.25772109` | Extends Version `1.0.0`: `10.5281/zenodo.25772110`
Repository: `https://github.com/Keven-Crick/hypercube-altitude-exact-q6-and-q9-bounds`

Reproducibility package for **hypercube-altitude-exact-q6-and-q9-bounds** Version `2.0.0`. Contains a zero-dependency pure-`Init` Lean `4.37.0` proof package (`lean/`, `HypercubeAltitude`, **`192` audited public theorems** = `152` inherited byte-identically from Version `1.0.0` + `11` shared `ExactCert.FarkasResolution` library lemmas + `29` follow-up theorems, and **`628` total named declarations** across `22` library modules plus root umbrella and `Audit.lean`), auxiliary C++20 diagnostics strictly outside the Lean trusted computing base (`cpp/`), `24` genuine fail-closed Lean mutants (`14` paired accepted proofs / rejected altered proof attempts `T01`-`T14` / `M01`-`M14` plus `10` library source-module mutations `S01`-`S10` in `lean_mutants.json`), complete pre-edit Dual-ISA and settled post-edit Dual-ISA (`x86_64-linux` and `aarch64-linux`, byte-identical digest `f3bf1d67...`) plus `x86_64-linux` multi-kernel (`leanchecker --fresh Audit`, `leanexport`, Rust `nanoda 0.4.31`) verification receipts (`lean_verification_receipt.json`), transparent line-level provenance (`source_edits.json`), and read-only offline verifiers (`verify_all.py` and `verify.py`).

## Contribution Classification and Compounding Leverage

Following a four-category contribution classification (*Original Discovery*, *Formalization*, *Independent Verification*, *Rediscovery + Extension*), with a dated bounded public literature check on 2026-12-30 (arXiv, Crossref, Zenodo, GitHub, and primary webpages; paywalled venues and unindexed manuscripts not exhaustively audited):

| Result Cluster | Contribution Badge(s) | Scope, Key Prior Art, and Explicit Boundaries |
|---|---|---|
| Exact `f(Q_8) = 6` via opposite-runner centred-trace charging (`gk_charge`, `verify_sound`, `budget_of_table`, `charge_bridge`, `fork_degree_bound`, `eliminate_degree`, `altitude_qd_ge_6_of_ge_8`, `altitude_q8_ge_6`, `altitude_q8_exact`) | **Original Discovery**, **Formalization** | Proves `32*d <= 255` for every `6`-path-free edge ordering of `Q_d` via `77` ordinary words, `500` ports, `907` centred-fork nodes, `3,130` six-path kills, `538` pairs in relation `C`, `77,972` compatible ordered pairs (`>= 64`, `6,897` tight), and max word budget `255`; combined with `f(Q_8) <= f(Q_4) + f(Q_4) = 6` (Kulamarva `arXiv:2612.43876v1` Thm. 4/5 & Sec. 5), yields exact `f(Q_8) = 6`. Unrestricted `f(Q_7) in {5, 6}` remains open. |
| Infinite zero-slack equality extensions via last-edge deletion (`altitude_qd_harper_last_edge`, `harperZeta_jump_four_mul_add_three`, `altitude_qd_harper_last_edge_infinite`, `altitude_q12_ge_7`, `altitude_q17_ge_8`, `altitude_q21_ge_10`) | **Original Discovery**, **Formalization** | Whenever `zeta(k+1) - zeta(k) = popcount(k) >= 2` (including all `k = 4n + 3`), deletes only the max-rank edge to prove `f(Q_d) >= k + 1` at the inclusive threshold `d >= 2*zeta(k+1) - k`, improving the strict De Silva-Harper threshold by `1` dimension at infinitely many `k` (`Q_12 >= 7`, `Q_17 >= 8`, `Q_21 >= 10`, `Q_24 >= 11`, ...). At `k = 5, d = 9` this also gives a second, certificate-free proof of `f(Q_9) >= 6`. Power-of-two walls `k = 2^m` (`popcount(k) = 1`, e.g. `Q_6`, `Q_18`) are sharply excluded. |
| Complete initial-segment ordered flower (`extend_edge_list`, `flower_stepKeys_nodup`, `ordered_flower`) | **Original Discovery**, **Formalization** | Completely closes Version `1.0.0` Mechanization Boundary 2 by proving pairwise unoriented edge distinctness of `flowerWalkNat m` and extending it to an ambient `EdgeOrdering` on `Q_{2m}` with initial ranks `0..4m-1` whose rank-`< 4m` support admits no simple path exceeding `6` edges (cap scoped strictly to the rank-`< 4m` initial segment, not later ambient edges). |
| Hypercube trail-cap obstruction (`gk_cube_trail_cap`, `q8_no_trail_cap_six`) | **Formalization**, **Independent Verification** | Direct unit-charge specialization of `gk_charge` proving no ordering of `Q_8` caps all increasing trails at `6` edges; mathematically follows from Graham and Kleitman (1973, Theorem 1: `f*(G) >= 2|E|/n`) and is explicitly NOT badged as Original Discovery. |
| Inherited Version `1.0.0` exact `f(Q_6) = 5` & `ZeroSlackQ9` (`ExactQ6`, `ZeroSlackQ9`) | **Original Discovery**, **Formalization** | Preserved `100%` byte-identically from Version `1.0.0`. `ExactQ6` stays strictly necessary at the power-of-two wall `k = 4` (`popcount(4) = 1`); `ZeroSlackQ9` (`cube_trail_q9_properties`, `310`-node kernel-`rfl` tree `q9CertData`) remains indispensable because its dimension-independent `<= 9`-edge trail cap powers `ExactQ8` (`ForkBridge.charge_bridge`). |
| Inherited Harper-Lindsey-Hart, double-blocking pedestrian, Cartesian subadditivity, `Q_4`, and 2-part class barrier (`Harper`, `Pedestrian`, `UpperBounds`, `Barriers`) | **Rediscovery + Extension** / **Formalization** / **Original Discovery** | Preserved `100%` byte-identically from Version `1.0.0`. `harper_edge_isoperimetric` proves `e(S) <= zeta(card(S))` only (Mechanization Boundary 1 retained); `class_ordering_linear_barrier` applies strictly to `2`-part class orderings `O(A, B, <)` and leaves unrestricted `Theta(d)` vs. `o(d)` growth (Kulamarva Sec. 6 Open Problem 1) open. |
| Shared integer Farkas & resolution library (`ExactCert.FarkasResolution`, `11` lemmas) | **Formalization** | Counted separately from the `29` follow-up hypercube theorems; `ExactQ8.eliminate_degree` applies `farkas` with multipliers `y = (1, 32)`. |
| Auxiliary C++20 diagnostics (`cpp/product.cpp`, `cpp/rounds.cpp`) | **Independent Verification** / **Computational Diagnostic** | Strictly **outside** the Lean TCB. `product.cpp` unfolds a concrete `1,024`-edge `Q_8` permutation (`57,600` states, `4,096` `6`-paths, `0` `7`-paths, matching Kulamarva Sec. 5; Lean's `Q_8 <= 6` uses `altitude_qd_le_three_quarters 8`). `rounds.cpp` (`5,255` DFS nodes UNSAT) rules out ONLY proper `7`-round matching orders of `Q_7` (equivalently local comparison DAG chain length `<= 7`, parallel to Mynhardt et al. 2005 Sec. 3 essential bilabellings), kept strictly separate from unsealed splice-LP diagnostics; unrestricted `f(Q_7) in {5, 6}` stays OPEN. |

**Compounding leverage:** (1) `Charge` provides a reusable future-dependent completed-trail Graham-Kleitman charging theorem (`gk_charge`) applicable to arbitrary finite graphs; (2) `ForkSpec`..`ForkBridge` formalize base-12 first-occurrence canonical signatures and opposite-runner centred-trace certificates without trusting any LP solver or hash table; (3) `LastEdge` supplies a zero-certificate one-edge deletion technique yielding infinitely many threshold improvements (`popcount(k) >= 2`); and (4) `OrderedFlower.extend_edge_list` provides a generic prefix-rank extension lemma for arbitrary simple graphs.

## Updated Hypercube Altitude Progression (`d = 0..24`)

Kulamarva (`arXiv:2612.43876v1`) Table 1 starts at `d = 1` (so `d = 0` is marked `---` below) and groups `6 <= d <= 16` into `4 <= f(Q_d) <= ceil(3d/4)`. Combining De Silva et al. (2016) Lemma 3 with exact Harper-Lindsey-Hart `zeta_k` yields the strict threshold `2*zeta_k - (k - 1) < d`:

| `d` | Kulamarva Table 1 | De Silva Lem. 3 + Harper `zeta_k` | Version `1.0.0` | Version `2.0.0` (`HypercubeAltitude`) | Status |
|---:|---|---|---|---|---|
| `0` | `---` | `0` | `0` | `0` (`altitude_q0_exact`) | Exact |
| `1..3` | `d` | `d` | `d` | `d` (`altitude_q1_exact`..`altitude_q3_exact`) | Exact |
| `4` | `3` (Thm. 3(b), 15) | `3` | `3` | `3` (`altitude_q4_exact`) | Exact |
| `5` | `4` (Thm. 5) | `3` (`LastEdge` `k=3` gives `4`) | `4` | `4` (`altitude_q5_exact`) | Exact |
| `6` | `[4, 5]` (Open Prob. 2) | `4` (zero slack `k=4`, `pop=1`) | **`5`** | **`5`** (`ExactQ6`, still required) | Exact |
| `7` | `[4, 6]` (Open Prob. 2) | `5` | `[5, 6]` | `[5, 6]` (`7`-round C++ UNSAT only; unrestricted OPEN) | **Open** |
| **`8`** | `[4, 6]` (Sec. 6(2) `<= 6`) | `5` | `[5, 6]` | **`6`** (`altitude_q8_exact`, `32*d <= 255`) | **NEW EXACT** |
| `9` | `[4, 7]` | `5` (zero slack `k=5`, `pop=2`) | `[6, 7]` | `[6, 7]` (implied by `Q_8=6`, `ZeroSlackQ9`, & `LastEdge` `k=5`) | Open |
| `10, 11` | `[4, 8..9]` | `6` | `[6, 8..9]` | `[6, 8..9]` | Open |
| **`12`** | `[4, 9]` | `6` (zero slack `k=6`, `pop=2`) | `[6, 9]` | **`[7, 9]`** (`altitude_q12_ge_7`, `LastEdge`) | **NEW TIGHTENED** |
| `13..16` | `[4, ceil(3d/4)]` | `7` | `[7, ceil(3d/4)]` | `[7, ceil(3d/4)]` | Open |
| **`17`** | `[5, 13]` | `7` (zero slack `k=7`, `pop=3`) | `[7, 13]` | **`[8, 13]`** (`altitude_q17_ge_8`, `LastEdge`) | **NEW TIGHTENED** |
| `18` | `[5, 14]` | `8` (zero slack `k=8`, `pop=1`) | `[8, 14]` | `[8, 14]` (`pop(8)=1`, outside `LastEdge`) | Open |
| `19, 20` | `[5, 15]` | `9` | `[9, 15]` | `[9, 15]` | Open |
| **`21`** | `[5, 16]` | `9` (zero slack `k=9`, `pop=2`) | `[9, 16]` | **`[10, 16]`** (`altitude_q21_ge_10`, `LastEdge`) | **NEW TIGHTENED** |
| `22, 23` | `[5..6, 17..18]` | `10` | `[10, 17..18]` | `[10, 17..18]` | Open |
| **`24`** | `[6, 18]` | `10` (zero slack `k=10`, `pop=2`) | `[10, 18]` | **`[11, 18]`** (general `altitude_qd_harper_last_edge`, `k=10`) | **NEW (general thm)** |

## Lean 4.37.0 Verification and Provenance

- **Pure-`Init` zero-dependency build:** `lean/lean-toolchain` pins `leanprover/lean4:v4.37.0`, `lean/lake-manifest.json` has `"packages": []`, zero Mathlib, zero `sorry`, zero custom `axiom`, zero `native_decide`, zero `bv_decide`, zero `by decide`, zero `unsafe`, zero `partial`, and standard axioms `{propext, Classical.choice, Quot.sound}` only. Only the three finite certificate data modules (`ForkData`, `ForkMatrix`, `ForkNumbers`) set resource limits (`set_option maxRecDepth 10000` and `set_option maxHeartbeats 0`); zero options modify kernel checking.
- **Complete inventory (`192` public theorems / `628` named declarations):** `152` inherited Version `1.0.0` public theorems (`8` modules, `100%` byte-identical) + `11` `ExactCert.FarkasResolution` library lemmas + `29` follow-up public theorems = `192` public theorems (`100%` audited in `lean/Audit.lean`), plus `181` private lemmas, `226` public definitions/structures/inductives, and `29` private definitions = `628` total named declarations.
- **Transparent provenance (`source_edits.json`):** Relative to the settled pre-edit Dual-ISA reference archive (`ad53e8e8...`, `x86_64` and `aarch64` byte-identical cross-ISA digest `19f80ac5...`, `lake env leanchecker -v --fresh Audit` PASS on both architectures), zero theorem statements or types changed (`edited_theorem_type_lines = 0`). Strictly `3` `by decide` proof lines (`ExactQ8.lean:39`, `FarkasResolution.lean:17,27`) were replaced with `omega`/`rfl`, `4` imports (`Charge`, `LastEdge`, `OrderedFlower`, `ExactQ8`) were added to `HypercubeAltitude.lean`, and docstring headers were synchronized in `HypercubeAltitude.lean` and `Audit.lean`.
- **Settled post-edit Dual-ISA and `x86_64` multi-kernel verification (`lean_verification_receipt.json`):** This exact `by decide`-free Version `2.0.0` tree (`sources_sha256_of_sums = 56214fa8...`) passed full offline read-only (`0555`/`0444` from `/`) `verify.py --with-lean` on BOTH **`x86_64-linux` (`425.6 s`)** and **`aarch64-linux` (`447.7 s`)**: `lake --wfail build HypercubeAltitude Audit` (`-DElab.async=false`, `0` warnings), `192/192` `#print axioms` (byte-identical `axioms_sha256 = 3666b801...`, `0` axiom differences relative to the settled pre-edit Dual-ISA suite), `lake env leanchecker -v --fresh Audit` PASS (`110.2 s` on `x86_64`, `145.2 s` on `aarch64`), planted-false and corrupted-`.olean` refusals, `14/14` paired accepted proofs, `24/24` refused mutants, `38/38` offline controls, and byte-identical cross-ISA replay digest **`f3bf1d67f21050f6f5f3a1a54893f33d41037053bf2bd57b62afb8edf42c9db9`**. In addition, on `x86_64-linux`, `leanexport` (`42,887,752` bytes, `858,379` lines, SHA-256 `5d408845...`) was independently verified by the Rust kernel **`nanoda 0.4.31`** (`5,010` declarations, `0` typechecker errors, standard axioms only).

## Repository Layout

- `lean/` - Pure-`Init` Lean `4.37.0` package (`HypercubeAltitude`, `27` files, `192` audited public theorems).
- `cpp/` - Auxiliary C++20 diagnostics strictly outside the Lean TCB: `product.cpp` (concrete `Q_8` witness forest), `rounds.cpp` (proper `7`-round `Q_7` DFS UNSAT), and `include/rl_cert/{dag_closure,farkas_res,rational}.hpp`.
- `lean_mutants.json` - `14` paired accepted proofs / rejected altered proof attempts (`T01`-`T14` / `M01`-`M14`, distinguishing `false_proposition` from `altered_proof_attempt`) plus `10` direct library source-module mutations (`S01`-`S10`) = `24` genuine fail-closed Lean mutants.
- `lean_verification_receipt.json` - Complete settled pre-edit Dual-ISA receipts, settled post-edit Dual-ISA (`x86_64-linux` and `aarch64-linux`, byte-identical digest `f3bf1d67...`) `verify.py --with-lean` receipts, `x86_64-linux` multi-kernel (`leanchecker --fresh Audit`, `leanexport`, `nanoda 0.4.31`) receipts, and the full `192`-theorem axiom map.
- `expected_output.json` - Deterministic exact-integer targets for all Python combinatorial cross-checks (`d = 0..22` table, centred-charge profile, `LastEdge` thresholds, `q9CertData`, `Q_4`, `OrderedFlower`, class barrier, and auxiliary C++ summary).
- `source_edits.json` - Exact line-by-line provenance against the pre-edit Dual-ISA reference archive (`edited_theorem_type_lines = 0`).
- `verify_all.py` - Fast (`< 10 s`) Python `3.11+` stdlib-only, zero-float, read-only offline verifier (manifest integrity, transparent provenance, static Lean hygiene for `192` theorems + `0` `by decide`, independent exact arithmetic replays of `32*d <= 255`, `LastEdge`, `OrderedFlower`, `q9CertData`, `Q_4`, and **`38/38` offline fail-closed controls**: `22` repository/hygiene/receipt controls + `16` combinatorial mutated-input controls).
- `verify.py` - Full read-only offline verifier adding live Lean `4.37.0` build (`-DElab.async=false`, `lake --wfail build HypercubeAltitude Audit`), `192/192` `#print axioms`, `lake env leanchecker -v --fresh Audit`, planted-false and corrupted-`.olean` refusals, and all `14` paired accepted proofs + `24` mutants.
- `ATTRIBUTION.md` - Complete prior-art citations (`44`-entry parity with `bib/references-verified.bib`), anti-inflation badges, and license disclosures.
- `LICENSE` - Apache License, Version 2.0.
- `SHA256SUMS` - SHA-256 checksum manifest for all files in this directory.

## Verification Commands

All Python verification commands require Python `3.11+` (standard library only), are strictly read-only safe (this directory may be `0555`/`0444` and commands may be run from `/`), and write no bytecode or residual temporary files inside this directory.

```bash
# 1. Fast pure-stdlib zero-float verification (< 10 s, no Lean toolchain required)
python3 -I -B verify_all.py

# 2. Full verification including Lean 4.37.0 build, --fresh leanchecker, and all 24 mutants
python3 -I -B verify.py --with-lean

# 3. Full verification with an explicit Lean 4.37.0 release or elan shim directory
python3 -I -B verify.py --with-lean --toolchain /path/to/lean-4.37.0

# 4. Write deterministic JSON summary of full Lean verification
python3 -I -B verify.py --with-lean --toolchain /path/to/lean-4.37.0 --out /tmp/repro_v2_summary.json

# 5. Optional auxiliary C++20 diagnostics (outside Lean TCB; build in /tmp)
g++ -std=c++20 -O2 -Wall -Wextra -Werror -fsanitize=address,undefined -Icpp/include cpp/product.cpp -o /tmp/q8_product
/tmp/q8_product
g++ -std=c++20 -O2 -Wall -Wextra -Werror -fsanitize=address,undefined cpp/rounds.cpp -o /tmp/q7_rounds
/tmp/q7_rounds
```

### Exit-Code Contract

- `0` - All checks passed (`VERDICT: PASS`).
- `1` - Integrity mismatch, malformed manifest/JSON, unhashed stray file, Lean hygiene failure, mathematical mismatch, or mutant check failure.
- `2` - Missing required file listed in `SHA256SUMS` (damaged copy), missing or invalid `--toolchain` / Lean `4.37.0` binaries, missing `--out` parent directory, or unknown CLI flag (for example passing `--with-lean` to `verify_all.py`, which directs users to `verify.py --with-lean`).

## License

Apache License, Version 2.0 (`LICENSE`). See `ATTRIBUTION.md` for `44`-entry prior-art citations and companion release DOIs. No GitHub Actions workflows are included.
