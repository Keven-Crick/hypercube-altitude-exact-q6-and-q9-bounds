# Exact Altitudes of the Six- and Eight-Dimensional Hypercubes, Infinite Zero-Slack Extensions, and Complete Structural Barriers in Pure-Init Lean 4

**Author:** Keven Crick (`kevencrick@icloud.com`, ORCID [0009-0005-1705-5205](https://orcid.org/0009-0005-1705-5205), Independent Researcher)
**Version:** 2.0.0 (December 30, 2026) | **License:** Apache-2.0
**Version DOI:** [10.5281/zenodo.25808701](https://doi.org/10.5281/zenodo.25808701) | **Concept DOI:** [10.5281/zenodo.25772109](https://doi.org/10.5281/zenodo.25772109) | **Supersedes Version 1.0.0:** [10.5281/zenodo.25772110](https://doi.org/10.5281/zenodo.25772110)
**Repository:** [https://github.com/Keven-Crick/hypercube-altitude-exact-q6-and-q9-bounds](https://github.com/Keven-Crick/hypercube-altitude-exact-q6-and-q9-bounds)

This repository archives the camera-ready Version `2.0.0` manuscript (`latex/main.tex`, `latex/references.bib`, `latex/main.pdf`, 37 pages, 44 references in exact 1:1 BibTeX parity, 3 inline vector TikZ figures, zero embedded rasters, zero Type-3 fonts) and the complete zero-dependency pure-`Init` Lean `4.37.0` offline reproducibility suite (`repro/`: 41 hashed files plus `repro/SHA256SUMS`, `"packages": []`, zero Mathlib, zero `by decide`, zero precompiled `.olean` binaries, and zero `.github/workflows/` CI files).

## Theorem-to-Lean-File Citation Map

All **`192` audited public theorems** (`152` byte-identical inherited Version `1.0.0` theorems + `11` shared `ExactCert.FarkasResolution` library lemmas + `29` follow-up hypercube theorems; `628` total named declarations across `24` `.lean` files / `9,990` lines, standard axioms `{propext, Classical.choice, Quot.sound}` only) are re-exported by `repro/lean/HypercubeAltitude.lean` and `100%` axiom-audited in `repro/lean/Audit.lean`.

| Manuscript Result | Primary Lean 4 Identifiers | Source File Path |
|---|---|---|
| Theorem 1: General `6`-regular `K_{2,3}`-free bipartite `f(G) >= 5` & `f(Q_6) >= 5` | `bipartite_k23free_trail6_rigid`, `bipartite_k23free_trail_len_le6`, `partner_must_also_repeat_q6`, `bipartite_k23free_6reg_altitude_ge_5`, `altitude_q6_ge_5`, `altitude_qd_ge_5_of_ge_6` | `repro/lean/HypercubeAltitude/ExactQ6.lean` |
| Theorem 1 (exact value): `f(Q_6) = 5` | `altitude_q6_exact` | `repro/lean/HypercubeAltitude/UpperBounds.lean` |
| Theorem 2: Universal `<= 9`-edge trail cap & zero-slack `f(Q_9) >= 6` (`310`-node `q9CertData`) | `evalMask_inj`, `q9Cert_valid`, `checkKill_sound`, `checkFutCert_sound`, `cube_trail_q9_properties`, `partner_must_also_repeat_q9`, `altitude_q9_ge_6`, `altitude_qd_ge_6_of_ge_9` | `repro/lean/HypercubeAltitude/ZeroSlackQ9.lean` |
| Theorem 2 (bracket): `6 <= f(Q_9) <= 7` | `altitude_q9_bracket` (and `altitude_q7_bracket`, `altitude_q8_bracket`) | `repro/lean/HypercubeAltitude/UpperBounds.lean` |
| Theorem 3(a),(c): Double-blocking `+ 2*B_2` pedestrian inequality & exact De Silva-Harper staircase | `pedestrian_double_blocked_ineq`, `pedRun_eq_gkRun_of_nodup`, `double_blocked_at_mutual_first_repeat`, `altitude_qd_harper_lb`, `zero_slack_double_blocked_contradiction` | `repro/lean/HypercubeAltitude/Pedestrian.lean` |
| Theorem 3(b): Exact Hart superadditivity & Harper-Lindsey-Hart upper bound `e(S) <= zeta(card(S))` | `hart_superadd`, `harper_edge_isoperimetric` | `repro/lean/HypercubeAltitude/Harper.lean` |
| Theorem 3(c) discrete values: `Q_13 >= 7`, `Q_18 >= 8`, `Q_19 >= 9`, `Q_22 >= 10` | `altitude_q13_ge_7`, `altitude_q18_ge_8`, `altitude_q19_ge_9`, `altitude_q22_ge_10` | `repro/lean/HypercubeAltitude/UpperBounds.lean` |
| Theorem 4: `f(G box H) <= f(G) + f(H)`, `f(Q_4) = 3`, `f(Q_d) <= ceil(3d/4)`, exact `Q_0..Q_6` | `altitude_cartesian_subadd`, `altitude_cube_subadd`, `checkQ4SymmProp_valid`, `checkQ4NoPath4_valid`, `altitude_q4_le_3`, `altitude_qd_le_three_quarters`, `bipartite_5reg_altitude_ge_4`, `altitude_q0_exact`..`altitude_q6_exact` | `repro/lean/HypercubeAltitude/UpperBounds.lean` |
| Theorem 5(a): Hub-cut `4`-cycle flower wall `T_inc(7) = inf` & Barrier B `2`-part class floor | `flower_no_simple_7path`, `single_trail_wall_k7`, `class_ordering_linear_barrier` | `repro/lean/HypercubeAltitude/Barriers.lean` |
| Theorem 5(a) (Boundary 2 closed): Complete initial-segment ordered flower on `Q_{2m}` | `extend_edge_list`, `flower_stepKeys_nodup`, `ordered_flower` | `repro/lean/HypercubeAltitude/OrderedFlower.lean` |
| Theorem 6(a): Future-dependent weighted completed-trail Graham-Kleitman charging & trail-cap corollary | `gk_charge`, `gk_cube_trail_cap`, `q8_no_trail_cap_six` | `repro/lean/HypercubeAltitude/Charge.lean` |
| Theorem 6(b) (coverage, budget, splice bridge): Centred-trace soundness (`Fork.*`) | `Fork.verify_sound`; `Fork.budget_of_table`; `Fork.charge_bridge` | `repro/lean/HypercubeAltitude/ForkCoverage.lean`, `ForkBudget.lean`, `ForkBridge.lean` |
| Theorem 6(b) (finite certificate tables): `77` words, `500` ports, `250,000` pairs, `907`-node fork tree | `Fork.ps8_eq`, `Fork.sums8`; `Fork.matrix8`; `Fork.checked8` | `repro/lean/HypercubeAltitude/ForkNumbers.lean`, `ForkMatrix.lean`, `ForkData.lean` |
| Theorem 6(b) (integer Farkas & exact `f(Q_8) = 6`): `32*d <= 255`, `y = (1, 32)`, `f(Q_8) = 6` | `ExactCert.FarkasResolution.farkas`; `fork_degree_bound`, `eliminate_degree`, `altitude_qd_ge_6_of_ge_8`, `altitude_q8_ge_6`, `altitude_q8_exact` | `repro/lean/HypercubeAltitude/FarkasResolution.lean`, `ExactQ8.lean` |
| Theorem 7: Infinite last-edge zero-slack equality family (`popcount(k) >= 2`, `Q_12 >= 7`, `Q_17 >= 8`, `Q_21 >= 10`) | `altitude_qd_harper_last_edge`, `harperZeta_jump_four_mul_add_three`, `altitude_qd_harper_last_edge_infinite`, `altitude_q12_ge_7`, `altitude_q17_ge_8`, `altitude_q21_ge_10` | `repro/lean/HypercubeAltitude/LastEdge.lean` |
| Foundations: Simple graphs, proper weak orderings, pure-Nat `Q_d` geometry | `SimpleGraph.two_edgeCount_of_regular`, `altitude_le_of_proper_weak_ordering`; `cubeGraph_regular`, `cubeGraph_bipartite`, `cubeGraph_k23free`, `altitude_cube_mono` | `repro/lean/HypercubeAltitude/Graph.lean`, `Hypercube.lean` |
| Complete Axiom Audit (`192/192` public theorems) | `#print axioms` on every public theorem | `repro/lean/Audit.lean` |

## Contribution Classification and Compounding Leverage

Following a four-category contribution taxonomy (*Original Discovery*, *Rediscovery + Extension*, *Formalization*, *Independent Verification*), with a dated bounded public literature check on 2026-12-30 UTC across arXiv, Crossref, Zenodo, public GitHub repositories, and primary webpages (paywalled venues and unindexed manuscripts were not exhaustively audited, so no absolute global priority claim is made):

| Result Cluster | Contribution Badge(s) | Scope, Key Prior Art, and Explicit Boundaries |
|---|---|---|
| Theorem 6: `gk_charge`, opposite-runner centred-trace `32*d <= 255`, and exact `f(Q_8) = 6` | **Original Discovery**, **Formalization** | New in v2.0.0. Kernel-checked finite tables (`77` words, `500` ports, `907` centred-fork nodes, `3,130` six-path kills, `538` pairs in relation `C`, `77,972` compatible ordered pairs `>= 64` with `6,897` tight, max word budget `255`) + Farkas `y = (1, 32)` + `f(Q_8) <= f(Q_4) + f(Q_4) = 6` (Kulamarva [arXiv:2612.43876v1](https://arxiv.org/abs/2612.43876v1) Thm. 4/5 & Sec. 5). Unrestricted `f(Q_7) in {5, 6}` stays open. |
| `gk_cube_trail_cap`, `q8_no_trail_cap_six` (Theorem 6(a)) | **Formalization**, **Independent Verification** | Direct unit-charge specialization of `gk_charge`; formalizes Graham and Kleitman (1973, Theorem 1: `f*(G) >= 2*card(E)/n`) on `Q_d`. Explicitly **not** badged as Original Discovery. |
| Theorem 7: Infinite zero-slack equality extensions via last-edge deletion (`LastEdge.lean`) | **Original Discovery**, **Formalization** | New in v2.0.0. Whenever `zeta(k+1) - zeta(k) = popcount(k) >= 2` (including all `k = 4n + 3`), deletes only the max-rank edge to yield `2*zeta(k+1) - k <= d => f(Q_d) >= k + 1`, giving `Q_12 >= 7`, `Q_17 >= 8`, `Q_21 >= 10`, `Q_24 >= 11`, and certificate-free `Q_9 >= 6` (`k = 5`). Power-of-two walls `k = 2^m` (`popcount(k) = 1`: `Q_6`, `Q_18`) are sharply excluded. |
| Theorem 5(a): Complete initial-segment ordered flower (`OrderedFlower.lean`) & Theorem 5(b) `2`-part class floor (`Barriers.lean`) | **Original Discovery**, **Formalization** | Completely closes Version `1.0.0` Mechanization Boundary 2 (`flower_stepKeys_nodup`, `extend_edge_list`, `ordered_flower`); the `<= 6`-edge simple-path cap holds strictly on the rank-`< 4m` initial segment. The `2`-part class floor `floor((a+b)/2) + 1` leaves unrestricted `Theta(d)` vs. `o(d)` growth (Kulamarva Sec. 6 Open Problem 1) open. |
| Theorems 1 and 2 (inherited byte-identically from Version `1.0.0`): exact `f(Q_6) = 5` & `ZeroSlackQ9` | **Original Discovery**, **Formalization** | Preserved `100%` byte-identically from Version `1.0.0`. `ExactQ6` remains indispensable at the power-of-two wall `k = 4` (`popcount(4) = 1`); `ZeroSlackQ9` (`cube_trail_q9_properties`, `310`-node `q9CertData`) remains indispensable because its dimension-independent `<= 9`-edge trail cap powers `ForkBridge.charge_bridge`. |
| Theorems 3 and 4 (inherited byte-identically from Version `1.0.0`): `+ 2*B_2` pedestrian, Hart/Harper, `G box H`, `Q_4 = 3`, `ceil(3d/4)` | **Rediscovery + Extension** / **Formalization** / **Independent Verification** | Extends Lavrov and Loh (2016), Friedgut via Winkler (2007), and De Silva et al. (2016, Lemma 3); formalizes Harper (1964), Lindsey (1964), Hart (1976), and Kulamarva (`arXiv:2612.43876v1` Thm. 3(a)/(b), Thm. 4, Lem. 18, Cor. 19, Thm. 5, Thm. 15, Rem. 20). *Mechanization Boundary 1 retained:* `harper_edge_isoperimetric` proves `e(S) <= zeta(card(S))` only. |
| Shared integer Farkas and resolution library (`ExactCert.FarkasResolution`, `11` lemmas) | **Formalization** | Counted separately from the `29` follow-up hypercube theorems; `ExactQ8.eliminate_degree` invokes `farkas` with multipliers `y = (1, 32)`. |
| Auxiliary C++20 diagnostics (`repro/cpp/product.cpp`, `repro/cpp/rounds.cpp`) | **Independent Verification**, **Computational Diagnostic** | Strictly **outside** the Lean TCB. `product.cpp` unfolds a concrete `1,024`-edge `Q_8` permutation (`57,600` states, `4,096` `6`-paths, `0` `7`-paths, matching Kulamarva Sec. 5; Lean's `Q_8 <= 6` uses `altitude_qd_le_three_quarters 8`). `rounds.cpp` (`5,255` DFS nodes UNSAT) rules out ONLY proper `7`-round matching orders of `Q_7` (local comparison DAG chain length `<= 7`, parallel to Mynhardt et al. 2005 Sec. 3); unrestricted `f(Q_7) in {5, 6}` stays OPEN. |

- **Compounding Leverage:** (1) `Charge` supplies a reusable future-dependent weighted completed-trail Graham-Kleitman charging theorem (`gk_charge`) for arbitrary finite simple graphs; (2) `ForkSpec`..`ForkBridge` formalize base-12 canonical first-occurrence signatures and kernel-checked opposite-runner centred-trace certificates with untrusted LP solvers and hash tables strictly outside soundness; (3) `LastEdge` contributes a certificate-free one-edge deletion method breaking infinitely many zero-slack thresholds (`popcount(k) >= 2`); and (4) `OrderedFlower.extend_edge_list` provides a generic prefix-rank extension lemma for arbitrary simple graphs.

## Updated Hypercube Altitude Progression (`d = 0..24`)

Kulamarva (`arXiv:2612.43876v1`) Table 1 starts at `d = 1` (so `d = 0` is marked `---` below) and groups `6 <= d <= 16` into `[4, ceil(3d/4)]`, while De Silva et al. (2016) Lemma 3 combined with exact Harper-Lindsey-Hart `zeta_k` yields the strict threshold `2*zeta_k - (k - 1) < d`:

| `d` | Kulamarva Table 1 | De Silva Lem. 3 + Harper `zeta_k` | Version `1.0.0` | Version `2.0.0` (`HypercubeAltitude`) | Status |
|---:|---|---|---|---|---|
| `0` | `---` | `0` | `0` | `0` (`altitude_q0_exact`) | Exact |
| `1..3` | `d` | `d` | `d` | `d` (`altitude_q1_exact`..`altitude_q3_exact`) | Exact |
| `4` | `3` (Thm. 3(b), 15) | `3` | `3` | `3` (`altitude_q4_exact`) | Exact |
| `5` | `4` (Thm. 5) | `3` (`LastEdge` `k=3` gives `4`) | `4` | `4` (`altitude_q5_exact`) | Exact |
| `6` | `[4, 5]` (Open Prob. 2) | `4` (zero slack `k=4`, `pop=1`) | **`5`** | **`5`** (`ExactQ6`, still required) | Exact |
| `7` | `[4, 6]` (Open Prob. 2) | `5` | `[5, 6]` | `[5, 6]` (`7`-round C++ UNSAT only; unrestricted OPEN) | **Open** |
| **`8`** | `[4, 6]` (Sec. 6(2) `<= 6`) | `5` | `[5, 6]` | **`6`** (`altitude_q8_exact`, `32*d <= 255`) | **NEW Exact (Thm. 6)** |
| `9` | `[4, 7]` | `5` (zero slack `k=5`, `pop=2`) | `[6, 7]` | `[6, 7]` (implied by `Q_8=6`, `ZeroSlackQ9`, & `LastEdge` `k=5`) | Open |
| `10, 11` | `[4, 8..9]` | `6` | `[6, 8..9]` | `[6, 8..9]` | Open |
| **`12`** | `[4, 9]` | `6` (zero slack `k=6`, `pop=2`) | `[6, 9]` | **`[7, 9]`** (`altitude_q12_ge_7`, `LastEdge`) | **NEW Tightened (Thm. 7)** |
| `13..16` | `[4, ceil(3d/4)]` | `7` | `[7, ceil(3d/4)]` | `[7, ceil(3d/4)]` | Open |
| **`17`** | `[5, 13]` | `7` (zero slack `k=7`, `pop=3`) | `[7, 13]` | **`[8, 13]`** (`altitude_q17_ge_8`, `LastEdge`) | **NEW Tightened (Thm. 7)** |
| `18` | `[5, 14]` | `8` (zero slack `k=8`, `pop=1`) | `[8, 14]` | `[8, 14]` (`pop(8)=1`, outside `LastEdge`) | Open |
| `19, 20` | `[5, 15]` | `9` | `[9, 15]` | `[9, 15]` | Open |
| **`21`** | `[5, 16]` | `9` (zero slack `k=9`, `pop=2`) | `[9, 16]` | **`[10, 16]`** (`altitude_q21_ge_10`, `LastEdge`) | **NEW Tightened (Thm. 7)** |
| `22, 23` | `[5..6, 17..18]` | `10` | `[10, 17..18]` | `[10, 17..18]` | Open |
| **`24`** | `[6, 18]` | `10` (zero slack `k=10`, `pop=2`) | `[10, 18]` | **`[11, 18]`** (general `altitude_qd_harper_last_edge`, `k=10`) | **NEW (general thm)** |

## Pure-`Init` Lean 4.37.0 Verification and Provenance

- **Zero-dependency library (`repro/lean/`):** Pins `leanprover/lean4:v4.37.0` (`8ace68f13a4e75a6379035dc8cb6366221ca8c1d`) with `"packages": []` in `lake-manifest.json` (`24` `.lean` files, `9,990` lines; `27` files in `repro/lean/`, `./<rel>` path-sorted sums SHA-256 `56214fa8..cfb4e8f6`): **`192` audited public theorems** (`152` inherited byte-identically from Version `1.0.0` + `11` shared `ExactCert.FarkasResolution` lemmas + `29` new follow-up theorems), **`181` private lemmas** (`373` theorems total), **`226` public definitions/structures/inductives**, and **`29` private definitions** = **`628` total named declarations**. Zero Mathlib, zero `sorry`, zero custom `axiom`, zero `native_decide`, zero `bv_decide`, zero `by decide`, zero `unsafe`/`partial`. Axiom split across all `192` public theorems: `14` zero-axiom, `12` `{propext}`, `7` `{Quot.sound, propext}`, `2` `{Classical.choice, propext}`, and `157` `{Classical.choice, Quot.sound, propext}`.
- **Stage 1 - Settled pre-edit Dual-ISA (`x86_64` and `aarch64`) reference archive:** Reference archive `ad53e8e8..9a5bd22e` passed `lake --wfail build` and `lake env leanchecker -v --fresh Audit` (`-DElab.async=false`) on both `x86_64-linux` (`241.2 s`) and `aarch64-linux` (`479.0 s`), yielding byte-identical cross-ISA digest `19f80ac5..7d853094` and byte-identical compact-JSON axiom digest `336406cd..25e5aebf`.
- **Stage 2 - Settled post-edit Dual-ISA (`x86_64` and `aarch64`) and `x86_64` multi-kernel verification (`repro/source_edits.json`, `repro/lean_verification_receipt.json`):** Zero theorem statements or types were edited (`edited_theorem_type_lines = 0`; strictly `3` `by decide` proof lines replaced with `omega`/`rfl`, `4` imports added to `HypercubeAltitude.lean`, and docstring headers synchronized). This exact read-only (`0555`/`0444` from `/`) public tree passed `verify.py --with-lean` on BOTH **`x86_64-linux` (`425.6 s`, `--fresh Audit` `110.2 s` / `223.3 s` standalone)** and **`aarch64-linux` (`447.7 s`, `--fresh Audit` `145.2 s`)**, matching bit-for-bit on **`axioms_sha256 = 3666b801..912b81ea`** (`0` axiom differences vs. pre-edit Dual-ISA; differs from `336406cd..` solely by default vs. compact JSON formatting on the identical `192`-entry map) and cross-ISA replay digest **`f3bf1d67..f42c9db9`** (`0` warnings, planted-false and corrupted-`.olean` controls refused, `14/14` paired accepted proofs `T01`-`T14`, `24/24` genuine fail-closed Lean mutants `M01`-`M14` & `S01`-`S10`, and `38/38` offline Python controls = `22` repository/hygiene/receipt + `16` combinatorial). On **`x86_64-linux`**, `leanexport` (`42,887,752` B, `858,379` lines, SHA-256 `5d408845..cfd7d24a`) was additionally checked by the independent Rust kernel **`nanoda 0.4.31`** (`5,010` declarations, `0` type errors, `13.3 s`).

## Repository Layout

- `latex/main.tex`, `latex/references.bib`, `latex/main.pdf` - Camera-ready 37-page manuscript, 44-entry verified BibTeX database (1:1 parity), and compiled vector PDF.
- `repro/lean/` - Zero-dependency pure-`Init` Lean `4.37.0` package (`HypercubeAltitude`, `27` files; `./<rel>` path-sorted sums SHA-256 `56214fa8..cfb4e8f6`).
- `repro/cpp/` - Auxiliary C++20 diagnostics strictly outside the Lean TCB: `product.cpp` (`Q_8` witness forest), `rounds.cpp` (proper `7`-round `Q_7` DFS UNSAT), and `include/rl_cert/{dag_closure,farkas_res,rational}.hpp`.
- `repro/verify_all.py` - Fast (`< 10 s`) Python `3.11+` stdlib-only, zero-float, read-only offline verifier (`22 + 16 = 38/38` refused controls).
- `repro/verify.py` - Full read-only offline verifier adding live Lean `4.37.0` build (`-DElab.async=false`), `192/192` `#print axioms`, `lake env leanchecker -v --fresh Audit`, planted-false and corrupted-`.olean` controls, and `14` paired proofs + `24` genuine mutants.
- `repro/lean_mutants.json`, `repro/lean_verification_receipt.json`, `repro/source_edits.json`, `repro/expected_output.json` - Machine-readable mutant suite, complete Dual-ISA and multi-kernel receipts, line-level provenance, and exact-integer combinatorial targets.
- `repro/README.md`, `repro/ATTRIBUTION.md`, `repro/LICENSE`, `repro/SHA256SUMS` - Reproducibility guide, exact 44-entry prior-art attribution, Apache-2.0 license, and inner checksum manifest.
- `README.md`, `LICENSE`, `CITATION.cff`, `.zenodo.json`, `SHA256SUMS` - Release overview, Apache-2.0 license, citation metadata, Zenodo metadata, and root checksum manifest.

## Offline Verification Commands

All Python commands require Python `3.11+` (standard library only; zero floating-point arithmetic in verification logic), run cleanly on a `0555`/`0444` read-only tree from `/`, and write zero `__pycache__` or stray files inside the repository.

```bash
# 1. Verify root and inner SHA-256 manifests
sha256sum -c --strict SHA256SUMS
(cd repro && sha256sum -c --strict SHA256SUMS)

# 2. Fast pure-stdlib offline verification (< 10 s; no Lean toolchain required)
python3 -I -B repro/verify_all.py

# 3. Full Lean 4.37.0 build, leanchecker --fresh Audit, 14 proofs, and 24 mutants
python3 -I -B repro/verify.py --with-lean

# 4. Full verification with an explicit Lean 4.37.0 release or elan directory
python3 -I -B repro/verify.py --with-lean --toolchain /path/to/lean-4.37.0

# 5. Optional auxiliary C++20 diagnostics (outside Lean TCB; build in /tmp)
g++ -std=c++20 -O2 -Wall -Wextra -Werror -fsanitize=address,undefined -Irepro/cpp/include repro/cpp/product.cpp -o /tmp/q8_product
/tmp/q8_product
g++ -std=c++20 -O2 -Wall -Wextra -Werror -fsanitize=address,undefined repro/cpp/rounds.cpp -o /tmp/q7_rounds
/tmp/q7_rounds
```

### Exit-Code Contract

- `0` - All checks passed (`VERDICT: PASS`).
- `1` - Integrity mismatch, malformed manifest/JSON, unhashed stray file, Lean hygiene failure, mathematical mismatch, or mutant refusal failure.
- `2` - Missing required file listed in `SHA256SUMS` (damaged copy), missing or invalid `--toolchain` / Lean `4.37.0` binaries, missing `--out` parent directory, or unrecognized CLI flag (for example passing `--with-lean` to `verify_all.py`, which directs users to `verify.py --with-lean`).

## License

Apache License, Version 2.0 (`LICENSE`). See `repro/ATTRIBUTION.md` for exact 44-entry prior-art attribution and companion release DOIs. No GitHub Actions workflows (`.github/workflows/`) are included; all verification runs locally and offline.
