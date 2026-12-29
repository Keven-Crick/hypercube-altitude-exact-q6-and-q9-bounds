# Exact Altitude of the Six-Dimensional Hypercube, Zero-Slack Pedestrian Breaking for Q_9, and Structural Barriers in Pure-Init Lean 4

**Author:** Keven Crick (`kevencrick@icloud.com`, ORCID [0009-0005-1705-5205](https://orcid.org/0009-0005-1705-5205), Independent Researcher)
**Version:** 1.0.0 (December 29, 2026) | **License:** Apache-2.0
**Version DOI:** [10.5281/zenodo.25772110](https://doi.org/10.5281/zenodo.25772110) | **Concept DOI:** [10.5281/zenodo.25772109](https://doi.org/10.5281/zenodo.25772109)
**Repository:** [https://github.com/Keven-Crick/hypercube-altitude-exact-q6-and-q9-bounds](https://github.com/Keven-Crick/hypercube-altitude-exact-q6-and-q9-bounds)

This repository archives the camera-ready manuscript (`latex/main.tex`, `latex/references.bib`, `latex/main.pdf`, 28 pages, 32 references in exact 1:1 BibTeX parity, 3 inline vector TikZ figures, zero embedded rasters, zero Type-3 fonts) and the complete zero-dependency pure-`Init` Lean `4.37.0` offline reproducibility suite (`repro/`: 22 hashed files plus `repro/SHA256SUMS`, `"packages": []`, zero Mathlib, zero precompiled `.olean` binaries, and zero `.github/workflows/` CI files).

## Theorem-to-Lean-File Citation Map

All `152` public theorems (`293` total named declarations across `7,338` lines of pure-`Init` Lean `4.37.0`, standard axioms `{propext, Classical.choice, Quot.sound}` only) are re-exported by `repro/lean/HypercubeAltitude.lean` and `100%` axiom-audited in `repro/lean/Audit.lean`.

| Manuscript Result | Primary Lean 4 Identifiers (`HypercubeAltitude.*`) | Source File Path |
|---|---|---|
| Theorem 1: General `6`-regular `K_{2,3}`-free bipartite `f(G) >= 5` & `f(Q_6) >= 5` | `bipartite_k23free_trail6_rigid`, `bipartite_k23free_trail_len_le6`, `partner_must_also_repeat_q6`, `bipartite_k23free_6reg_altitude_ge_5`, `altitude_q6_ge_5`, `altitude_qd_ge_5_of_ge_6` | `repro/lean/HypercubeAltitude/ExactQ6.lean` |
| Theorem 1 (exact value): `f(Q_6) = 5` | `altitude_q6_exact` | `repro/lean/HypercubeAltitude/UpperBounds.lean` |
| Theorem 2: Zero-slack break `f(Q_9) >= 6` & `310`-node kernel-`rfl` certificate | `evalMask_inj`, `q9Cert_valid`, `checkKill_sound`, `checkFutCert_sound`, `cube_trail_q9_properties`, `partner_must_also_repeat_q9`, `altitude_q9_ge_6`, `altitude_qd_ge_6_of_ge_9` | `repro/lean/HypercubeAltitude/ZeroSlackQ9.lean` |
| Theorem 2 (bracket): `6 <= f(Q_9) <= 7` | `altitude_q9_bracket` (and `altitude_q7_bracket`, `altitude_q8_bracket`) | `repro/lean/HypercubeAltitude/UpperBounds.lean` |
| Theorem 3(a),(c): Double-blocking `+ 2*B_2` pedestrian inequality & exact De Silva-Harper staircase | `pedestrian_double_blocked_ineq`, `pedRun_eq_gkRun_of_nodup`, `double_blocked_at_mutual_first_repeat`, `altitude_qd_harper_lb`, `zero_slack_double_blocked_contradiction` | `repro/lean/HypercubeAltitude/Pedestrian.lean` |
| Theorem 3(b): Exact Hart superadditivity & Harper-Lindsey-Hart upper bound `e(S) <= zeta(card(S))` | `hart_superadd`, `harper_edge_isoperimetric` | `repro/lean/HypercubeAltitude/Harper.lean` |
| Theorem 3(c) discrete values: `Q_13 >= 7`, `Q_18 >= 8`, `Q_19 >= 9`, `Q_22 >= 10` | `altitude_q13_ge_7`, `altitude_q18_ge_8`, `altitude_q19_ge_9`, `altitude_q22_ge_10` | `repro/lean/HypercubeAltitude/UpperBounds.lean` |
| Theorem 4: `f(G box H) <= f(G) + f(H)`, `f(Q_4) = 3`, `f(Q_d) <= ceil(3d/4)`, exact `Q_0..Q_6` | `altitude_cartesian_subadd`, `altitude_cube_subadd`, `checkQ4SymmProp_valid`, `checkQ4NoPath4_valid`, `altitude_q4_le_3`, `altitude_qd_le_three_quarters`, `bipartite_5reg_altitude_ge_4`, `altitude_q0_exact`..`altitude_q6_exact` | `repro/lean/HypercubeAltitude/UpperBounds.lean` |
| Theorem 5(a),(b): `4`-cycle flower wall `T_inc(7) = inf` & `2`-part class-ordering linear floor `>= floor((a+b)/2) + 1` | `flower_no_simple_7path`, `single_trail_wall_k7`, `class_ordering_linear_barrier` | `repro/lean/HypercubeAltitude/Barriers.lean` |
| Foundations: Simple graphs, proper weak orderings, pure-Nat `Q_d` geometry | `altitude_le_of_proper_weak_ordering`; `cubeGraph_regular`, `cubeGraph_bipartite`, `cubeGraph_k23free`, `altitude_cube_mono` | `repro/lean/HypercubeAltitude/Graph.lean`, `repro/lean/HypercubeAltitude/Hypercube.lean` |
| Complete Axiom Audit (`152/152` public theorems) | `#print axioms` on every public theorem | `repro/lean/Audit.lean` |

## Contribution Classification and Compounding Leverage

Following a four-category contribution taxonomy (*Original Discovery*, *Rediscovery + Extension*, *Formalization*, *Independent Verification*), with a dated bounded public literature check on 2026-12-29 UTC across arXiv, Crossref, Zenodo, and public GitHub repositories (paywalled venues and unindexed preprints were not exhaustively audited, so no absolute global priority claim is made):

| Result Cluster | Contribution Badge(s) | Scope, Key Prior Art, and Explicit Boundaries |
|---|---|---|
| Theorem 1: `f(G) >= 5` for every nonempty `6`-regular `K_{2,3}`-free bipartite graph `G`, hence exact `f(Q_6) = 5` | **Original Discovery**, **Formalization** | Pure conceptual proof with zero computer search. Settles the `Q_6` half of Section 6 Open Problem 2 of Kulamarva ([arXiv:2612.43876v1](https://arxiv.org/abs/2612.43876v1), 27 Dec 2026); `f(Q_7) in {5, 6}` remains open. |
| Theorem 2: Zero-slack pedestrian breaking `f(Q_9) >= 6` and `6 <= f(Q_9) <= 7` | **Original Discovery**, **Formalization** | Breaks the second zero-slack Harper-Hart wall (`2*zeta_6 - 5 = 9`), tightening `Q_9` from Kulamarva Table 1 `[4, 7]` and from the derived De Silva Lemma 3 + Harper baseline `[5, 7]` to `[6, 7]`. The `310`-node pure-data tree `q9CertData` (`258` main + `52` future, `216` kill leaves, `10` canonical `L9` trail-edge patterns) is verified inside Lean's kernel by `rfl` with pure-`Init` soundness; the offline Python DFS generator sits strictly outside the TCB. |
| Theorem 3: Enhanced `+ 2*B_2` double-blocking pedestrian inequality, Hart superadditivity, Harper-Lindsey-Hart bound, and `Q_13 >= 7`, `Q_18 >= 8`, `Q_19 >= 9`, `Q_22 >= 10` | **Rediscovery + Extension**, **Formalization** | Extends the swap-unless-blocked pedestrian method of Lavrov and Loh (2016, `doi:10.1002/rsa.20592`; crediting Friedgut via Winkler 2007) and De Silva, Molla, Pfender, Retter, and Tait (2016, `doi:10.37236/5036`, Lemma 3) with the exact `+ 2*B_2` double-blocking bonus, paired with separate formalizations of Harper (1964), Lindsey (1964), and Hart (1976, sole author). *Mechanization Boundary 1:* `harper_edge_isoperimetric` proves the upper inequality `e(S) <= zeta(card(S))` only (initial-segment attainment is an informal corollary). |
| Theorem 4: `f(G box H) <= f(G) + f(H)`, `f(Q_4) = 3` (each class is a `4`-edge matching of `Q_4`), `f(Q_d) <= ceil(3d/4)`, exact `f(Q_0)..f(Q_6)` | **Formalization**, **Independent Verification** | Mechanizes Kulamarva (`arXiv:2612.43876v1`) Theorem 3(a)/(b), Theorem 4 (`G box H`, not Calderbank-Chung-Sturtevant 1984), Lemma 18, Corollary 19, Theorem 5 (`ceil(3d/4)` and `Q_5 = 4`), Theorem 15 (`Q_4 = 3`), and Remark 20 in pure-`Init` Lean `4.37.0`. |
| Theorem 5: `4`-cycle flower single-trail wall `T_inc(7) = inf` and `2`-part class-ordering linear floor `>= floor((a+b)/2) + 1` | **Original Discovery**, **Formalization** | Shows that this single-trail length-cap argument does not settle `Q_12` (`k = 7`, `2*zeta_7 - 6 = 12`), and rules out `2`-part class orderings `O(A, B, <)` reaching `<= d/2` or `o(d)` (unrestricted `Theta(d)` vs. `o(d)` growth in Section 6 Open Problem 1 stays open). *Mechanization Boundary 2:* `single_trail_wall_k7` formalizes walk length, vertex range, cube/flower steps, and the `<= 7`-vertex cap on `isFlowerEdge m`; pairwise edge distinctness and ordering extension to `Q_{2m}` are elementary 2-line informal steps outside that signature. |

- **Compounding Leverage:** (1) `Graph`, `Hypercube`, and `Harper` form a standalone zero-dependency pure-`Init` Lean 4 library for finite simple graphs, hypercube bit-flip geometry, and exact Harper-Lindsey-Hart isoperimetry; (2) `Pedestrian` provides reusable Graham-Kleitman runner and swap-unless-blocked pedestrian invariants with exact prefix coupling and the `+ 2*B_2` double-blocking bonus; (3) `ZeroSlackQ9` demonstrates a compact `310`-node kernel-`rfl` direction-slot certificate architecture (`evalMask`) transferable to higher-dimensional cube trail problems; and (4) `Barriers` provides sharp negative templates delineating single-trail walls and `2`-part quotient orderings.

## Hypercube Altitude Progression (`d = 0..22`)

Kulamarva (`arXiv:2612.43876v1`) Table 1 starts at `d = 1` and groups `6 <= d <= 16` into `[4, ceil(3d/4)]` (giving `[4, 7]` at `Q_9` and `[4, 8]` at `Q_10`), while De Silva et al. (2016) Lemma 3 combined with exact Harper-Lindsey-Hart `zeta_k` gives the intermediate discrete staircase `2*zeta_k - (k - 1) < d`:

| `d` | Kulamarva Table 1 | De Silva Lem. 3 + Harper `zeta_k` | This Work (`HypercubeAltitude`) | Status |
|---:|---|---|---|---|
| `0..3` | `d` (`d >= 1`) | `d` | `d` (`altitude_q0_exact`..`altitude_q3_exact`) | Exact |
| `4` | `3` (Thm 3(b), Thm 15) | `3` | `3` (`altitude_q4_exact`) | Exact |
| `5` | `4` (Thm 5) | `3` | `4` (`altitude_q5_exact`) | Exact |
| `6` | `[4, 5]` (Open Prob. 2) | `4` (zero slack `k=5`) | **`5`** (`altitude_q6_exact`) | **Exact (Theorem 1)** |
| `7, 8` | `[4, 6]` | `5` | `[5, 6]` (`altitude_q7_bracket`, `altitude_q8_bracket`) | Open (`Q_7` in Open Prob. 2) |
| `9` | `[4, 7]` | `5` (zero slack `k=6`) | **`[6, 7]`** (`altitude_q9_bracket`) | **Tightened (Theorem 2)** |
| `10` | `[4, 8]` | `6` | `[6, 8]` (`altitude_qd_ge_6_of_ge_9`) | Open |
| `11, 12` | `[4, 9]` | `6` (`Q_12` zero slack `k=7`) | `[6, 9]` | Open (next wall `Q_12`, `T_inc(7) = inf`) |
| `13` | `[4, 10]` | `7` (`2*zeta_7 - 6 = 12 < 13`) | `[7, 10]` (`altitude_q13_ge_7`) | Open |
| `18` | `[5, 14]` | `8` (`2*zeta_8 - 7 = 17 < 18`) | `[8, 14]` (`altitude_q18_ge_8`) | Open |
| `19` | `[5, 15]` | `9` (`2*zeta_9 - 8 = 18 < 19`) | `[9, 15]` (`altitude_q19_ge_9`) | Open |
| `22` | `[5, 17]` | `10` (`2*zeta_10 - 9 = 21 < 22`) | `[10, 17]` (`altitude_q22_ge_10`) | Open |

## Pure-`Init` Lean 4.37.0 Verification and Honest Provenance

- **Zero-dependency library (`repro/lean/`):** Pins `leanprover/lean4:v4.37.0` (`8ace68f13a4e75a6379035dc8cb6366221ca8c1d`) with `"packages": []` in `lake-manifest.json` (`10` `.lean` files, `7,338` lines): **`152` public audited theorems** (`100%` checked via `#print axioms` in `Audit.lean`), **`61` private lemmas** (`213` theorems total), **`74` public definitions/structures/inductives**, and **`6` private definitions** = **`293` total named declarations**. Zero Mathlib, zero `sorry`, zero custom `axiom`, zero `native_decide`, zero `bv_decide`, zero `by decide`, zero `unsafe`/`partial`. Axiom split across all `152` public theorems: `11` zero-axiom, `11` `{propext}`, `4` `{Quot.sound, propext}`, `1` (`q9Cert_valid`) `{Classical.choice, propext}`, and `125` `{Classical.choice, Quot.sound, propext}`.
- **Stage 1 — Pre-comment-scrub Dual-ISA (`x86_64` and `aarch64`) settlement:** Two independent clean-room suites verified the pre-hygiene reference archive (`1f18157d...`) with `lake --wfail build HypercubeAltitude Audit` and `lake env leanchecker -v --fresh Audit`, producing byte-identical cross-ISA digests on both `x86_64` and `aarch64`: author replay digest `8e791f79...` (`152` public theorems; `256.0 s` on `x86_64`, `120.0 s` on `aarch64`) and independent clean-room audit digest `a6bd31e2...` (all `293` named declarations under `-DElab.async=false`; `226.7 s` on `x86_64`, `204.6 s` on `aarch64`).
- **Stage 2 — Post-comment-scrub `x86_64`-only equivalence, Rust `nanoda`, and offline replay (`repro/source_edits.json`):** Zero lines of Lean code were altered (`edited_lean_code_lines = 0`; strictly `32` comment lines across `10` `.lean` files). On **`x86_64` only**: `leanexport` dumps of all `152` public theorems before and after those `32` comment edits are `100%` byte-identical (`35,383,483` bytes, `707,539` lines, SHA-256 `5b2e4304...`), the `293`-declaration axiom digest remains byte-identical (`a6bd31e2...`), the independent Rust kernel **`nanoda` (`0.4.31`)** verified all **`4,283`** exported declarations with `0` type errors in `6.1 s`, and offline `verify.py --with-lean` verified the exact read-only `0555`/`0444` files of `repro/lean/` from `/` in `228.8 s` (`12/12` paired semantic twins accepted, `20/20` genuine fail-closed Lean mutants refused, `0` signature-mismatch checks).
- **Honest negative-control disclosure:** Historical pre-publication Lean checks (`10/10`) consisted of `3/10` genuine semantic/certificate/arithmetic refutations and `7/10` direct type-signature mismatches; the public suite replaces them entirely with `12/12` paired accepted-twin / refused-mutant semantic probes (`M01`-`M12`) plus `8/8` deep source-module proof/hypothesis/certificate mutations (`S01`-`S08`) = **`20/20` genuine fail-closed Lean mutants** (`repro/lean_mutants.json`) alongside **`32/32` refused offline Python controls** in `repro/verify_all.py` (`20` in-memory single-fault damaged-copy/integrity/hygiene/receipt controls plus `12` mutated-input combinatorial negative controls).

## Repository Layout

- `latex/main.tex`, `latex/references.bib`, `latex/main.pdf` - Camera-ready 28-page manuscript, 32-entry verified BibTeX database (1:1 parity), and compiled vector PDF.
- `repro/lean/` - Zero-dependency pure-`Init` Lean `4.37.0` package (`HypercubeAltitude`, `13` files; `./<rel>` path-sorted sums SHA-256 `8a58263c..5c6f50ea`).
- `repro/verify_all.py` - Fast (`< 10 s`) Python `3.11+` stdlib-only, zero-float, read-only offline verifier (`20 + 12 = 32/32` refused controls).
- `repro/verify.py` - Full read-only offline verifier adding live Lean `4.37.0` build (`-DElab.async=false`), `152/152` `#print axioms`, `lake env leanchecker -v --fresh Audit`, planted-false and corrupted-`.olean` controls, and `12` paired twins + `20` genuine mutants.
- `repro/lean_mutants.json`, `repro/lean_verification_receipt.json`, `repro/source_edits.json`, `repro/expected_output.json` - Machine-readable mutant suite, complete verification receipts, comment-only provenance, and exact-integer combinatorial targets.
- `repro/README.md`, `repro/ATTRIBUTION.md`, `repro/LICENSE`, `repro/SHA256SUMS` - Reproducibility documentation, exact 32-entry prior-art attribution, Apache-2.0 license, and inner checksum manifest.
- `README.md`, `LICENSE`, `CITATION.cff`, `.zenodo.json`, `SHA256SUMS` - Release overview, Apache-2.0 license, citation metadata, Zenodo metadata, and root checksum manifest.

## Offline Verification Commands

All commands require Python `3.11+` (standard library only), run cleanly on a `0555`/`0444` read-only tree from `/`, and write zero `__pycache__` or stray files.

```bash
# 1. Verify root and inner SHA-256 manifests
sha256sum -c --strict SHA256SUMS
(cd repro && sha256sum -c --strict SHA256SUMS)

# 2. Fast pure-stdlib offline verification (< 10 s; no Lean toolchain required)
python3 -I -B repro/verify_all.py

# 3. Full Lean 4.37.0 build, leanchecker --fresh Audit, 12 twins, and 20 mutants
python3 -I -B repro/verify.py --with-lean

# 4. Full verification with an explicit Lean 4.37.0 release or elan directory
python3 -I -B repro/verify.py --with-lean --toolchain /path/to/lean-4.37.0
```

### Exit-Code Contract

- `0` - All checks passed (`VERDICT: PASS`).
- `1` - Integrity mismatch, malformed manifest/JSON, unhashed stray file, Lean hygiene failure, mathematical mismatch, or mutant refusal failure.
- `2` - Missing required file listed in `SHA256SUMS` (damaged copy), missing or invalid `--toolchain` / Lean `4.37.0` binaries, missing `--out` parent directory, or unrecognized CLI flag (for example passing `--with-lean` to `verify_all.py`).

## License

Apache License, Version 2.0 (`LICENSE`). See `repro/ATTRIBUTION.md` for exact 32-entry prior-art attribution and companion release DOIs. No GitHub Actions workflows (`.github/workflows/`) are included; all verification runs locally and offline.
