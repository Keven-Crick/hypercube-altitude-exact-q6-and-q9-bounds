# Attribution, Prior Art, and License Disclosures

Copyright (c) 2026 Keven Crick. All code, Lean 4 proof modules, auxiliary C++20 diagnostics, verification scripts, and documentation in this repository (Version `2.0.0`, Concept DOI `10.5281/zenodo.25772109`, extending Version `1.0.0` `10.5281/zenodo.25772110`) are released under the **Apache License, Version 2.0** (`LICENSE`). No third-party code or Lean dependencies (`lake-manifest.json` has `"packages": []`) are bundled in this repository.

This document maintains **exact 44-entry bibliography parity** with `bib/references-verified.bib` (`6` direct target, Version `1.0.0` baseline, and pedestrian works + `23` classical and modern monotone-path, edge-ordered, and temporal-network works + `9` hypercube edge-isoperimetric and extremal bipartite works + `6` formal-verification and companion pure-`Init` Lean 4 combinatorics releases = `44` entries).

## Contribution-Badge and Anti-Inflation Disclosures

- **Exact public-theorem inventory (`192` audited public theorems):** `152` inherited byte-identically from Version `1.0.0` (`Graph`, `Hypercube`, `Harper`, `Pedestrian`, `ExactQ6`, `ZeroSlackQ9`, `UpperBounds`, `Barriers`) + `11` shared certificate-library lemmas (`ExactCert.FarkasResolution`) + `29` follow-up theorems (`Charge`, `Fork*`, `ExactQ8`, `LastEdge`, `OrderedFlower`).
- **Graham-Kleitman trail-cap attribution:** `gk_cube_trail_cap` and `q8_no_trail_cap_six` in `Charge.lean` are badged strictly as **Formalization** and **Independent Verification** of Graham and Kleitman (1973, Theorem 1: increasing trail bound `f*(G) >= 2|E|/n`, which already implies `f*(Q_d) >= d`). **Original Discovery** is reserved for future-dependent completed-trail charging (`gk_charge`) with opposite-runner centred-trace certificates (`32d <= 255`, exact `f(Q_8) = 6`), the infinite zero-slack last-edge equality theorem (`LastEdge.lean`: `Q_12 >= 7`, `Q_17 >= 8`, `Q_21 >= 10`, and all `popcount(k) >= 2`), and the complete initial-segment ordered flower (`OrderedFlower.lean`, closing Mechanization Boundary 2).
- **Auxiliary non-Lean C++20 trust boundary:** `cpp/product.cpp` (concrete `Q_8` `1,024`-edge permutation, `57,600`-state forest matching Kulamarva Section 5) and `cpp/rounds.cpp` (`5,255`-node exhaustive DFS excluding proper `7`-round matching orders of `Q_7`, equivalently local comparison DAG chain length `<= 7`, conceptually parallel to Mynhardt et al. 2005 Section 3 essential bilabellings) sit strictly **outside** the Lean trusted computing base. Unrestricted `f(Q_7) in {5, 6}` remains open.
- **Unification of `LastEdge` and `ZeroSlackQ9`:** Instantiating `altitude_qd_harper_last_edge` at `k = 5, d = 9` (`zeta(5) = 5`, `zeta(6) = 7`, `popcount(5) = 2 >= 2`, `2*zeta(6) - 5 = 9`) provides a second, certificate-free proof of `f(Q_9) >= 6`, while `ZeroSlackQ9.lean` (`cube_trail_q9_properties`) remains indispensable because its dimension-independent `<= 9`-edge trail cap powers `ExactQ8.lean` (`f(Q_8) = 6`), and `ExactQ6.lean` remains strictly necessary because `k = 4 = 2^2` has `popcount(4) = 1`.

## A. Primary Problem Source, Version 1.0.0 Baseline, Hypercube Altitude, and Pedestrian Method (6 entries)

1. **Shashanka Kulamarva (2026), *Altitude of Hypercubes: A Counterexample to the Conjecture and an Improved Upper Bound*, `arXiv:2612.43876v1` (27 Dec 2026):**
   - Establishes `f(Q_d) = d` for `1 <= d <= 3` (**Theorem 3(a)**), refutes the conjecture `f(Q_d) = d` by proving `f(Q_4) = 3` (**Theorem 3(b)**, **Definition 12** class orderings `O(A, B, <)`, **Theorem 15**), proves general Cartesian-product subadditivity `f(G box H) <= f(G) + f(H)` (**Theorem 4**; **Lemma 18** and **Corollary 19** for `Q_{m+n}`), proves `f(Q_d) <= ceil(3d/4)` and `f(Q_5) = 4` (**Theorem 5**), and discusses the general slope `1 - s/m` (**Remark 20**).
   - **Table 1** records the grouped bound `4 <= f(Q_d) <= ceil(3d/4)` for all `6 <= d <= 16` (in particular `Q_8: [4, 6]`, `Q_9: [4, 7]`, `Q_10: [4, 8]`, `Q_12: [4, 9]`), and **Section 5** verifies `Q_8 = Q_4 box Q_4` has `4,096` `6`-paths and `0` `7`-paths (yielding the upper bound `f(Q_8) <= 6`).
   - **Section 6 Open Problem 1** asks whether the unrestricted altitude `f(Q_d)` is `Theta(d)` or `o(d)` (without restricting to `2`-part class orderings); `class_ordering_linear_barrier` applies strictly to `2`-part class orderings `O(A, B, <)` and leaves unrestricted asymptotic growth open.
   - **Section 6 Open Problem 2** asks for exact values of **both** `f(Q_6)` and `f(Q_7)` (and notes `f(Q_8) <= 6`); `altitude_q6_exact` (`f(Q_6) = 5`) and `altitude_q8_exact` (`f(Q_8) = 6`) resolve `Q_6` and `Q_8`, while unrestricted `f(Q_7) in {5, 6}` remains open.

2. **Keven Crick (2026), *Exact Altitude of the Six-Dimensional Hypercube, Zero-Slack Pedestrian Breaking for Q_9, and Structural Barriers in Pure-Init Lean 4*, Zenodo Version `1.0.0` (29 Dec 2026, `doi:10.5281/zenodo.25772110`; Concept DOI `doi:10.5281/zenodo.25772109`):**
   - Direct baseline whose `8` library modules (`152` audited public theorems) are preserved `100%` byte-identically inside this Version `2.0.0` release.

3. **Douglas B. West, Kevin G. Milans, and Paul Horn (2012), *Increasing paths in edge ordered graphs*, University of Illinois Research Experience for Graduate Students (REGS) problem webpage (`https://dwest.web.illinois.edu/regs/increasing.html`, accessed 30 Dec 2026):**
   - Question 4 (Milans-West) poses the hypercube altitude problem for `Q_k`, observing `f(Q_3) = 3` and leaving `Q_4` open; also cites the unpublished `(7/12)n` upper bound of Alspach, Heinrich, and Graham on `K_n`.

4. **Jessica De Silva, Theodore Molla, Florian Pfender, Troy Retter, and Michael Tait (2016), *Increasing Paths in Edge-Ordered Graphs: The Hypercube and Random Graph*, The Electronic Journal of Combinatorics 23(2), #P2.15 (`doi:10.37236/5036`; preprint `arXiv:1502.03146v1`, 10 Feb 2015):**
   - **Lemma 3** gives the strict induced-edge pedestrian lower-bound threshold `2 * zeta_k(G) - (k - 1) < d => f(G) >= k`, which combined with exact Harper-Lindsey-Hart `zeta_k` yields the derived baseline `Q_7..Q_9 >= 5`, `Q_10..Q_12 >= 6`, `Q_13 >= 7`, `Q_18 >= 8`, `Q_19 >= 9`, `Q_22 >= 10`.
   - **Theorem 5** proves the non-asymptotic lower bound `f(Q_d) >= ceil(d / log_2 d)` for all `d >= 2` (asymptotic order `Omega(d / log d)`).

5. **Mikhail Lavrov and Po-Shen Loh (2016), *Increasing Hamiltonian paths in random edge orderings*, Random Structures & Algorithms 48(3):588-611 (`doi:10.1002/rsa.20592`; preprint `arXiv:1403.0948v1`, 4 Mar 2014):**
   - Section 1 introduces the swap-unless-blocked pedestrian variant for simple increasing paths and credits Ehud Friedgut (via Peter Winkler) for the pedestrian formulation of the Graham-Kleitman argument.

6. **Peter Winkler (2007), *Mathematical Mind-Benders*, A K Peters / CRC Press, Wellesley, MA (`doi:10.1201/b15447`):**
   - Popularizes the pedestrian swap formulation of the Graham-Kleitman monotonicity argument (crediting Ehud Friedgut).

## B. Classical and Modern Monotone Paths, Edge-Ordered Graphs, Temporal Networks, and Altitude of Graphs (23 entries)

7. **V. Chvatal and J. Komlos (1971)**, *Some Combinatorial Theorems on Monotonicity*, Canadian Mathematical Bulletin 14(2):151-157 (`doi:10.4153/cmb-1971-028-8`).
8. **R. L. Graham and D. J. Kleitman (1973)**, *Increasing paths in edge ordered graphs*, Periodica Mathematica Hungarica 3(1-2):141-148 (`doi:10.1007/bf02018469`). Theorem 1 proves the increasing trail bound `f*(G) >= 2|E|/n`, formalized for hypercubes in `Charge.lean` (`gk_cube_trail_cap`, `q8_no_trail_cap_six`).
9. **Vladimir Muller and Vojtech Rodl (1982)**, *Monotone paths in ordered graphs*, Combinatorica 2(2):193-201 (`doi:10.1007/bf02579318`).
10. **A. R. Calderbank, F. R. K. Chung, and D. G. Sturtevant (1984)**, *Increasing sequences with nonzero block sums and increasing paths in edge-ordered graphs*, Discrete Mathematics 50:15-28 (`doi:10.1016/0012-365x(84)90031-1`). (General Cartesian-product subadditivity `f(G box H) <= f(G) + f(H)` is credited to Kulamarva Theorem 4, not Calderbank-Chung-Sturtevant.)
11. **A. Bialostocki and Y. Roditty (1987)**, *A monotone path in an edge-ordered graph*, International Journal of Mathematics and Mathematical Sciences 10(2):315-320 (`doi:10.1155/s0161171287000383`).
12. **Jan Reiterman (1989)**, *A note on monotone paths in labeled graphs*, Combinatorica 9(2):231-232 (`doi:10.1007/bf02124684`).
13. **Y. Roditty, B. Shoham, and R. Yuster (2001)**, *Monotone paths in edge-ordered sparse graphs*, Discrete Mathematics 226(1-3):411-417 (`doi:10.1016/s0012-365x(00)00174-6`).
14. **Raphael Yuster (2001)**, *Large Monotone Paths in Graphs with Bounded Degree*, Graphs and Combinatorics 17(3):579-587 (`doi:10.1007/s003730170031`).
15. **David Kempe, Jon Kleinberg, and Amit Kumar (2002)**, *Connectivity and Inference Problems for Temporal Networks*, Journal of Computer and System Sciences 64(4):820-842 (`doi:10.1006/jcss.2002.1829`). Foundational time-respecting path model for edge-labeled temporal networks.
16. **Noga Alon (2003)**, *Problems and results in extremal combinatorics---I*, Discrete Mathematics 273(1-3):31-53 (`doi:10.1016/s0012-365x(03)00227-9`). Section 4, Proposition 4.1 proves `f(G) >= d` for maximum-degree-`d` graphs with girth `> d` and `> n(d-1)/2` edges.
17. **A. P. Burger, E. J. Cockayne, and C. M. Mynhardt (2005)**, *Altitude of small complete and complete bipartite graphs*, The Australasian Journal of Combinatorics 31:165-175.
18. **C. M. Mynhardt, A. P. Burger, T. C. Clark, B. Falvai, and N. D. R. Henderson (2005)**, *Altitude of regular graphs with girth at least five*, Discrete Mathematics 294(3):241-257 (`doi:10.1016/j.disc.2005.02.007`). Section 3 introduces essential bilabellings (local edge-comparison DAGs), conceptually parallel to the `7`-round matching-order chain-length characterization in `cpp/rounds.cpp`.
19. **Tomasz Dzido and Hanna Furmanczyk (2010)**, *Altitude of wheels and wheel-like graphs*, Open Mathematics 8(2):319-326 (`doi:10.2478/s11533-010-0017-4`).
20. **Jan Katrenic and Gabriel Semanisin (2010)**, *Finding monotone paths in edge-ordered graphs*, Discrete Applied Mathematics 158(15):1624-1632 (`doi:10.1016/j.dam.2010.05.018`).
21. **Kevin G. Milans (2017)**, *Monotone paths in dense edge-ordered graphs*, Journal of Combinatorics 8(3):423-437 (`doi:10.4310/joc.2017.v8.n3.a2`; preprint `arXiv:1509.02143v1`).
22. **Anders Martinsson (2019)**, *Most edge-orderings of K_n have maximal altitude*, Random Structures & Algorithms 54(3):559-585 (`doi:10.1002/rsa.20803`; preprint `arXiv:1605.07204v3`).
23. **Omer Angel, Asaf Ferber, Benny Sudakov, and Vincent Tassion (2020)**, *Long Monotone Trails in Random Edge-Labellings of Random Graphs*, Combinatorics, Probability and Computing 29(1):22-30 (`doi:10.1017/s096354831900018x`; preprint `arXiv:1808.07351`).
24. **Matija Bucic, Matthew Kwan, Alexey Pokrovskiy, Benny Sudakov, Tuan Tran, and Adam Zsolt Wagner (2020)**, *Nearly-linear monotone paths in edge-ordered graphs*, Israel Journal of Mathematics 238(2):663-685 (`doi:10.1007/s11856-020-2035-7`; preprint `arXiv:1809.01468v3`).
25. **Daniel Gerbner, Abhishek Methuku, Daniel T. Nagy, Domotor Palvolgyi, Gabor Tardos, and Mate Vizer (2023)**, *Turan problems for edge-ordered graphs*, Journal of Combinatorial Theory, Series B 160:66-113 (`doi:10.1016/j.jctb.2022.12.006`; preprint `arXiv:2001.00849`).
26. **Michael Anastos, Sahar Diskin, Dor Elboim, and Michael Krivelevich (2024)**, *Climbing up a random subgraph of the hypercube*, Electronic Communications in Probability 29:1-13 (`doi:10.1214/24-ecp639`; preprint `arXiv:2311.16631v2`).
27. **Igor Araujo, Simon Piga, Andrew Treglown, and Zimu Xiang (2024)**, *Tiling Edge-Ordered Graphs with Monotone Paths and Other Structures*, SIAM Journal on Discrete Mathematics 38:1808-1839 (`doi:10.1137/23m1572519`; preprint `arXiv:2305.07294v2`).
28. **Austin Eide, Martijn Gosgens, and Pawel Pralat (2025)**, *Direct Paths in the Temporal Hypercube*, `arXiv:2509.18931v1` (23 Sep 2025). Probabilistic temporal-hypercube model (distinct from worst-case altitude `f(Q_d)`).
29. **Peter Graham (2026)**, *No linear lower bound for increasing paths in edge-ordered complete graphs, answering a question of Bucic, Kwan, Pokrovskiy, Sudakov, Tran and Wagner*, Zenodo Version v2 (28 Dec 2026, `doi:10.5281/zenodo.25726848`; Concept DOI `doi:10.5281/zenodo.25705847`). Addresses edge-ordered complete graphs `K_n`, distinct from hypercubes `Q_d`.

## C. Hypercube Edge-Isoperimetric Inequalities and Extremal Bipartite Graphs (9 entries)

Three separate foundational hypercube edge-isoperimetric papers, followed by modern expositions and Zarankiewicz/bipartite Turan context for `K_{2,3}`-free graphs:

30. **L. H. Harper (1964)**, *Optimal Assignments of Numbers to Vertices*, Journal of the Society for Industrial and Applied Mathematics 12(1):131-135 (`doi:10.1137/0112012`).
31. **John H. Lindsey II (1964)**, *Assignment of Numbers to Vertices*, The American Mathematical Monthly 71(5):508-516 (`doi:10.1080/00029890.1964.11992272`).
32. **A. J. Bernstein (1967)**, *Maximally Connected Arrays on the n-Cube*, SIAM Journal on Applied Mathematics 15(6):1485-1489 (`doi:10.1137/0115129`).
33. **Sergiu Hart (1976, sole author)**, *A note on the edges of the n-cube*, Discrete Mathematics 14(2):157-163 (`doi:10.1016/0012-365x(76)90058-3`).
34. **Bela Bollobas and Imre Leader (1991)**, *Edge-isoperimetric inequalities in the grid*, Combinatorica 11(4):299-314 (`doi:10.1007/bf01275667`).
35. **Imre Leader (1991)**, *Discrete isoperimetric inequalities*, in *Probabilistic Combinatorics and Its Applications*, Proc. Sympos. Appl. Math. 44:57-80, AMS (`doi:10.1090/psapm/044/1141923`).
36. **L. H. Harper (2004)**, *Global Methods for Combinatorial Isoperimetric Problems*, Cambridge Studies in Advanced Mathematics 90, Cambridge University Press (`doi:10.1017/CBO9780511616679`).
37. **T. Kovari, V. Sos, and P. Turan (1954)**, *On a problem of K. Zarankiewicz*, Colloquium Mathematicum 3(1):50-57 (`doi:10.4064/cm-3-1-50-57`).
38. **Zoltan Furedi (1996)**, *New Asymptotics for Bipartite Turan Numbers*, Journal of Combinatorial Theory, Series A 75(1):141-144 (`doi:10.1006/jcta.1996.0067`).

## D. Formal Verification Foundation and Companion Pure-Init Lean 4 Combinatorics Releases (6 entries)

39. **Leonardo de Moura and Sebastian Ullrich (2021)**, *The Lean 4 Theorem Prover and Programming Language*, CADE-28, LNCS 12699:625-635, Springer (`doi:10.1007/978-3-030-79876-5_37`).
40. **Mario Carneiro (2024)**, *Lean4Lean: Verifying a Typechecker for Lean, in Lean*, `arXiv:2403.14064v3` (21 Mar 2024).
41. **Keven Crick (2026)**, *Divisorial Gonality and Scramble Number of Two-Subset Kneser Graphs*, Zenodo v1.0.0 (`doi:10.5281/zenodo.25393322`; Concept DOI `doi:10.5281/zenodo.25393321`).
42. **Keven Crick (2026)**, *Exact Scramble Number, Divisorial Gonality, and Strict Separation on KG(8, 3) with Pure Lean 4 Formalization for Three-Subset Kneser Graphs*, Zenodo v1.0.1 (`doi:10.5281/zenodo.25431797`; Concept DOI `doi:10.5281/zenodo.25428334`).
43. **Keven Crick (2026)**, *A Four-Test Upper Bound on Transversal Numbers of k-Uniform Hypergraphs with Property (7, 2)*, Zenodo v1.2.0 (`doi:10.5281/zenodo.25390600`; Concept DOI `doi:10.5281/zenodo.25382787`).
44. **Keven Crick (2026)**, *fincert: Certified YES/NO Answers for Finite Combinatorial Claims*, Zenodo v0.2.0 (`doi:10.5281/zenodo.25395376`; Concept DOI `doi:10.5281/zenodo.25390354`).
