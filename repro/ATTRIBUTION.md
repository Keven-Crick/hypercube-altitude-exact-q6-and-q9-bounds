# Attribution, Prior Art, and License Disclosures

Copyright (c) 2026 Keven Crick. All code, Lean 4 proof modules, verification scripts, and documentation in this repository (Version `1.0.0`, Version DOI `10.5281/zenodo.25772110`, Concept DOI `10.5281/zenodo.25772109`) are released under the **Apache License, Version 2.0** (`LICENSE`). No third-party code or Lean dependencies (`lake-manifest.json` has `"packages": []`) are bundled in this repository.

This document maintains **exact 32-entry bibliography parity** with `latex/references.bib` (4 direct target/pedestrian works + 13 classical and modern monotone-path works + 9 edge-isoperimetric and bipartite Turan works + 6 formal-verification and companion pure-`Init` Lean 4 combinatorics releases = `32` entries).

## A. Primary Problem Source, Hypercube Altitude, and Pedestrian Method (4 entries)

1. **Shashanka Kulamarva (2026), *Altitude of Hypercubes: A Counterexample to the Conjecture and an Improved Upper Bound*, `arXiv:2612.43876v1` (27 Dec 2026):**
   - Establishes `f(Q_d) = d` for `1 <= d <= 3` (**Theorem 3(a)**), refutes the conjecture `f(Q_d) = d` by proving `f(Q_4) = 3` (**Theorem 3(b)**, **Definition 12** class orderings `O(A, B, <)`, **Theorem 15**), proves general Cartesian-product subadditivity `f(G box H) <= f(G) + f(H)` (**Theorem 4**; **Lemma 18** and **Corollary 19** for `Q_{m+n}`), proves `f(Q_d) <= ceil(3d/4)` and `f(Q_5) = 4` (**Theorem 5**), and discusses the general slope `1 - s/m` (**Remark 20**).
   - **Table 1** records the grouped bound `4 <= f(Q_d) <= ceil(3d/4)` for all `6 <= d <= 16` (in particular `4 <= f(Q_9) <= 7` and `4 <= f(Q_10) <= 8`).
   - **Section 6 Open Problem 1** asks whether the unrestricted altitude `f(Q_d)` is `Theta(d)` or `o(d)` (without restricting to 2-part class orderings); our `class_ordering_linear_barrier` applies strictly to 2-part class orderings `O(A, B, <)` and leaves unrestricted asymptotic growth open.
   - **Section 6 Open Problem 2** asks for exact values of **both** `f(Q_6)` and `f(Q_7)`; our `altitude_q6_exact` settles the `Q_6` half (`f(Q_6) = 5`) while `f(Q_7) in {5, 6}` remains open.

2. **Jessica De Silva, Theodore Molla, Florian Pfender, Troy Retter, and Michael Tait (2016), *Increasing Paths in Edge-Ordered Graphs: The Hypercube and Random Graph*, The Electronic Journal of Combinatorics 23(2), #P2.15 (`doi:10.37236/5036`; preprint `arXiv:1502.03146v1`, 10 Feb 2015):**
   - **Lemma 3** gives the exact induced-edge pedestrian lower-bound threshold `2 * zeta_k(G) - (k - 1) < d => f(G) >= k`, which combined with exact Harper-Lindsey-Hart `zeta_5 = 5` yields the derived baseline `f(Q_9) >= 5` (and `zeta_6 = 7` yields `f(Q_10) >= 6`).
   - **Theorem 5** proves the non-asymptotic lower bound `f(Q_d) >= ceil(d / log_2 d)` for all `d >= 2` (asymptotic order `Omega(d / log d)`).

3. **Mikhail Lavrov and Po-Shen Loh (2016), *Increasing Hamiltonian paths in random edge orderings*, Random Structures & Algorithms 48(3):588-611 (`doi:10.1002/rsa.20592`; preprint `arXiv:1403.0948v1`, 4 Mar 2014):**
   - Section 1 introduces the swap-unless-blocked pedestrian variant for simple increasing paths and credits Ehud Friedgut (via Peter Winkler) for the pedestrian formulation of the Graham-Kleitman argument.

4. **Peter Winkler (2007), *Mathematical Mind-Benders*, A K Peters / CRC Press, Wellesley, MA (`doi:10.1201/b15447`):**
   - Popularizes the pedestrian swap formulation of the Graham-Kleitman monotonicity argument (crediting Ehud Friedgut).

## B. Classical and Modern Monotone Paths and Altitude of Graphs (13 entries)

5. **V. Chvatal and J. Komlos (1971)**, *Some Combinatorial Theorems on Monotonicity*, Canadian Mathematical Bulletin 14(2):151-157 (`doi:10.4153/cmb-1971-028-8`).
6. **R. L. Graham and D. J. Kleitman (1973)**, *Increasing paths in edge ordered graphs*, Periodica Mathematica Hungarica 3(1-2):141-148 (`doi:10.1007/bf02018469`).
7. **A. R. Calderbank, F. R. K. Chung, and D. G. Sturtevant (1984)**, *Increasing sequences with nonzero block sums and increasing paths in edge-ordered graphs*, Discrete Mathematics 50:15-28 (`doi:10.1016/0012-365x(84)90031-1`). (General Cartesian-product subadditivity `f(G box H) <= f(G) + f(H)` is credited to Kulamarva Theorem 4, not Calderbank-Chung-Sturtevant.)
8. **A. Bialostocki and Y. Roditty (1987)**, *A monotone path in an edge-ordered graph*, International Journal of Mathematics and Mathematical Sciences 10(2):315-320 (`doi:10.1155/s0161171287000383`).
9. **Y. Roditty, B. Shoham, and R. Yuster (2001)**, *Monotone paths in edge-ordered sparse graphs*, Discrete Mathematics 226(1-3):411-417 (`doi:10.1016/s0012-365x(00)00174-6`).
10. **Raphael Yuster (2001)**, *Large Monotone Paths in Graphs with Bounded Degree*, Graphs and Combinatorics 17(3):579-587 (`doi:10.1007/s003730170031`).
11. **C. M. Mynhardt, A. P. Burger, T. C. Clark, B. Falvai, and N. D. R. Henderson (2005)**, *Altitude of regular graphs with girth at least five*, Discrete Mathematics 294(3):241-257 (`doi:10.1016/j.disc.2005.02.007`).
12. **Jan Katrenic and Gabriel Semanisin (2010)**, *Finding monotone paths in edge-ordered graphs*, Discrete Applied Mathematics 158(15):1624-1632 (`doi:10.1016/j.dam.2010.05.018`).
13. **Kevin G. Milans (2017)**, *Monotone paths in dense edge-ordered graphs*, Journal of Combinatorics 8(3):423-437 (`doi:10.4310/joc.2017.v8.n3.a2`; preprint `arXiv:1509.02143v1`).
14. **Anders Martinsson (2019)**, *Most edge-orderings of K_n have maximal altitude*, Random Structures & Algorithms 54(3):559-585 (`doi:10.1002/rsa.20803`; preprint `arXiv:1605.07204v3`).
15. **Matija Bucic, Matthew Kwan, Alexey Pokrovskiy, Benny Sudakov, Tuan Tran, and Adam Zsolt Wagner (2020)**, *Nearly-linear monotone paths in edge-ordered graphs*, Israel Journal of Mathematics 238(2):663-685 (`doi:10.1007/s11856-020-2035-7`; preprint `arXiv:1809.01468v3`).
16. **Michael Anastos, Sahar Diskin, Dor Elboim, and Michael Krivelevich (2024)**, *Climbing up a random subgraph of the hypercube*, Electronic Communications in Probability 29:1-13 (`doi:10.1214/24-ecp639`; preprint `arXiv:2311.16631v2`).
17. **Peter Graham (2026)**, *No linear lower bound for increasing paths in edge-ordered complete graphs, answering a question of Bucic, Kwan, Pokrovskiy, Sudakov, Tran and Wagner*, Zenodo Version v2 (28 Dec 2026, `doi:10.5281/zenodo.25726848`; Concept DOI `doi:10.5281/zenodo.25705847`). Addresses edge-ordered complete graphs `K_n`, distinct from hypercubes `Q_d`.

## C. Hypercube Edge-Isoperimetric Inequalities and Extremal Bipartite Graphs (9 entries)

Three separate foundational hypercube edge-isoperimetric papers, followed by modern expositions and Zarankiewicz/bipartite Turan context for `K_{2,3}`-free graphs:

18. **L. H. Harper (1964)**, *Optimal Assignments of Numbers to Vertices*, Journal of the Society for Industrial and Applied Mathematics 12(1):131-135 (`doi:10.1137/0112012`).
19. **John H. Lindsey II (1964)**, *Assignment of Numbers to Vertices*, The American Mathematical Monthly 71(5):508-516 (`doi:10.1080/00029890.1964.11992272`).
20. **A. J. Bernstein (1967)**, *Maximally Connected Arrays on the n-Cube*, SIAM Journal on Applied Mathematics 15(6):1485-1489 (`doi:10.1137/0115129`).
21. **Sergiu Hart (1976, sole author)**, *A note on the edges of the n-cube*, Discrete Mathematics 14(2):157-163 (`doi:10.1016/0012-365x(76)90058-3`).
22. **Bela Bollobas and Imre Leader (1991)**, *Edge-isoperimetric inequalities in the grid*, Combinatorica 11(4):299-314 (`doi:10.1007/bf01275667`).
23. **Imre Leader (1991)**, *Discrete isoperimetric inequalities*, in *Probabilistic Combinatorics and Its Applications*, Proc. Sympos. Appl. Math. 44:57-80, AMS (`doi:10.1090/psapm/044/1141923`).
24. **L. H. Harper (2004)**, *Global Methods for Combinatorial Isoperimetric Problems*, Cambridge Studies in Advanced Mathematics 90, Cambridge University Press (`doi:10.1017/CBO9780511616679`).
25. **T. Kovari, V. Sos, and P. Turan (1954)**, *On a problem of K. Zarankiewicz*, Colloquium Mathematicum 3(1):50-57 (`doi:10.4064/cm-3-1-50-57`).
26. **Zoltan Furedi (1996)**, *New Asymptotics for Bipartite Turan Numbers*, Journal of Combinatorial Theory, Series A 75(1):141-144 (`doi:10.1006/jcta.1996.0067`).

## D. Formal Verification Foundation and Companion Pure-Init Lean 4 Combinatorics Releases (6 entries)

27. **Leonardo de Moura and Sebastian Ullrich (2021)**, *The Lean 4 Theorem Prover and Programming Language*, CADE-28, LNCS 12699:625-635, Springer (`doi:10.1007/978-3-030-79876-5_37`).
28. **Mario Carneiro (2024)**, *Lean4Lean: Verifying a Typechecker for Lean, in Lean*, `arXiv:2403.14064v3` (21 Mar 2024).
29. **Keven Crick (2026)**, *Divisorial Gonality and Scramble Number of Two-Subset Kneser Graphs*, Zenodo v1.0.0 (`doi:10.5281/zenodo.25393322`; Concept DOI `doi:10.5281/zenodo.25393321`).
30. **Keven Crick (2026)**, *Exact Scramble Number, Divisorial Gonality, and Strict Separation on KG(8, 3) with Pure Lean 4 Formalization for Three-Subset Kneser Graphs*, Zenodo v1.0.1 (`doi:10.5281/zenodo.25431797`; Concept DOI `doi:10.5281/zenodo.25428334`).
31. **Keven Crick (2026)**, *A Four-Test Upper Bound on Transversal Numbers of k-Uniform Hypergraphs with Property (7, 2)*, Zenodo v1.2.0 (`doi:10.5281/zenodo.25390600`; Concept DOI `doi:10.5281/zenodo.25382787`).
32. **Keven Crick (2026)**, *fincert: Certified YES/NO Answers for Finite Combinatorial Claims*, Zenodo v0.2.0 (`doi:10.5281/zenodo.25395376`; Concept DOI `doi:10.5281/zenodo.25390354`).
