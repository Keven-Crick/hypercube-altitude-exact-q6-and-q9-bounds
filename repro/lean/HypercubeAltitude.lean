import HypercubeAltitude.Graph
import HypercubeAltitude.Hypercube
import HypercubeAltitude.Harper
import HypercubeAltitude.Pedestrian
import HypercubeAltitude.ExactQ6
import HypercubeAltitude.ZeroSlackQ9
import HypercubeAltitude.UpperBounds
import HypercubeAltitude.Barriers
import HypercubeAltitude.Charge
import HypercubeAltitude.LastEdge
import HypercubeAltitude.OrderedFlower
import HypercubeAltitude.ExactQ8

/-!
# Exact Hypercube Altitudes `f(Q_6) = 5` and `f(Q_8) = 6`, Infinite Zero-Slack Extensions, and Structural Barriers (`HypercubeAltitude`)

Author: Keven Crick
Pure-`Init` Lean `4.37.0` (`import Init`, zero Mathlib, zero `sorry`/`axiom`/`native_decide`/`bv_decide`/`by decide`/`unsafe`).

Umbrella root module re-exporting all `192` audited public theorems (`152` inherited from Version `1.0.0`,
`11` shared `ExactCert.FarkasResolution` library lemmas, and `29` follow-up theorems) addressing hypercube
altitude bounds for Shashanka Kulamarva (*Altitude of Hypercubes: A Counterexample to the Conjecture
and an Improved Upper Bound*, `arXiv:2612.43876v1`, 2026-12-27):

1. **Exact Altitude `f(Q_6) = 5` & General `6`-Regular `K_{2,3}`-Free Bipartite Theorem (`ExactQ6`, `UpperBounds`):**
   `bipartite_k23free_6reg_altitude_ge_5`, `altitude_q6_ge_5`, `altitude_q6_exact`.
2. **Exact Altitude `f(Q_8) = 6` via Opposite-Runner Centred-Trace Charging (`Charge`, `Fork*`, `FarkasResolution`, `ExactQ8`):**
   `gk_charge`, `gk_cube_trail_cap`, `q8_no_trail_cap_six`, `verify_sound`, `budget_of_table`, `charge_bridge`,
   `fork_degree_bound` (`32 * d ≤ 255`), `eliminate_degree`, `altitude_qd_ge_6_of_ge_8`, `altitude_q8_ge_6`,
   `altitude_q8_exact` (`f(Q_7) ∈ {5, 6}` remains open).
3. **Zero-Slack Pedestrian Breaking `f(Q_9) ≥ 6` & Infinite Last-Edge Equality Extensions (`ZeroSlackQ9`, `LastEdge`, `UpperBounds`):**
   `q9Cert_valid`, `cube_trail_q9_properties` (also supplying the universal `≤ 9`-edge trail cap for `ExactQ8`),
   `altitude_q9_ge_6`, `altitude_qd_ge_6_of_ge_9`, `altitude_q9_bracket`, `altitude_qd_harper_last_edge`,
   `harperZeta_jump_four_mul_add_three`, `altitude_qd_harper_last_edge_infinite`,
   `altitude_q12_ge_7`, `altitude_q17_ge_8`, `altitude_q21_ge_10`.
4. **Exact All-`d` Harper–Lindsey–Hart Edge-Isoperimetric & Pedestrian Lower Bounds (`Harper`, `Pedestrian`, `UpperBounds`):**
   `hart_superadd`, `harper_edge_isoperimetric`, `pedestrian_double_blocked_ineq`,
   `altitude_qd_harper_lb`, `altitude_q13_ge_7`, `altitude_q18_ge_8`, `altitude_q19_ge_9`, `altitude_q22_ge_10`.
5. **Cartesian-Product Subadditivity, `Q_4` Counterexample, and Exact Small Values (`UpperBounds`):**
   `altitude_cartesian_subadd`, `altitude_cube_subadd`, `altitude_q4_le_3`,
   `altitude_qd_le_three_quarters`, `altitude_q0_exact` .. `altitude_q6_exact`.
6. **Structural Barriers & Complete Initial-Segment Ordered Flower (`Barriers`, `OrderedFlower`):**
   `single_trail_wall_k7`, `extend_edge_list`, `flower_stepKeys_nodup`, `ordered_flower` (closing
   Mechanization Boundary 2 on the rank-`< 4m` initial segment), and `class_ordering_linear_barrier`
   (`≥ ⌊(a + b)/2⌋ + 1` for every 2-part class ordering `O(A, B, ≺)`).
-/
