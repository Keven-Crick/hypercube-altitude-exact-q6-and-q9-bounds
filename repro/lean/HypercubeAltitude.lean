import HypercubeAltitude.Graph
import HypercubeAltitude.Hypercube
import HypercubeAltitude.Harper
import HypercubeAltitude.Pedestrian
import HypercubeAltitude.ExactQ6
import HypercubeAltitude.ZeroSlackQ9
import HypercubeAltitude.UpperBounds
import HypercubeAltitude.Barriers

/-!
# Exact Hypercube Altitude `f(Q_6) = 5`, Zero-Slack Breaking `f(Q_9) ≥ 6`, Exact All-`d` Harper–Hart Bounds, and Structural Barriers (`HypercubeAltitude`)

Author: Keven Crick
Pure-`Init` Lean `4.37.0` (`import Init`, zero Mathlib, zero `sorry`/`axiom`/`native_decide`/`unsafe`).

Umbrella root module re-exporting all verified theorems addressing the Q_6 half of Open Problem 2,
Table 1, and 2-part class orderings for Shashanka Kulamarva (*Altitude of Hypercubes: A Counterexample
to the Conjecture and an Improved Upper Bound*, `arXiv:2612.43876v1`, 2026-12-27):

1. **Exact Altitude `f(Q_6) = 5` & General `6`-Regular `K_{2,3}`-Free Bipartite Theorem (`ExactQ6`, `UpperBounds`):**
   `bipartite_k23free_6reg_altitude_ge_5`, `altitude_q6_ge_5`, `altitude_q6_exact`.
2. **Zero-Slack Pedestrian Breaking `f(Q_9) ≥ 6` (`ZeroSlackQ9`, `UpperBounds`):**
   `q9Cert_valid`, `cube_trail_q9_properties`, `altitude_q9_ge_6`, `altitude_qd_ge_6_of_ge_9`,
   `altitude_q9_bracket`.
3. **Exact All-`d` Harper–Hart–Lindsey Edge-Isoperimetric & Pedestrian Lower Bounds (`Harper`, `Pedestrian`, `UpperBounds`):**
   `hart_superadd`, `harper_edge_isoperimetric`, `pedestrian_double_blocked_ineq`,
   `altitude_qd_harper_lb`, `altitude_q13_ge_7`, `altitude_q18_ge_8`, `altitude_q19_ge_9`, `altitude_q22_ge_10`.
4. **Cartesian-Product Subadditivity, `Q_4` Counterexample, and Exact Small Values (`UpperBounds`):**
   `altitude_cartesian_subadd`, `altitude_cube_subadd`, `altitude_q4_le_3`,
   `altitude_qd_le_three_quarters`, `altitude_q0_exact` .. `altitude_q6_exact`.
5. **Two Sharp Structural Barriers (`Barriers`):**
   `single_trail_wall_k7` (`T_inc(7) = ∞` via 4-cycle flowers) and
   `class_ordering_linear_barrier` (`≥ ⌊(a + b)/2⌋ + 1` for every 2-part class ordering `O(A, B, ≺)`).
-/
