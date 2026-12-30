import HypercubeAltitude.ForkMatrix
import HypercubeAltitude.ForkData
import HypercubeAltitude.ForkCoverage
import HypercubeAltitude.ForkBudget
import HypercubeAltitude.ForkBridge
import HypercubeAltitude.FarkasResolution
import HypercubeAltitude.UpperBounds

/-!
# Exact altitude of the eight-dimensional cube
Keven Crick. A port pays for a step in a *completed* runner trail. Opposite
traversals of each edge jointly pay at least 64; a runner pays at most 255.
-/
namespace HypercubeAltitude
open Fork

/-- No six-edge path would force the strict degree bound 32d ≤ 255. -/
theorem fork_degree_bound {d : Nat} {φ : EdgeOrdering (cubeGraph d)}
    (hno : ¬ HasIncPath (cubeGraph d) φ 6) : d * 32 ≤ 255 := by
  have hp : matrixOk cross8 32 (words8.flatMap (ports charge8))
      (words8.flatMap (ports charge8)) = true := by
    rw [ps8_eq]
    exact matrix8
  have hb := budget_of_table words8 cross8 charge8 32 255 sums8 hp
  exact charge_bridge hno (verify_sound hno checked8) hb

open ExactCert.FarkasResolution in
/-- Eliminate d using the nonnegative row multipliers 1, 32. -/
theorem eliminate_degree (d : Nat) (h : d * 32 ≤ 255) (hd : 8 ≤ d) : False := by
  let M : Nat → V := fun i _ => if i = 0 then 32 else -1
  let b := pair 255 (-8)
  let y := pair 1 32
  apply farkas 2 1 M b y
  · intro i hi
    unfold y pair
    split <;> omega
  · intro j _
    rfl
  · change (0 : Int) + 1 * 255 + 32 * (-8) < 0; omega
  · refine ⟨fun _ => Int.ofNat d, ?_⟩
    intro i hi
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl
    · change 0 + 32 * (d : Int) ≤ 255
      clear hd
      omega
    · change 0 + (-1) * (d : Int) ≤ -8
      clear h
      omega

theorem altitude_qd_ge_6_of_ge_8 {d : Nat} (hd : 8 ≤ d) : HasAltitudeGe (cubeGraph d) 6 := by
  intro φ
  by_cases h : HasIncPath (cubeGraph d) φ 6
  · exact h
  · exact False.elim (eliminate_degree d (fork_degree_bound h) hd)

theorem altitude_q8_ge_6 : HasAltitudeGe (cubeGraph 8) 6 :=
  altitude_qd_ge_6_of_ge_8 (Nat.le_refl 8)

theorem altitude_q8_exact : HasExactAltitude (cubeGraph 8) 6 :=
  ⟨altitude_q8_ge_6, altitude_qd_le_three_quarters 8⟩

end HypercubeAltitude
