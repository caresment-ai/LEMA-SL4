import Compatibility.RadialFinal
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-! From summability to the exponential ball bound. -/
noncomputable section
namespace LEMA.LL.Radial
open Matrix Thompson Finset
set_option maxHeartbeats 3500000

theorem finiteSums {f : Z4 → ℝ} {a D : ℝ} (ha : 0 ≤ a)
    (h : ∀ S : Finset Z4, ∑ g ∈ S, Real.exp (-a*f g) ≤ D) : ExpBalls f := by
  refine ⟨D,a,ha,?_⟩
  intro S R _ mem
  have v : ∑ _g ∈ S, Real.exp (-a*R) ≤ D := by
    refine le_trans (sum_le_sum ?_) (h S)
    intro g hg
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (mem g hg) (neg_nonpos.mpr ha))
  rw [sum_const,nsmul_eq_mul] at v
  apply le_of_mul_le_mul_right _ (Real.exp_pos (-a*R))
  rw [← Real.exp_add,show a*R+D + -a*R = D by ring]
  exact v.trans (le_trans (by linarith : D ≤ D + 1) (Real.add_one_le_exp D))

theorem notSummable {f : Z4 → ℝ} (h : ¬ ExpBalls f) (a : ℝ) (ha : 0 ≤ a) :
    ¬ Summable (fun g => Real.exp (-a*f g)) := by
  intro hs
  apply h
  exact finiteSums ha (D := ∑' g, Real.exp (-a*f g))
    (fun S => hs.sum_le_tsum S (fun _ _ => (Real.exp_pos _).le))

end LEMA.LL.Radial
