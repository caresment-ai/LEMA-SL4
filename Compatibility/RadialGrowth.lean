import Compatibility.FamilyBounds
import Compatibility.TwoLists

/-! A squaring estimate with factor strictly below two contradicts
logarithmic growth from below, even up to a fixed additive constant. -/
noncomputable section
namespace LEMA.LL.Radial
open Families Thompson Shear Finset
set_option maxHeartbeats 3200000

theorem amplify (A : ℕ → ℝ) (C : ℝ)
    (step : ∀ t : ℕ, 1 ≤ t → A (t^2) ≤ 199/100*A t + C)
    (lower : ∀ t : ℕ, 1 ≤ t → lg t ≤ A t) : False := by
  let B := 2*|C|
  have b : 0 ≤ B := by unfold B; positivity
  have cb : C + B ≤ 199/100*B := by
    unfold B
    linarith [le_abs_self C,abs_nonneg C]
  have v (n : ℕ) (t : ℕ) (ht : 1 ≤ t) :
      (1+(n:ℝ)/200)*lg t ≤ A t+B := by
    induction n generalizing t with
    | zero => simpa using (lower t ht).trans (le_add_of_nonneg_right b)
    | succ n ih =>
      have s := ih (t^2) (one_le_pow₀ ht)
      have e : lg (t^2) = 2*lg t := by
        unfold lg
        rw [Nat.cast_pow,Real.log_pow]
        norm_num
      rw [e] at s
      have p : 0 ≤ lg t := Real.log_nonneg (by exact_mod_cast ht)
      push_cast
      linarith only [s,step t ht,cb,p,mul_nonneg (Nat.cast_nonneg (α := ℝ) n) p]
  have p : 0 < lg 2 := Real.log_pos (by norm_num)
  obtain ⟨n,hn⟩ := exists_nat_gt (200*(A 2+B)/lg 2)
  have w := (div_lt_iff₀ p).mp hn
  linarith only [p,w,v n 2 (by decide)]

theorem noLog (A : ℕ → ℝ) (C : ℝ)
    (step : ∀ t : ℕ, 1 ≤ t → A (t^2) ≤ 199/100*A t + C)
    (c b : ℝ) (hc : 0 ≤ c) (lower : ∀ t : ℕ, 1 ≤ t → lg t ≤ c*A t+b) : False := by
  apply amplify (fun t => c*A t+b) (c*C - 99/100*b) _ lower
  intro t ht
  linarith only [mul_le_mul_of_nonneg_left (step t ht) hc]

-- A finite-subset formulation, with no counting measure API required.
def ExpBalls (f : Z4 → ℝ) : Prop :=
  ∃ b c : ℝ, 0 ≤ c ∧ ∀ (s : Finset Z4) (R : ℝ), 0 ≤ R →
    (∀ g ∈ s, f g ≤ R) → (s.card:ℝ) ≤ Real.exp (c*R+b)

def ray (t : ℕ) : Z4 := shear t ⟨1,0,0,0⟩

theorem rayInj : Function.Injective ray := by
  intro m n e
  have v := congrArg (fun g : Z4 => g.val 0 2) e
  have w : (m:ℤ)*1 = (n:ℤ)*1 := v
  simpa using w

theorem counting (f : Z4 → ℝ) (A : ℕ → ℝ) (nn : ∀ t, 0 ≤ A t)
    (spread : ∀ t : ℕ, 1 ≤ t → ∀ i : ℕ, i < t → f (ray i) ≤ 6*A t)
    (C : ℝ) (step : ∀ t : ℕ, 1 ≤ t → A (t^2) ≤ 199/100*A t + C) :
    ¬ ExpBalls f := by
  classical
  rintro ⟨b,c,hc,h⟩
  apply noLog A C step (6*c) b (by positivity)
  intro t ht
  have v := h ((range t).image ray) (6*A t) (by have := nn t; positivity) (by
    intro g hg
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hg
    exact spread t ht i (mem_range.mp hi))
  rw [card_image_of_injective _ rayInj,card_range] at v
  have q := Real.log_le_log (by exact_mod_cast (show 0 < t by omega)) v
  rw [Real.log_exp] at q
  unfold lg
  linarith only [q]

end LEMA.LL.Radial
