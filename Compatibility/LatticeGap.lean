import Compatibility.LatticeCell

/-! Spectral gap on bounded test functions implies an L² bound for an
unbounded height. The left side of the gap is twice the variance. -/
noncomputable section
namespace LEMA.LL.Lattice
open Thompson Radial Suspension MeasureTheory Set
open scoped Classical ENNReal
set_option maxHeartbeats 650000

def osc (f : G4 → ℝ) (z : G4 × G4) := (f z.1 - f z.2)^2

def invariant (f : G4 → ℝ) : Prop := ∀ (a : Z4) x, f (liftZ a*x) = f x

def gap (p : Gauge) (ν : Measure G4) : Prop :=
  ∃ C R : ℝ, 0 ≤ C ∧ 0 ≤ R ∧
    ∀ f : G4 → ℝ, Measurable f → invariant f → (∃ b : ℝ, ∀ x, |f x| ≤ b) →
      ∃ g : G4, p.L g ≤ R ∧
        (∫⁻ z, ENNReal.ofReal (osc f z) ∂(ν.prod ν)) ≤
          ENNReal.ofReal C * ∫⁻ x, ENNReal.ofReal ((f (x*g) - f x)^2) ∂ν

theorem clip (x y b : ℝ) : |min x b - min y b| ≤ |x-y| := by
  have a := le_abs_self (x-y)
  have c := neg_le_abs (x-y)
  rw [abs_le]
  simp only [min_def]
  split_ifs <;> constructor <;> linarith

variable (p : Gauge)

def cut (n : ℕ) (x : G4) : ℝ := min (height p x) (n:ℝ)

theorem cutBorel (n : ℕ) : Measurable (cut p n) :=
  (heightBorel p).min measurable_const

theorem cutBound (n : ℕ) (x : G4) : |cut p n x| ≤ (n:ℝ) := by
  rw [abs_of_nonneg (show 0 ≤ cut p n x from le_min (heightNonneg p x) (Nat.cast_nonneg _))]
  exact min_le_right _ _

theorem oscMeasurable {f : G4 → ℝ} (m : Measurable f) : Measurable (osc f) :=
  ((m.comp measurable_fst).sub (m.comp measurable_snd)).pow_const 2

theorem cutMono : Monotone (fun n z => ENNReal.ofReal (osc (cut p n) z)) := by
  intro i j h z
  apply ENNReal.ofReal_le_ofReal
  unfold osc cut
  apply sq_le_sq.mpr
  have a := clip (min (height p z.1) (j:ℝ)) (min (height p z.2) (j:ℝ)) (i:ℝ)
  rw [min_assoc,min_assoc,min_eq_right (show (i:ℝ) ≤ (j:ℝ) by exact_mod_cast h)] at a
  exact a

variable {ν : Measure G4} [IsProbabilityMeasure ν]

theorem cutEnergy (h : gap p ν) :
    ∃ B : ℝ≥0∞, B < ∞ ∧ ∀ n : ℕ,
      (∫⁻ z, ENNReal.ofReal (osc (cut p n) z) ∂(ν.prod ν)) ≤ B := by
  obtain ⟨C,R,_,hR,h⟩ := h
  refine ⟨ENNReal.ofReal C * ENNReal.ofReal (R^2),
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top,?_⟩
  intro n
  have inv : invariant (cut p n) := by
    intro a x
    unfold cut
    rw [heightShift]
  obtain ⟨g,hg,hb⟩ := h (cut p n) (cutBorel p n) inv ⟨n,cutBound p n⟩
  apply hb.trans
  refine mul_le_mul_of_nonneg_left ?_ bot_le
  have v : (∫⁻ _ : G4, ENNReal.ofReal (R^2) ∂ν) = ENNReal.ofReal (R^2) := by simp
  rw [← v]
  apply lintegral_mono
  intro x
  apply ENNReal.ofReal_le_ofReal
  apply sq_le_sq.mpr
  rw [abs_of_nonneg hR]
  exact (clip (height p (x*g)) (height p x) (n:ℝ)).trans ((heightDiff p x g).trans hg)

theorem oscIntegrable (h : gap p ν) : Integrable (osc (height p)) (ν.prod ν) := by
  obtain ⟨B,hB,c⟩ := cutEnergy p h
  refine ⟨(oscMeasurable (heightBorel p)).aestronglyMeasurable,?_⟩
  apply (hasFiniteIntegral_iff_ofReal (ae_of_all _ (fun z =>
    show 0 ≤ osc (height p) z from sq_nonneg _))).mpr
  let f (n : ℕ) (z : G4 × G4) := ENNReal.ofReal (osc (cut p n) z)
  have m (n : ℕ) : Measurable (f n) := (oscMeasurable (cutBorel p n)).ennreal_ofReal
  have v : (∫⁻ z, ⨆ n, f n z ∂(ν.prod ν)) ≤ B := by
    rw [lintegral_iSup m (cutMono p)]
    exact iSup_le c
  apply lt_of_le_of_lt (lintegral_mono ?_) (v.trans_lt hB)
  intro z
  obtain ⟨n,hn⟩ := exists_nat_gt (max (height p z.1) (height p z.2))
  apply le_iSup_of_le n
  change ENNReal.ofReal (osc (height p) z) ≤ f n z
  unfold f osc cut
  rw [min_eq_left (max_lt_iff.mp hn).1.le,min_eq_left (max_lt_iff.mp hn).2.le]

theorem heightSquare (h : gap p ν) : Integrable (fun x => (height p x)^2) ν := by
  obtain ⟨y,hy⟩ := (oscIntegrable p h).prod_left_ae.exists
  have b := (hy.add (integrable_const ((height p y)^2))).const_mul (2:ℝ)
  apply b.mono' ((heightBorel p).pow_const 2).aestronglyMeasurable
  refine ae_of_all _ fun x => ?_
  change ‖height p x ^ 2‖ ≤ 2*((height p x - height p y)^2 + (height p y)^2)
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  nlinarith only [sq_nonneg (height p x - 2*height p y)]

end LEMA.LL.Lattice
