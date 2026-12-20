import Compatibility.ReturnMoment

/-! A counting lemma independent of the geometry of the section.
A positive score forces both a short return and a visit to a small chart. -/
noncomputable section
namespace LEMA.LL.Induction
open Thompson Radial MeasureTheory Finset
open scoped Classical
set_option maxHeartbeats 4400000

theorem scoreSum (f : Z4 → ℝ) (b c : ℝ)
    (balls : ∀ (s : Finset Z4) (R : ℝ), 0 ≤ R →
      (∀ g ∈ s, f g ≤ R) → (s.card:ℝ) ≤ Real.exp (c*R+b))
    (s : Finset Z4) (u : Z4 → Z4) (q : Z4 → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (upper : ∀ g, q g ≤ B) (short : ∀ g, 0 < q g → f (u g) ≤ B)
    (inj : ∀ g h, 0 < q g → 0 < q h → u g = u h → g = h) :
    ∑ g ∈ s, q g ≤ Real.exp (c*B+b)*B := by
  let t := s.filter (fun g => 0 < q g)
  have incl : t ⊆ s := filter_subset _ _
  have h : ∑ g ∈ s, q g ≤ ∑ g ∈ t, q g := by
    rw [← sum_sdiff incl]
    exact add_le_of_nonpos_left (sum_nonpos (by
      intro g hg
      exact le_of_not_gt fun e => (mem_sdiff.mp hg).2
        (mem_filter.mpr ⟨(mem_sdiff.mp hg).1,e⟩)))
  have card := balls (t.image u) B hB (by
    intro x hx
    obtain ⟨g,hg,rfl⟩ := mem_image.mp hx
    exact short g (mem_filter.mp hg).2)
  rw [card_image_of_injOn (by
    intro g hg j hj e
    exact inj g j (mem_filter.mp hg).2 (mem_filter.mp hj).2 e)] at card
  apply h.trans
  calc
    _ ≤ ∑ _g ∈ t, B := sum_le_sum fun g _ => upper g
    _ = (t.card:ℝ)*B := by rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right card hB

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

theorem countMean [IsProbabilityMeasure μ] (f : Z4 → ℝ) (nn : ∀ g, 0 ≤ f g)
    (u : Ω → Z4 → Z4) (w : Z4 → Ω → ℝ) (N : ℝ) (hn : 0 ≤ N)
    (hi : ∀ g, Integrable (fun z => f (u z g)) μ)
    (hw : ∀ g, Integrable (w g) μ) (cap : ∀ g z, w g z ≤ N)
    (mass : ∀ g, 2 ≤ ∫ z, w g z ∂μ)
    (sep : ∀ z g h, 0 < w g z → 0 < w h z → u z g = u z h → g = h)
    (ex : ExpBalls f) : ExpBalls (fun g => ∫ z, f (u z g) ∂μ) := by
  obtain ⟨b,c,hc,balls⟩ := ex
  refine ⟨c*N+b+N,c*N,mul_nonneg hc hn,?_⟩
  intro s R hr mem
  let B := (R+1)*N
  let q (g : Z4) (z : Ω) := (R+1)*w g z - f (u z g)
  have pos : 0 < R+1 := by positivity
  have int (g : Z4) : Integrable (q g) μ :=
    ((hw g).const_mul (R+1)).sub (hi g)
  have lo (g : Z4) (hg : g ∈ s) : R+1 ≤ ∫ z, q g z ∂μ := by
    unfold q
    rw [integral_sub ((hw g).const_mul (R+1)) (hi g),integral_const_mul]
    linarith only [mul_le_mul_of_nonneg_left (mass g) pos.le,mem g hg]
  have up (g : Z4) (z : Ω) : q g z + f (u z g) ≤ B := by
    unfold q B
    rw [sub_add_cancel]
    exact mul_le_mul_of_nonneg_left (cap g z) pos.le
  have visit (g : Z4) (z : Ω) (h : 0 < q g z) : 0 < w g z := by
    by_contra! h'
    exact (not_lt_of_ge (sub_nonpos.mpr
      ((mul_nonpos_of_nonneg_of_nonpos pos.le h').trans (nn _)))) h
  have bound (z : Ω) : ∑ g ∈ s, q g z ≤ Real.exp (c*B+b)*B :=
    scoreSum f b c balls s (u z) (fun g => q g z) B (mul_nonneg pos.le hn)
      (fun g => by linarith only [up g z,nn (u z g)])
      (fun g hg => by linarith only [up g z,hg])
      (fun g h hg hh => sep z g h (visit g z hg) (visit h z hh))
  have a : ∑ _g ∈ s, (R+1) ≤ ∫ z, ∑ g ∈ s, q g z ∂μ := by
    rw [integral_finsetSum s (fun g _ => int g)]
    exact sum_le_sum lo
  rw [sum_const,nsmul_eq_mul] at a
  have v := a.trans (integral_mono (integrable_finsetSum s (fun g _ => int g))
    (integrable_const _) bound)
  rw [integral_const,probReal_univ,one_smul] at v
  apply le_of_mul_le_mul_right _ pos
  apply v.trans
  rw [show c*N*R+(c*N+b+N) = c*B+b+N by unfold B; ring,Real.exp_add (c*B+b) N]
  have l : N ≤ Real.exp N := by linarith only [Real.add_one_le_exp N]
  unfold B
  rw [mul_comm (R+1) N,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left l (Real.exp_pos _).le) pos.le

end LEMA.LL.Induction
