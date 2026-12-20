import Compatibility.LatticeRoute

/-! Compact-set spectral gap in the mean-zero formulation.
The gap is independent of the ambient length and the lattice generators. -/
noncomputable section
namespace LEMA.LL.Lattice
open Thompson Radial Suspension MeasureTheory Set
open scoped Classical ENNReal
set_option maxHeartbeats 650000

def spectralGap (ν : Measure G4) : Prop :=
  ∃ (K : Set G4) (C : ℝ), IsCompact K ∧ 0 < C ∧
    ∀ f : G4 → ℝ, Measurable f → invariant f → (∃ b : ℝ, ∀ x, |f x| ≤ b) →
      (∫ x, f x ∂ν) = 0 →
      ∃ g ∈ K, (∫⁻ x, ENNReal.ofReal ((f x)^2) ∂ν) ≤
        ENNReal.ofReal C * ∫⁻ x, ENNReal.ofReal ((f (x*g)-f x)^2) ∂ν

variable {ν : Measure G4} [IsProbabilityMeasure ν]

theorem pairEstimate (f : G4 → ℝ) (hf : Measurable f) :
    (∫⁻ z, ENNReal.ofReal (osc f z) ∂(ν.prod ν)) ≤
      4 * ∫⁻ x, ENNReal.ofReal ((f x)^2) ∂ν := by
  let v (x : G4) := ENNReal.ofReal ((f x)^2)
  have mv : Measurable v := (hf.pow_const 2).ennreal_ofReal
  have a : (∫⁻ z, v z.1 ∂(ν.prod ν)) = ∫⁻ x, v x ∂ν :=
    (show MeasurePreserving Prod.fst (ν.prod ν) ν from measurePreserving_fst).lintegral_comp mv
  have b : (∫⁻ z, v z.2 ∂(ν.prod ν)) = ∫⁻ x, v x ∂ν :=
    (show MeasurePreserving Prod.snd (ν.prod ν) ν from measurePreserving_snd).lintegral_comp mv
  calc
    _ ≤ ∫⁻ z, 2 * (v z.1 + v z.2) ∂(ν.prod ν) := by
      apply lintegral_mono
      intro z
      have e : osc f z ≤ 2*((f z.1)^2+(f z.2)^2) := by
        unfold osc
        nlinarith only [sq_nonneg (f z.1+f z.2)]
      have u := ENNReal.ofReal_le_ofReal e
      rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),
          ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)] at u
      norm_num only [ENNReal.ofReal_ofNat] at u
      exact u
    _ = _ := by
      have mv₁ : Measurable (fun z : G4 × G4 => v z.1) := mv.comp measurable_fst
      rw [lintegral_const_mul' (2:ℝ≥0∞) _ (by norm_num),lintegral_add_left mv₁,a,b]
      change 2 * ((∫⁻ x, v x ∂ν) + ∫⁻ x, v x ∂ν) = 4 * ∫⁻ x, v x ∂ν
      ring

theorem gapOfSpectral (p : Gauge) (s : spectralGap ν) : gap p ν := by
  obtain ⟨K,C,k,hC,s⟩ := s
  obtain ⟨R,hR⟩ := boundedOnCompact p.L p.borel (fun a b => by
    linarith only [p.mul a b,p.nonneg a,p.nonneg b]) k
  refine ⟨4*C,max R 0,by positivity,le_max_right _ _,?_⟩
  intro f m inv bd
  obtain ⟨b,hb⟩ := bd
  let c := ∫ x, f x ∂ν
  let u := fun x => f x - c
  have mu : Measurable u := m.sub measurable_const
  have ui : invariant u := by intro a x; unfold u; rw [inv a x]
  have ub : ∃ t : ℝ, ∀ x, |u x| ≤ t :=
    ⟨b+|c|,fun x => by
      have v := abs_sub_le (f x) 0 c
      rw [sub_zero,zero_sub,abs_neg] at v
      exact v.trans (add_le_add (hb x) (le_refl _))⟩
  have fi : Integrable f ν := (integrable_const b).mono' m.aestronglyMeasurable
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hb x)
  have uz : (∫ x, u x ∂ν) = 0 := by
    unfold u
    rw [integral_sub fi (integrable_const c),integral_const]
    simp [c]
  obtain ⟨g,hg,h⟩ := s u mu ui ub uz
  refine ⟨g,(hR g hg).trans (le_max_left _ _),?_⟩
  have diff (x y : G4) : u x-u y = f x-f y := by unfold u; ring
  have same : osc f = osc u := by funext z; unfold osc; rw [diff]
  rw [same]
  simp only [diff] at h
  apply (pairEstimate (ν := ν) u mu).trans
  rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4),mul_assoc]
  norm_num only [ENNReal.ofReal_ofNat]
  exact mul_le_mul_of_nonneg_left h bot_le

variable {μ : Measure G4} [μ.IsMulLeftInvariant]

def transversal (D : Set G4) : Prop :=
  ∀ x : G4, ∃! a : Z4, liftZ a⁻¹ * x ∈ D

theorem selectCell {D : Set G4} (m : MeasurableSet D) (t : transversal D) :
    ∃ d : ChoiceOfCell, region d = D := by
  have v : ∀ x : G4, ∃ a : Z4,
      liftZ a⁻¹ * x ∈ D ∧ ∀ b : Z4, liftZ b⁻¹ * x ∈ D → b = a := t
  choose χ h using v
  have eqv (a : Z4) (x : G4) : χ (liftZ a * x) = a * χ x := by
    symm
    apply (h _).2
    rw [mul_inv_rev,map_mul,map_inv liftZ a,mul_assoc,inv_mul_cancel_left]
    exact (h x).1
  have E : {x : G4 | χ x = 1} = D := by
    ext x
    change χ x = 1 ↔ x ∈ D
    constructor
    · intro u
      have r := (h x).1
      rwa [u,inv_one,map_one,one_mul] at r
    · intro hx
      symm
      apply (h x).2
      rwa [inv_one,map_one,one_mul]
  exact ⟨⟨χ,eqv,E.symm ▸ m⟩,E⟩

theorem fromSpectral (p : Gauge) (d : ChoiceOfCell) (vol : μ (region d) = 1)
    (hg : spectralGap (μ.restrict (region d))) (cmp : comparison p) :
    Nonempty (Domain μ) := by
  letI : IsProbabilityMeasure (μ.restrict (region d)) :=
    ⟨by rw [Measure.restrict_apply MeasurableSet.univ,univ_inter,vol]⟩
  exact squareIntegrableLattice d p vol (gapOfSpectral p hg) cmp

theorem wordMomentFromGap (p : Gauge) {D : Set G4} (m : MeasurableSet D)
    (t : transversal D) (vol : μ D = 1) (hg : spectralGap (μ.restrict D))
    (cmp : comparison p) : Nonempty (Domain μ) := by
  obtain ⟨d,rfl⟩ := selectCell m t
  exact fromSpectral p d vol hg cmp

variable [μ.IsMulRightInvariant]

theorem allDimensions (p : Gauge) {D : Set G4} (m : MeasurableSet D)
    (t : transversal D) (vol : μ D = 1) (hg : spectralGap (μ.restrict D))
    (cmp : comparison p)
    {n : ℕ} (hn : 4 ≤ n) (l : Data (SLZ n)) :
    (¬ control (l.l 1)) ∧ ∀ a : ℝ, 0 ≤ a →
      ¬ Summable (fun g => Real.exp (-a*l.l 1 g)) := by
  obtain ⟨d⟩ := wordMomentFromGap p m t vol hg cmp
  exact ⟨higher d hn l,higherSum d hn l⟩

end LEMA.LL.Lattice
