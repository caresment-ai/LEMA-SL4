import Compatibility.LatticeCell

/-! A one-sided undistortion estimate and a square-integrable quotient
height give a square-integrable word cocycle on an almost minimal cell. -/
noncomputable section
namespace LEMA.LL.Lattice
open Thompson Radial Suspension MeasureTheory Set
open scoped Classical
set_option maxHeartbeats 650000

variable (p : Gauge)

/-- Only the upper bound for shortest word length is used. -/
def comparison : Prop :=
  ∃ (S : Finset Z4) (A : ℝ), 0 ≤ A ∧ ∀ a : Z4, ∃ w : List Z4,
    (∀ b ∈ w, b ∈ S) ∧ w.prod = a ∧ (w.length : ℝ) ≤ A*(1+p.L (liftZ a))

theorem shortest (h : comparison p) :
    ∃ (s : Spelling) (A : ℝ), 0 ≤ A ∧
      ∀ a : Z4, ((s.spell a).length : ℝ) ≤ A*(1+p.L (liftZ a)) := by
  obtain ⟨S,A,hA,h⟩ := h
  let ok (a : Z4) (n : ℕ) := ∃ w : List Z4, (∀ b ∈ w, b ∈ S) ∧ w.prod = a ∧ w.length = n
  have ex (a : Z4) : ∃ n, ok a n := by
    obtain ⟨w,hw,ha,_⟩ := h a
    exact ⟨w.length,w,hw,ha,rfl⟩
  have aux (a : Z4) : ∃ w : List Z4,
      (∀ b ∈ w, b ∈ S) ∧ w.prod = a ∧ w.length = Nat.find (ex a) := Nat.find_spec (ex a)
  choose w hw using aux
  have least (v : List Z4) (hv : ∀ b ∈ v, b ∈ S) : (w v.prod).length ≤ v.length := by
    rw [(hw v.prod).2.2]
    exact Nat.find_min' (ex v.prod) (show ok v.prod v.length from ⟨v,hv,rfl,rfl⟩)
  refine ⟨⟨S,w,fun a => (hw a).1,fun a => (hw a).2.1,least⟩,A,hA,?_⟩
  intro a
  obtain ⟨v,hv,ha,hb⟩ := h a
  have e := least v hv
  rw [ha] at e
  exact le_trans (Nat.cast_le.mpr e) hb

variable (d : ChoiceOfCell)

theorem repIn (x : G4) : rep d x ∈ region d := by
  change d.χ (liftZ (d.χ x)⁻¹ * x) = 1
  rw [d.equiv,inv_mul_cancel]

theorem ambientBound (near : ∀ x ∈ region d, p.L x ≤ height p x + 1)
    (x : G4) (hx : x ∈ region d) (g : G4) :
    1+p.L (liftZ (d.χ (x*g))) ≤ 2*(height p x+(p.L g+2)) := by
  have e : liftZ (d.χ (x*g)) = x*g*(rep d (x*g))⁻¹ := by
    apply (eq_mul_inv_iff_mul_eq).mpr
    unfold rep
    rw [map_inv,mul_inv_cancel_left]
  rw [e]
  have u := p.mul (x*g) (rep d (x*g))⁻¹
  rw [p.inv] at u
  have v := near (rep d (x*g)) (repIn d _)
  have he : height p (rep d (x*g)) = height p (x*g) := heightShift p _ _
  rw [he] at v
  linarith only [u,v,p.mul x g,near x hx,heightRight p x g]

theorem squareBound (a u v w : ℝ) (hw : 0 ≤ w) (hb : w ≤ a*(2*(u+v))) :
    w^2 ≤ 8*a^2*(u^2+v^2) := by
  have s := pow_le_pow_left₀ hw hb 2
  nlinarith only [s, mul_nonneg (sq_nonneg a) (sq_nonneg (u-v))]

variable {μ : Measure G4}

theorem pointwiseMoment (vol : μ (region d) = 1)
    (near : ∀ x ∈ region d, p.L x ≤ height p x + 1)
    (hi : IntegrableOn (fun x => height p x ^ 2) (region d) μ)
    (w : Spelling) (A : ℝ) (hA : 0 ≤ A)
    (hw : ∀ a : Z4, ((w.spell a).length : ℝ) ≤ A*(1+p.L (liftZ a))) (g : G4) :
    IntegrableOn (fun x => cost w (d.χ (x*g))) (region d) μ := by
  letI : IsProbabilityMeasure (μ.restrict (region d)) :=
    ⟨by rw [Measure.restrict_apply MeasurableSet.univ,univ_inter,vol]⟩
  have m : Measurable (fun x => cost w (d.χ (x*g))) :=
    (rawMeasurable d (cost w)).comp (measurable_mul_const g)
  unfold IntegrableOn at hi ⊢
  apply ((hi.add (integrable_const ((p.L g+2)^2))).const_mul (8*A^2)).mono'
    m.aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ := μ) d.borel] with x hx
  change ‖cost w (d.χ (x*g))‖ ≤ 8*A^2*(height p x ^ 2+(p.L g+2)^2)
  unfold cost
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  exact squareBound _ _ _ _ (Nat.cast_nonneg _)
    ((hw _).trans (mul_le_mul_of_nonneg_left (ambientBound p d near x hx g) hA))

theorem domainOfHeight (vol : μ (region d) = 1)
    (near : ∀ x ∈ region d, p.L x ≤ height p x + 1)
    (hi : IntegrableOn (fun x => height p x ^ 2) (region d) μ)
    (cmp : comparison p) : Nonempty (Domain μ) := by
  obtain ⟨w,A,hA,hw⟩ := shortest p cmp
  exact ⟨⟨d.χ,d.equiv,d.borel,vol,w,pointwiseMoment p d vol near hi w A hA hw⟩⟩

end LEMA.LL.Lattice
