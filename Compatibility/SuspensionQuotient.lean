import Compatibility.SuspensionDomain
import Compatibility.SuspensionProduct

/-! Pushing Haar restricted to the fundamental cell onto the quotient.
Right invariance is proved by comparing two fundamental cells. -/
noncomputable section
namespace LEMA.LL.Suspension
open Thompson Radial Induction MeasureTheory Set
open scoped Classical
set_option maxHeartbeats 650000

local instance latticeAct : MulAction Z4 G4 where
  smul a x := liftZ a * x
  one_smul x := by change liftZ (1:Z4)*x = x; rw [map_one,one_mul]
  mul_smul a b x := by change liftZ (a*b)*x = liftZ a*(liftZ b*x); rw [map_mul,mul_assoc]

local instance latticeMeas : MeasurableConstSMul Z4 G4 :=
  ⟨fun a => measurable_const_mul (liftZ a)⟩

variable {μ : Measure G4} (d : Domain μ)

theorem fundamental : IsFundamentalDomain Z4 (cell d) μ := by
  refine IsFundamentalDomain.mk' d.borel.nullMeasurableSet (fun x => ?_)
  refine ⟨(d.χ x)⁻¹,?_,?_⟩
  · change d.χ (liftZ (d.χ x)⁻¹ * x) = 1
    rw [d.equiv,inv_mul_cancel]
  · intro a ha
    change d.χ (liftZ a*x) = 1 at ha
    rw [d.equiv] at ha
    exact eq_inv_of_mul_eq_one_left ha

variable [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant]

local instance latticeInvariant : SMulInvariantMeasure Z4 G4 μ :=
  ⟨fun a _ h => (measurePreserving_mul_left μ (liftZ a)).measure_preimage h.nullMeasurableSet⟩

theorem translateLaw (g : G4) :
    MeasurePreserving (translate d g) (probability d) (probability d) := by
  letI : Countable Z4 := countableLattice
  let m := measurePreserving_mul_right μ g
  let f : G4 → G4 := fun x => x*g
  have mf : Measurable f := m.measurable
  have h := fundamental d
  have k : IsFundamentalDomain Z4 (f ⁻¹' cell d) μ :=
    h.preimage_of_equiv m.quasiMeasurePreserving (Equiv.refl Z4).bijective
      (fun a x => mul_assoc (liftZ a) x g)
  refine ⟨(translate d g).measurable,?_⟩
  ext B hB
  let A := reduce d ⁻¹' B
  have ma : MeasurableSet A := (reduceMeasurable d) hB
  have e : (translate d g) ∘ reduce d = reduce d ∘ f := by
    funext x
    exact reduceMul d x g
  have inv : ∀ a : Z4, (fun x => a • x) ⁻¹' (f ⁻¹' A) = f ⁻¹' A := by
    intro a
    ext x
    change reduce d (liftZ a*x*g) ∈ B ↔ reduce d (x*g) ∈ B
    rw [mul_assoc,reduceShift]
  unfold probability
  rw [Measure.map_map (translate d g).measurable (reduceMeasurable d),e,
    Measure.map_apply ((reduceMeasurable d).comp mf) hB,
    Measure.map_apply (reduceMeasurable d) hB]
  change μ.restrict (cell d) (f ⁻¹' A) = μ.restrict (cell d) A
  rw [Measure.restrict_apply (mf ma),Measure.restrict_apply ma,h.measure_set_eq k (mf ma) inv]
  exact m.measure_preimage (ma.inter d.borel).nullMeasurableSet

def ordinary : SquareSection (probability d) where
  rep x := x.val
  borel := measurable_subtype_coe
  unique a b x y e := by
    have r := congrArg d.χ e
    have hx : d.χ x.val = 1 := x.property
    have hy : d.χ y.val = 1 := y.property
    rw [d.equiv,d.equiv,hx,hy,mul_one,mul_one] at r
    exact r
  T := translate d
  joint := (reduceMeasurable d).comp ((measurable_subtype_coe.comp measurable_snd).mul
    measurable_fst)
  back := (reduceMeasurable d).comp ((measurable_subtype_coe.comp measurable_snd).mul
    measurable_fst.inv)
  mp := translateLaw d
  β g x := d.χ (x.val*g)
  move g x := decompose d (x.val*g)
  w := d.w
  second := wordMoment d

include d

theorem fromDomain (l : Data Z4) : ¬ ExpBalls (l.l 1) := by
  letI := normalized d
  exact obstruction (ordinary d) l

theorem fromDomainSum (l : Data Z4) (a : ℝ) (ha : 0 ≤ a) :
    ¬ Summable (fun g => Real.exp (-a*l.l 1 g)) :=
  Radial.notSummable (fromDomain d l) a ha

end LEMA.LL.Suspension
