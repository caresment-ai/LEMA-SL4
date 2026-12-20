import Compatibility.SuspensionSquare
import Mathlib.MeasureTheory.Group.FundamentalDomain

/-! A Borel selector in the convention of a left lattice quotient.
The integrability hypothesis is pointwise in the ambient variable. -/
noncomputable section
namespace LEMA.LL.Suspension
open Matrix Thompson Radial Induction MeasureTheory Set
open scoped Classical
set_option maxHeartbeats 650000

structure Domain (μ : Measure G4) where
  χ : G4 → Z4
  equiv : ∀ a g, χ (liftZ a * g) = a * χ g
  borel : MeasurableSet {g | χ g = 1}
  volume : μ {g | χ g = 1} = 1
  w : Spelling
  finite : ∀ g, IntegrableOn (fun x => cost w (χ (x*g))) {x | χ x = 1} μ

variable {μ : Measure G4} (d : Domain μ)

def cell : Set G4 := {x | d.χ x = 1}

theorem countableLattice : Countable Z4 := by
  letI : Countable (Matrix (Fin 4) (Fin 4) ℤ) :=
    inferInstanceAs (Countable (Fin 4 → Fin 4 → ℤ))
  exact (show Function.Injective (fun g : Z4 => g.val) from fun _ _ e => Subtype.ext e).countable

theorem fiber (a : Z4) : MeasurableSet {x | d.χ x = a} := by
  have e : {x | d.χ x = a} = (fun x => liftZ a⁻¹ * x) ⁻¹' cell d := by
    ext x
    change d.χ x = a ↔ d.χ (liftZ a⁻¹ * x) = 1
    rw [d.equiv,inv_mul_eq_one,eq_comm]
  rw [e]
  exact (measurable_const_mul (liftZ a⁻¹)) d.borel

theorem selectorMeasurable {Y : Type} [MeasurableSpace Y] (f : Z4 → Y) :
    Measurable (fun x => f (d.χ x)) := by
  letI : Countable Z4 := countableLattice
  intro B _
  have e : (fun x => f (d.χ x)) ⁻¹' B =
      ⋃ a : {t : Z4 // f t ∈ B}, {x | d.χ x = a.val} := by
    ext x
    constructor
    · intro h
      exact mem_iUnion.mpr ⟨⟨d.χ x,h⟩,rfl⟩
    · intro h
      obtain ⟨i,hi⟩ := mem_iUnion.mp h
      change d.χ x = i.val at hi
      change f (d.χ x) ∈ B
      rw [hi]
      exact i.property
  rw [e]
  exact MeasurableSet.iUnion fun _ => fiber d _

def reduce (x : G4) : cell d :=
  ⟨liftZ (d.χ x)⁻¹ * x,show d.χ (liftZ (d.χ x)⁻¹ * x) = 1 by rw [d.equiv,inv_mul_cancel]⟩

theorem decompose (x : G4) : x = liftZ (d.χ x) * (reduce d x).val := by
  change x = liftZ (d.χ x) * (liftZ (d.χ x)⁻¹ * x)
  rw [map_inv,mul_inv_cancel_left]

theorem reduceMeasurable : Measurable (reduce d) :=
  ((selectorMeasurable d (fun a => liftZ a⁻¹)).mul measurable_id).subtype_mk

theorem reduceShift (a : Z4) (x : G4) : reduce d (liftZ a*x) = reduce d x := by
  apply Subtype.ext
  change liftZ (d.χ (liftZ a*x))⁻¹ * (liftZ a*x) = liftZ (d.χ x)⁻¹ * x
  rw [d.equiv,_root_.mul_inv_rev,map_mul,map_inv liftZ a, mul_assoc,inv_mul_cancel_left]

theorem reduceId (x : cell d) : reduce d x.val = x := by
  apply Subtype.ext
  have h : d.χ x.val = 1 := x.property
  change liftZ (d.χ x.val)⁻¹ * x.val = x.val
  rw [h,inv_one,map_one,one_mul]

theorem reduceMul (x g : G4) : reduce d ((reduce d x).val*g) = reduce d (x*g) := by
  change reduce d (liftZ (d.χ x)⁻¹ * x * g) = _
  rw [mul_assoc,reduceShift]

def translate (g : G4) : cell d ≃ᵐ cell d where
  toFun x := reduce d (x.val*g)
  invFun x := reduce d (x.val*g⁻¹)
  left_inv x := by
    change reduce d ((reduce d (x.val*g)).val*g⁻¹) = x
    rw [reduceMul,mul_inv_cancel_right,reduceId]
  right_inv x := by
    change reduce d ((reduce d (x.val*g⁻¹)).val*g) = x
    rw [reduceMul,inv_mul_cancel_right,reduceId]
  measurable_toFun := (reduceMeasurable d).comp (measurable_subtype_coe.mul measurable_const)
  measurable_invFun := (reduceMeasurable d).comp (measurable_subtype_coe.mul measurable_const)

def probability : Measure (cell d) := (μ.restrict (cell d)).map (reduce d)

theorem normalized : IsProbabilityMeasure (probability d) := by
  constructor
  unfold probability
  rw [Measure.map_apply (reduceMeasurable d) MeasurableSet.univ,preimage_univ,
    Measure.restrict_apply MeasurableSet.univ,univ_inter]
  exact d.volume

theorem wordMoment (g : G4) :
    Integrable (fun x : cell d => cost d.w (d.χ (x.val*g))) (probability d) := by
  let f : cell d → ℝ := fun x => cost d.w (d.χ (x.val*g))
  have m : Measurable f :=
    (selectorMeasurable d (cost d.w)).comp (measurable_subtype_coe.mul measurable_const)
  have mp : MeasurePreserving (reduce d) (μ.restrict (cell d)) (probability d) :=
    ⟨reduceMeasurable d,rfl⟩
  apply (mp.integrable_comp m.aestronglyMeasurable).mp
  have h : Integrable (fun x => cost d.w (d.χ (x*g))) (μ.restrict (cell d)) := d.finite g
  apply h.congr
  filter_upwards [ae_restrict_mem (μ := μ) d.borel] with x hx
  have u := reduceId d ⟨x,hx⟩
  have v : (reduce d x).val = x := congrArg Subtype.val u
  change cost d.w (d.χ (x*g)) = cost d.w (d.χ ((reduce d x).val*g))
  rw [v]

end LEMA.LL.Suspension
