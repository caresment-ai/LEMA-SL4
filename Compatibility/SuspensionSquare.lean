import Compatibility.SuspensionTopology
import Compatibility.SuspensionBound

/-! Unaveraged square integrability in the word metric. No compact bound,
angular invariance, measurability of the return map or cocycle law is assumed. -/
noncomputable section
namespace LEMA.LL.Suspension
open Matrix Thompson Radial Induction MeasureTheory
open scoped Classical
set_option maxHeartbeats 650000

structure Spelling where
  S : Finset Z4
  spell : Z4 → List Z4
  letters : ∀ a b, b ∈ spell a → b ∈ S
  prod : ∀ a, (spell a).prod = a
  minimal : ∀ (w : List Z4), (∀ b ∈ w, b ∈ S) → (spell w.prod).length ≤ w.length

def cost (w : Spelling) (a : Z4) : ℝ := ((w.spell a).length:ℝ)^2

theorem costMul (w : Spelling) (a b : Z4) : cost w (a*b) ≤ 2*(cost w a+cost w b) := by
  have t := w.minimal (w.spell a ++ w.spell b) (by
    intro x h
    rcases List.mem_append.mp h with l | r
    · exact w.letters a x l
    · exact w.letters b x r)
  rw [List.prod_append,w.prod,w.prod,List.length_append] at t
  have h : ((w.spell (a*b)).length:ℝ) ≤
      ((w.spell a).length:ℝ) + ((w.spell b).length:ℝ) := by exact_mod_cast t
  unfold cost
  have v := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) (w.spell (a*b)).length) h 2
  nlinarith only [v,sq_nonneg (((w.spell a).length:ℝ) - ((w.spell b).length:ℝ))]

variable {X : Type} [MeasurableSpace X] {ν : Measure X}

/-- Right-action form of an ordinary square-integrable lattice section. -/
structure SquareSection (ν : Measure X) where
  rep : X → G4
  borel : Measurable rep
  unique : ∀ (a b : Z4) x y, liftZ a * rep x = liftZ b * rep y → a = b
  T : G4 → X ≃ᵐ X
  joint : Measurable (fun z : G4 × X => T z.1 z.2)
  back : Measurable (fun z : G4 × X => (T z.1).symm z.2)
  mp : ∀ g, MeasurePreserving (T g) ν ν
  β : G4 → X → Z4
  move : ∀ g x, rep x * g = liftZ (β g x) * rep (T g x)
  w : Spelling
  second : ∀ g, Integrable (fun x => cost w (β g x)) ν

variable (s : SquareSection ν)

theorem basicCocycle (g h : G4) (x : X) :
    s.β (g*h) x = s.β g x * s.β h (s.T g x) := by
  apply s.unique _ _ (s.T (g*h) x) (s.T h (s.T g x))
  rw [← s.move,map_mul,← mul_assoc,s.move g x,mul_assoc,
    mul_assoc (liftZ (s.β g x)) (liftZ (s.β h (s.T g x))),← s.move h (s.T g x)]

theorem basicFiber (a : Z4) : MeasurableSet {z : G4 × X | s.β z.1 z.2 = a} := by
  have e : {z : G4 × X | s.β z.1 z.2 = a} =
      {z : G4 × X | s.rep z.2*z.1 = liftZ a*s.rep (s.T z.1 z.2)} := by
    ext z
    simp only [Set.mem_setOf_eq,s.move]
    exact ⟨fun h => by rw [h],s.unique _ _ _ _⟩
  rw [e]
  exact measurableSet_eq_fun ((s.borel.comp measurable_snd).mul measurable_fst)
    (measurable_const.mul (s.borel.comp s.joint))

theorem measurableCost : Measurable (fun z : G4 × X => cost s.w (s.β z.1 z.2)) := by
  letI : Countable (Matrix (Fin 4) (Fin 4) ℤ) :=
    inferInstanceAs (Countable (Fin 4 → Fin 4 → ℤ))
  letI : Countable Z4 := (show Function.Injective (fun g : Z4 => g.val) from
    fun _ _ e => Subtype.ext e).countable
  intro B _
  have e : (fun z : G4 × X => cost s.w (s.β z.1 z.2)) ⁻¹' B =
      ⋃ a : {t : Z4 // cost s.w t ∈ B}, {z : G4 × X | s.β z.1 z.2 = a.val} := by
    ext z
    constructor
    · intro h
      exact Set.mem_iUnion.mpr ⟨⟨s.β z.1 z.2,h⟩,rfl⟩
    · intro h
      obtain ⟨i,hi⟩ := Set.mem_iUnion.mp h
      change s.β z.1 z.2 = i.val at hi
      change cost s.w (s.β z.1 z.2) ∈ B
      rw [hi]
      exact i.property
  rw [e]
  exact MeasurableSet.iUnion fun _ => basicFiber s _

def moment (g : G4) := ∫ x, cost s.w (s.β g x) ∂ν

theorem momentLaw (g h : G4) : moment s (g*h) ≤ 2*(moment s g+moment s h) := by
  have i : Integrable (fun x => cost s.w (s.β h (s.T g x))) ν :=
    (s.mp g).integrable_comp_of_integrable (s.second h)
  have e := (s.mp g).integral_comp' (fun x => cost s.w (s.β h x))
  unfold moment
  rw [← e,← integral_add (s.second g) i,← integral_const_mul]
  apply integral_mono (s.second (g*h)) (((s.second g).add i).const_mul (2:ℝ))
  intro x
  change cost s.w (s.β (g*h) x) ≤ 2*(cost s.w (s.β g x) + cost s.w (s.β h (s.T g x)))
  rw [basicCocycle s]
  exact costMul _ _ _

theorem momentMeasurable [IsProbabilityMeasure ν] : Measurable (moment s) :=
  ((measurableCost s).stronglyMeasurable.integral_prod_right' (ν := ν)).measurable

theorem uniformMoment [IsProbabilityMeasure ν] {K : Set G4} (k : IsCompact K) :
    ∃ C : ℝ, ∀ g ∈ K, moment s g ≤ C :=
  boundedOnCompact _ (momentMeasurable s) (momentLaw s) k

end LEMA.LL.Suspension
