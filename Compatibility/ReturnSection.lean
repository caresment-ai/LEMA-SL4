import Compatibility.ReturnChart

/-! The geometric input in coordinates. Only a measurable, square-integrable
choice of representatives, with its changes of variables, is needed.
All fields are independent of the length and of the anchored kernels. -/
noncomputable section
namespace LEMA.LL.Induction
open Matrix Thompson Radial MeasureTheory
open scoped Classical
set_option maxHeartbeats 600000
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

structure SectionData (μ : Measure Ω) where
  frame : Ω → G4
  measurable : Measurable (fun z => record (frame z))
  unique : ∀ (a b : Z4) x y, liftZ a * frame x = liftZ b * frame y → a = b
  A : Ω → G4 →* G4
  angle : ∀ z, angular (A z)
  T : G4 → Ω ≃ᵐ Ω
  mp : ∀ g, MeasurePreserving (T g) μ μ
  fixed : ∀ z g, A (T g z) = A z
  S : Finset Z4
  word : Ω → G4 → List Z4
  letters : ∀ z g a, a ∈ word z g → a ∈ S
  moment : ∀ g, Integrable (fun z => ((word z g).length:ℝ)^2) μ
  fiber : ∀ g a, MeasurableSet {z | (word z g).prod = a}
  move : ∀ z g, frame z * A z g = liftZ (word z g).prod * frame (T g z)
  rotate : ∀ (R : M), Rᵀ*R = 1 → ∃ U : Ω ≃ᵐ Ω, MeasurePreserving U μ μ ∧
    (∀ z, frame (U z) = frame z) ∧
    ∀ (g h : G4), h.val = R*g.val*Rᵀ → ∀ z, A z h = A (U z) g
  toggle : ∃ U : Ω ≃ᵐ Ω, MeasurePreserving U μ μ ∧
    (∀ z, frame (U z) = frame z) ∧
    ∀ (g h : G4), h.val = g.valᵀ → ∀ z, A z h = A (U z) g⁻¹

variable (s : SectionData μ)

theorem productOne (z : Ω) : (s.word z 1).prod = 1 := by
  apply s.unique _ _ (s.T 1 z) z
  rw [← s.move,map_one,map_one,mul_one,one_mul]

theorem productCocycle (z : Ω) (g h : G4) :
    (s.word z (g*h)).prod = (s.word z g).prod * (s.word (s.T g z) h).prod := by
  apply s.unique _ _ (s.T (g*h) z) (s.T h (s.T g z))
  rw [← s.move,map_mul,map_mul,← mul_assoc,s.move z g,mul_assoc]
  rw [mul_assoc (liftZ (s.word z g).prod) (liftZ (s.word (s.T g z) h).prod),
    ← s.move (s.T g z) h,s.fixed]

theorem changeAngle {z w : Ω} {g h : G4} (eq : s.frame w = s.frame z)
    (e : s.A z h = s.A w g) : (s.word z h).prod = (s.word w g).prod := by
  apply s.unique _ _ (s.T h z) (s.T g w)
  rw [← s.move,← s.move,eq,e]

theorem discreteTest (x y u : G4) (f : Z4 → Z4 → Z4 → ℝ) :
    AEStronglyMeasurable
      (fun z => f (s.word z x).prod (s.word z y).prod (s.word z u).prod) μ := by
  letI : Countable (Matrix (Fin 4) (Fin 4) ℤ) :=
    inferInstanceAs (Countable (Fin 4 → Fin 4 → ℤ))
  letI : Countable Z4 := (show Function.Injective (fun g : Z4 => g.val) from
    fun _ _ e => Subtype.ext e).countable
  apply Measurable.aestronglyMeasurable
  intro B _
  let I := {t : Z4 × Z4 × Z4 // f t.1 t.2.1 t.2.2 ∈ B}
  have eq : (fun z => f (s.word z x).prod (s.word z y).prod (s.word z u).prod) ⁻¹' B =
      ⋃ i : I, ({z | (s.word z x).prod = i.val.1} ∩
        {z | (s.word z y).prod = i.val.2.1} ∩ {z | (s.word z u).prod = i.val.2.2}) := by
    ext z
    constructor
    · intro h
      exact Set.mem_iUnion.mpr ⟨⟨((s.word z x).prod,(s.word z y).prod,(s.word z u).prod),h⟩,
        ⟨rfl,rfl⟩,rfl⟩
    · intro h
      obtain ⟨i,⟨hx,hy⟩,hu⟩ := Set.mem_iUnion.mp h
      simp only [Set.mem_setOf_eq] at hx hy hu
      simp only [Set.mem_preimage,hx,hy,hu]
      exact i.property
  rw [eq]
  exact MeasurableSet.iUnion fun i => ((s.fiber x _).inter (s.fiber y _)).inter (s.fiber u _)

def returns : Return μ where
  c z g := (s.word z g).prod
  one := productOne s
  T := s.T
  mp := s.mp
  cocycle := productCocycle s
  tests := discreteTest s
  S := s.S
  word := s.word
  letters := s.letters
  prod _ _ := rfl
  moment := s.moment
  orth R h := by
    obtain ⟨U,m,e,v⟩ := s.rotate R h
    exact ⟨U,m,fun g t a z => changeAngle s (e z) (v g t a z)⟩
  dual := by
    obtain ⟨U,m,e,v⟩ := s.toggle
    exact ⟨U,m,fun g t a z => changeAngle s (e z) (v g t a z)⟩

variable [IsProbabilityMeasure μ]
include s

theorem integerOnly (d : Data Z4) : ¬ ExpBalls (d.l 1) :=
  lattice (returns s) s.frame s.measurable s.A s.angle s.move d

theorem noExponentialSum (d : Data Z4) (a : ℝ) (ha : 0 ≤ a) :
    ¬ Summable (fun g => Real.exp (-a*d.l 1 g)) :=
  Radial.notSummable (integerOnly s d) a ha

end LEMA.LL.Induction
