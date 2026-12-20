import Compatibility.SuspensionSquare
import Compatibility.SuspensionAngles

/-! Skew product and its probability measure. The only lattice input is the
ordinary, unaveraged square-integrable section. -/
noncomputable section
namespace LEMA.LL.Suspension
open Matrix Thompson Radial Induction MeasureTheory
open scoped Classical
set_option maxHeartbeats 650000
variable {X : Type} [MeasurableSpace X] {ν : Measure X}
variable (s : SquareSection ν)

theorem recordBorel : Measurable record := by
  have v : Continuous (fun g : G4 => (g.val : Entries)) := coordinates
  have b : Continuous record := (v.comp continuous_inv).prodMk v
  exact b.measurable

def turn (g : G4) : Angles × X ≃ᵐ Angles × X where
  toFun z := (z.1,s.T (act z.1 g) z.2)
  invFun z := (z.1,(s.T (act z.1 g)).symm z.2)
  left_inv z := by simp
  right_inv z := by simp
  measurable_toFun := measurable_fst.prodMk
    (s.joint.comp (((measurableAction g).comp measurable_fst).prodMk measurable_snd))
  measurable_invFun := by
    exact measurable_fst.prodMk
      (s.back.comp (((measurableAction g).comp measurable_fst).prodMk measurable_snd))

variable [IsProbabilityMeasure ν]

theorem turnLaw (g : G4) :
    MeasurePreserving (turn s g) (angularLaw.prod ν) (angularLaw.prod ν) := by
  exact (MeasurePreserving.id angularLaw).skew_product
    (g := fun q x => s.T (act q g) x) (μc := ν) (μd := ν)
    (s.joint.comp (((measurableAction g).comp measurable_fst).prodMk measurable_snd))
    (ae_of_all _ fun q => (s.mp (act q g)).map_eq)

set_option maxHeartbeats 2100000
theorem angularMoment (g : G4) :
    Integrable (fun z : Angles × X => cost s.w (s.β (act z.1 g) z.2)) (angularLaw.prod ν) := by
  let u : Angles × X → G4 × X := fun z => (act z.1 g,z.2)
  have mu : Measurable u := ((measurableAction g).comp measurable_fst).prodMk measurable_snd
  have m : Measurable (fun z : Angles × X => cost s.w (s.β (act z.1 g) z.2)) :=
    (measurableCost s).comp mu
  apply (integrable_prod_iff m.aestronglyMeasurable).mpr
  refine ⟨ae_of_all _ (fun q => s.second (act q g)),?_⟩
  obtain ⟨K,hK,mem⟩ := compactOrbit g
  obtain ⟨C,hC⟩ := uniformMoment s hK
  have nonneg (a : Z4) : 0 ≤ cost s.w a := sq_nonneg _
  simp only [Real.norm_eq_abs,abs_of_nonneg (nonneg _)]
  change Integrable (fun q => moment s (act q g)) angularLaw
  apply (integrable_const C).mono' ((momentMeasurable s).comp
    (measurableAction g)).aestronglyMeasurable
  refine ae_of_all _ fun q => ?_
  have h : 0 ≤ moment s (act q g) := integral_nonneg fun _ => nonneg _
  rw [Real.norm_eq_abs,Function.comp_apply,abs_of_nonneg h]
  exact hC _ (mem q)

def reindex (q : Angles) (Y : Type) [MeasurableSpace Y] : Angles × Y ≃ᵐ Angles × Y :=
  (MeasurableEquiv.mulLeft q).prodCongr (MeasurableEquiv.refl Y)

theorem reindexLaw (q : Angles) :
    MeasurePreserving (reindex q X) (angularLaw.prod ν) (angularLaw.prod ν) :=
  (shiftLaw q).prod (MeasurePreserving.id ν)

def assemble : SectionData (angularLaw.prod ν) where
  frame z := s.rep z.2
  measurable := recordBorel.comp (s.borel.comp measurable_snd)
  unique a b x y := s.unique a b x.2 y.2
  A z := act z.1
  angle z := angleForm z.1
  T := turn s
  mp := turnLaw s
  fixed _ _ := rfl
  S := s.w.S
  word z g := s.w.spell (s.β (act z.1 g) z.2)
  letters z g := s.w.letters _
  moment := angularMoment s
  fiber g a := by
    simp only [s.w.prod]
    exact (basicFiber s a).preimage
      (((measurableAction g).comp (measurable_fst (β := X))).prodMk measurable_snd)
  move z g := by
    rw [s.w.prod]
    exact s.move (act z.1 g) z.2
  rotate R h := by
    let r : Rot := ⟨Rᵀ,(Matrix.mem_orthogonalGroup_iff (Fin 4) ℝ).mpr (by rw [transpose_transpose,h])⟩
    refine ⟨reindex (r,1) X,reindexLaw (r,1),fun _ => rfl,?_⟩
    intro g u e z
    have hu : u = rotor r g := by
      apply Subtype.ext
      rw [e,rotorVal]
      change _ = (Rᵀ)ᵀ*g.val*Rᵀ
      rw [transpose_transpose]
    rw [hu]
    exact (changeBasis r z.1 g).symm
  toggle := by
    refine ⟨reindex (1,switch) X,reindexLaw (1,switch),fun _ => rfl,?_⟩
    intro g u e z
    have hu : u = mirror g⁻¹ := by
      apply Subtype.ext
      rw [e,mirrorVal,inv_inv]
    rw [hu]
    exact (changeSign z.1 g⁻¹).symm

include s

theorem obstruction (d : Data Z4) : ¬ ExpBalls (d.l 1) :=
  integerOnly (assemble s) d

theorem divergence (d : Data Z4) (a : ℝ) (ha : 0 ≤ a) :
    ¬ Summable (fun g => Real.exp (-a*d.l 1 g)) :=
  noExponentialSum (assemble s) d a ha

end LEMA.LL.Suspension
