import Mathlib.MeasureTheory.Measure.Support
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! A positive-measure region from a measurable random point. -/
noncomputable section
namespace LEMA.LL.Induction
open MeasureTheory
open scoped Classical Topology
set_option maxHeartbeats 390000
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem smallRegion {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [HereditarilyLindelofSpace X]
    (f : Ω → X) (hf : Measurable f) (D : X × X → ℝ)
    (hc : Continuous D) (lt : ∀ z, D (f z,f z) < 1) :
    ∃ B : Set Ω, MeasurableSet B ∧ 0 < μ.real B ∧
      ∀ x ∈ B, ∀ y ∈ B, D (f x,f y) < 1 := by
  have ae : ∀ᵐ z ∂μ, f z ∈ (μ.map f).support :=
    ae_of_ae_map (f := f) (p := fun v => v ∈ (μ.map f).support)
      hf.aemeasurable (Measure.support_mem_ae (μ := μ.map f))
  obtain ⟨z,hz⟩ := ae.exists
  have op : IsOpen {t : X × X | D t < 1} := isOpen_lt hc continuous_const
  obtain ⟨U,V,ou,ov,hu,hv,sub⟩ := isOpen_prod_iff.mp op (f z) (f z) (lt z)
  have m : MeasurableSet (U ∩ V) := (ou.inter ov).measurableSet
  have p := (Measure.mem_support_iff_forall (μ := μ.map f) (f z)).mp hz (U ∩ V)
    ((ou.inter ov).mem_nhds ⟨hu,hv⟩)
  rw [Measure.map_apply hf m] at p
  refine ⟨f ⁻¹' (U ∩ V),hf m,ENNReal.toReal_pos p.ne' (measure_ne_top μ _),?_⟩
  intro x hx y hy
  exact sub (show (f x,f y) ∈ U ×ˢ V from ⟨hx.1,hy.2⟩)

end LEMA.LL.Induction
