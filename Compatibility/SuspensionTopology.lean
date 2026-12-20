import Compatibility.ReturnSection
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Topology.Algebra.Star.Unitary
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Group.MeasurableEquiv

/-! Concrete topologies, compact orthogonal parameters and normalized Haar.
Instances are scoped to this namespace. -/
noncomputable section
namespace LEMA.LL.Suspension
open Matrix Thompson Radial Induction MeasureTheory TopologicalSpace Finset
open scoped Classical Topology
set_option maxHeartbeats 550000

abbrev Rot := Matrix.orthogonalGroup (Fin 4) ℝ
abbrev Angles := Rot × Rot
abbrev SLSet := {X : M // X.det = 1}

scoped instance matSecond : SecondCountableTopology M :=
  inferInstanceAs (SecondCountableTopology Entries)
scoped instance matLocal : LocallyCompactSpace M := inferInstanceAs (LocallyCompactSpace Entries)
scoped instance groupTopology : TopologicalSpace G4 := inferInstanceAs (TopologicalSpace SLSet)
scoped instance groupSecond : SecondCountableTopology G4 :=
  secondCountableTopology_induced G4 M (fun g => g.val)
scoped instance groupSeparated : T2Space G4 := inferInstanceAs (T2Space SLSet)
scoped instance groupLocal : LocallyCompactSpace G4 :=
  (isClosed_eq (continuous_id.matrix_det : Continuous (fun X : M => X.det))
    (continuous_const (y := (1:ℝ)))).locallyCompactSpace

theorem coordinates : Continuous (fun g : G4 => g.val) :=
  (continuous_subtype_val : Continuous (fun g : SLSet => g.val))

theorem liftContinuous {X : Type} [TopologicalSpace X] {f : X → G4}
    (h : Continuous (fun x => (f x).val)) : Continuous f :=
  (continuous_induced_rng.mpr h : Continuous (fun x => (f x : SLSet)))

scoped instance groupTopological : IsTopologicalGroup G4 where
  continuous_mul := liftContinuous
    ((coordinates.comp continuous_fst).mul (coordinates.comp continuous_snd))
  continuous_inv := liftContinuous coordinates.matrix_adjugate

scoped instance groupMeasurable : MeasurableSpace G4 := borel G4
scoped instance groupBorel : BorelSpace G4 := ⟨rfl⟩

theorem orthL (q : Rot) : q.valᵀ*q.val = 1 :=
  (Matrix.mem_orthogonalGroup_iff' (Fin 4) ℝ).mp q.property
theorem orthR (q : Rot) : q.val*q.valᵀ = 1 :=
  (Matrix.mem_orthogonalGroup_iff (Fin 4) ℝ).mp q.property

theorem entryBound (q : Rot) (i j : Fin 4) : q.val i j ∈ Set.Icc (-1:ℝ) 1 := by
  have e := congrArg (fun X : M => X j j) (orthL q)
  simp only [Matrix.mul_apply,transpose_apply,one_apply_eq] at e
  have h := single_le_sum (f := fun u => q.val u j * q.val u j)
    (fun u _ => mul_self_nonneg _) (mem_univ i)
  rw [e] at h
  exact ⟨by nlinarith,by nlinarith⟩

theorem compactRot : IsCompact (unitary M : Set M) := by
  have k : IsCompact ((Set.Icc (-1:ℝ) 1).matrix : Set M) := isCompact_Icc.matrix
  apply k.of_isClosed_subset isClosed_unitary
  intro X hx i j
  exact entryBound ⟨X,hx⟩ i j

scoped instance rotSpace : CompactSpace Rot := isCompact_iff_compactSpace.mp compactRot
scoped instance angleMeasurable : MeasurableSpace Angles := borel Angles
scoped instance angleBorel : BorelSpace Angles := ⟨rfl⟩

abbrev angularLaw : Measure Angles := Measure.haarMeasure (⊤ : PositiveCompacts Angles)
scoped instance lawProbability : IsProbabilityMeasure angularLaw where
  measure_univ := by
    simpa only [PositiveCompacts.coe_top] using
      (Measure.haarMeasure_self (K₀ := (⊤ : PositiveCompacts Angles)))

theorem shiftLaw (q : Angles) : MeasurePreserving (MeasurableEquiv.mulLeft q)
    angularLaw angularLaw := measurePreserving_mul_left angularLaw q

end LEMA.LL.Suspension
