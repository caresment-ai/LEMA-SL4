import Compatibility.ReturnGap
import Compatibility.ReturnRegion
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Instances.Matrix

/-! A measurable frame supplies a small chart with positive probability. -/
noncomputable section
namespace LEMA.LL.Induction
open Matrix Thompson Radial MeasureTheory Finset
open scoped Classical Topology
set_option maxHeartbeats 420000

abbrev Entries := Fin 4 → Fin 4 → ℝ
abbrev Pair := Entries × Entries
def record (x : G4) : Pair := ((x⁻¹).val,x.val)
def close (t : Pair × Pair) := gap (Matrix.of t.1.1 * Matrix.of t.2.2)

theorem continuousClose : Continuous close := by
  have a : Continuous (fun t : Pair × Pair => t.1.1) := continuous_fst.fst
  have b : Continuous (fun t : Pair × Pair => t.2.2) := continuous_snd.snd
  have u : Continuous (fun t : Pair × Pair => Matrix.of t.1.1 * Matrix.of t.2.2) :=
    a.matrixOf.mul b.matrixOf
  have v := u.sub (continuous_const (y := (1:M)))
  unfold close gap
  exact (v.matrix_transpose.mul v).matrix_trace

theorem pairGap (x y : G4) : close (record x,record y) = gap (x⁻¹ * y).val := rfl

theorem nearSelf (x : G4) : close (record x,record x) < 1 := by
  rw [pairGap,inv_mul_cancel]
  change gap 1 < 1
  simp [gap]

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem smallSet (frame : Ω → G4) (hf : Measurable (fun z => record (frame z))) :
    ∃ B : Set Ω, MeasurableSet B ∧ 0 < μ.real B ∧
      ∀ x ∈ B, ∀ y ∈ B, gap ((frame x)⁻¹ * frame y).val < 1 := by
  obtain ⟨B,hB,pos,h⟩ := smallRegion (μ := μ) (fun z => record (frame z))
    hf close continuousClose (fun z => nearSelf (frame z))
  refine ⟨B,hB,pos,?_⟩
  intro x hx y hy
  rw [← pairGap]
  exact h x hx y hy

theorem makeChart (p : Return μ) (frame : Ω → G4)
    (hf : Measurable (fun z => record (frame z))) (action : Ω → G4 →* G4)
    (ha : ∀ z, angular (action z))
    (move : ∀ z g, frame z * action z g = liftZ (p.c z g) * frame (p.T g z)) :
    Nonempty (Chart p) := by
  obtain ⟨B,hB,pos,small⟩ := smallSet (μ := μ) frame hf
  let N := 2 / μ.real B
  have n : 0 ≤ N := by unfold N; positivity
  refine ⟨⟨frame,action,move,B.indicator (fun _ => N),
    (integrable_const _).indicator hB,?_,N,n,?_,?_⟩⟩
  · rw [integral_indicator_const N hB,smul_eq_mul]
    exact (mul_div_cancel₀ (2:ℝ) pos.ne').symm.le
  · intro z
    by_cases h : z ∈ B <;> simp [h,n]
  · intro z x y a hx hy eq
    have ux : x ∈ B := by by_contra e; simp [e] at hx
    have uy : y ∈ B := by by_contra e; simp [e] at hy
    have t := small x ux y uy
    rw [← eq,inv_mul_cancel_left] at t
    exact separated (ha z) a t

theorem lattice (p : Return μ) (frame : Ω → G4)
    (hf : Measurable (fun z => record (frame z))) (action : Ω → G4 →* G4)
    (ha : ∀ z, angular (action z))
    (move : ∀ z g, frame z * action z g = liftZ (p.c z g) * frame (p.T g z))
    (d : Data Z4) : ¬ ExpBalls (d.l 1) := by
  obtain ⟨r⟩ := makeChart p frame hf action ha move
  exact exclude p r d

end LEMA.LL.Induction
