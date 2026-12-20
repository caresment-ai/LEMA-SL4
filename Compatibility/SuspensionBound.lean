import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith

/-! A finite measurable quadratic length is bounded on compact sets.
The proof uses Haar measure only on one compact neighbourhood and its translates. -/
noncomputable section
namespace LEMA.LL.Suspension
open MeasureTheory Filter Set
open scoped Classical Topology Pointwise ENNReal
set_option maxHeartbeats 550000

theorem smallTail {X : Type} [MeasurableSpace X] (μ : Measure X)
    (L : Set X) (m : MeasurableSet L) (fin : μ L ≠ ∞)
    (p : X → ℝ) (hp : Measurable p) (a : ℝ≥0∞) (ha : 0 < a) :
    ∃ n : ℕ, ∃ E : Set X, MeasurableSet E ∧ μ E + μ E < a ∧
      ∀ x ∈ L, x ∉ E → p x ≤ (n:ℝ) := by
  let B (n : ℕ) := L ∩ {x | (n:ℝ) < p x}
  have mb (n : ℕ) : MeasurableSet (B n) := m.inter (measurableSet_lt measurable_const hp)
  have ant : Antitone B := by
    intro i j h x e
    exact ⟨e.1,lt_of_le_of_lt (show (i:ℝ) ≤ (j:ℝ) from Nat.cast_le.mpr h) (show (j:ℝ) < p x from e.2)⟩
  have empty : (⋂ n, B n) = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro x h
    obtain ⟨n,hn⟩ := exists_nat_gt (p x)
    exact (not_lt_of_ge hn.le) (mem_iInter.mp h n).2
  have t := tendsto_measure_iInter_atTop (μ := μ) (s := B)
    (fun n => (mb n).nullMeasurableSet) ant
    ⟨0,ne_top_of_le_ne_top fin (measure_mono inter_subset_left)⟩
  rw [empty,measure_empty] at t
  have u := t.add t
  rw [zero_add] at u
  obtain ⟨n,hn⟩ := (u.eventually (gt_mem_nhds ha)).exists
  exact ⟨n,B n,mb n,hn,fun x hx h => le_of_not_gt fun e => h ⟨hx,e⟩⟩

theorem boundedOnCompact {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [SecondCountableTopology G] (p : G → ℝ) (hp : Measurable p)
    (law : ∀ a b, p (a*b) ≤ 2*(p a+p b)) {K : Set G} (hk : IsCompact K) :
    ∃ C : ℝ, ∀ g ∈ K, p g ≤ C := by
  let μ : Measure G := Measure.haar
  obtain ⟨W,w,hw⟩ := exists_compact_mem_nhds (1:G)
  have pos : 0 < μ W := μ.measure_pos_of_mem_nhds hw
  have l := w.union (hk.mul w)
  obtain ⟨n,E,m,low,good⟩ := smallTail μ _ l.measurableSet l.measure_lt_top.ne
    (fun x => max (p x) (p x⁻¹)) (hp.max (hp.comp measurable_inv)) _ pos
  refine ⟨4*(n:ℝ),?_⟩
  intro g hg
  have aux : ∃ y ∈ W, y ∉ E ∧ g*y ∉ E := by
    by_contra! h
    have incl : W ⊆ E ∪ ((g * ·) ⁻¹' E) := by
      intro y hy
      exact or_iff_not_imp_left.mpr (h y hy)
    have v := (measure_mono (μ := μ) incl).trans (measure_union_le _ _)
    rw [(measurePreserving_mul_left μ g).measure_preimage m.nullMeasurableSet] at v
    exact (not_lt_of_ge v) low
  obtain ⟨y,hy,a,b⟩ := aux
  have s := (max_le_iff.mp (good y (Or.inl hy) a)).2
  have r := (max_le_iff.mp (good (g*y) (Or.inr (Set.mul_mem_mul hg hy)) b)).1
  have q := law (g*y) y⁻¹
  rw [mul_inv_cancel_right] at q
  linarith only [q,s,r]

end LEMA.LL.Suspension
