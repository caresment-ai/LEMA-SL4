import Compatibility.LatticeSpectral
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
The obstruction at the tail estimate of Lai–Liu, Lemma 4.3.
The analytic identification of the Taylor coefficients in (4.3)
is external. We use only their positivity and their constant term.
-/
noncomputable section
namespace LEMA.LL.Lattice
open Thompson Radial Suspension MeasureTheory
open scoped Classical
set_option maxHeartbeats 650000

/-- The arithmetic mean of partial sums, in the normalization of (4.4). -/
def fejerMean (p : ℕ → ℝ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (n+1), (1 - (j:ℝ) / ((n:ℝ)+1)) * p j x

theorem fejerLower (p : ℕ → ℝ → ℝ) (n : ℕ) (x : ℝ)
    (hp : ∀ j, 0 ≤ p j x) :
    p 0 x ≤ fejerMean p n x := by
  let f (j : ℕ) := (1 - (j:ℝ) / ((n:ℝ)+1)) * p j x
  have hf (j : ℕ) (hj : j ∈ Finset.range (n+1)) : 0 ≤ f j := by
    have h : (j:ℝ) ≤ (n:ℝ)+1 := by
      exact_mod_cast (Finset.mem_range.mp hj).le
    exact mul_nonneg (sub_nonneg.mpr ((div_le_one (by positivity)).mpr h)) (hp j)
  have he : f 0 = p 0 x := by simp [f]
  rw [← he]
  exact Finset.single_le_sum hf (Finset.mem_range.mpr (Nat.zero_lt_succ n))

/-- Without positivity, the zeroth coefficient need not be a lower bound. -/
theorem signedExample :
    fejerMean (fun j _ => if j = 0 then 1 else -2) 1 0 = 0 := by
  norm_num [fejerMean,Finset.sum_range_succ]

variable {H : Type} [Group H]

/-- Every finite alteration fails, including deletion of any finite set.
The exponent q is real, and the conclusion includes q = 1. -/
theorem divergentTail (d : Data H)
    (diverges : ∀ t : ℝ, 0 ≤ t → ¬ Summable (fun g => Real.exp (-t*d.l 1 g)))
    (f : H → ℝ) (a : ℝ) (ha : 0 ≤ a)
    (major : ∀ g, Real.exp (-a*d.l 1 g) ≤ f g)
    (q : ℝ) (hq : 0 < q) (B : Finset H) (u : H → ℝ)
    (same : ∀ g ∉ B, u g = f g) :
    ¬ Summable (fun g => |u g| ^ q) := by
  intro h
  have h' : Summable (fun g => |f g| ^ q) := by
    apply h.congr_cofinite
    apply Filter.eventually_cofinite.mpr
    apply B.finite_toSet.subset
    intro g hg
    change ¬ (|u g| ^ q = |f g| ^ q) at hg
    by_contra hb
    exact hg (by rw [same g hb])
  apply diverges (a*q) (mul_nonneg ha hq.le)
  refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) ?_ h'
  intro g
  rw [show -(a*q)*d.l 1 g = (-a*d.l 1 g)*q by ring,Real.exp_mul]
  exact Real.rpow_le_rpow (Real.exp_pos _).le ((major g).trans (le_abs_self _)) hq.le

variable {μ : Measure G4} [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant]

theorem fejerSubgroup (D : Domain μ) (i : Z4 →* H) (hi : Function.Injective i)
    (d : Data H) (a : ℝ) (ha : 0 ≤ a) (p : ℕ → ℝ → ℝ)
    (constant : ∀ x : ℝ, 0 ≤ x → p 0 x = Real.exp (-a*x))
    (positive : ∀ x : ℝ, 0 ≤ x → ∀ j, 0 ≤ p j x)
    (n : ℕ) (q : ℝ) (hq : 0 < q) (B : Finset H) (u : H → ℝ)
    (same : ∀ g ∉ B, u g = fejerMean p n (d.l 1 g)) :
    ¬ Summable (fun g => |u g| ^ q) := by
  refine divergentTail d (subgroupSum D i hi d)
    (fun g => fejerMean p n (d.l 1 g)) a ha ?_ q hq B u same
  intro g
  rw [← constant _ (d.nonneg 1 g)]
  exact fejerLower p n _ (positive _ (d.nonneg 1 g))

/-- Even the tail hypothesis alone in Lemma 4.3 is impossible for these means. -/
theorem fejerNoTruncation (D : Domain μ) {r : ℕ} (hr : 4 ≤ r)
    (d : Data (SLZ r)) (a : ℝ) (ha : 0 ≤ a) (p : ℕ → ℝ → ℝ)
    (constant : ∀ x : ℝ, 0 ≤ x → p 0 x = Real.exp (-a*x))
    (positive : ∀ x : ℝ, 0 ≤ x → ∀ j, 0 ≤ p j x)
    (n : ℕ) (B : Finset (SLZ r)) :
    ¬ Summable (fun g => if g ∈ B then (0 : ℝ) else fejerMean p n (d.l 1 g)) := by
  intro h
  let u := fun g => if g ∈ B then (0 : ℝ) else fejerMean p n (d.l 1 g)
  have hu : Summable u := h
  apply fejerSubgroup D (embed hr) (embedInj hr) d a ha p constant positive n 1
    zero_lt_one B u (fun _ hg => if_neg hg)
  simpa only [Real.rpow_one,Real.norm_eq_abs] using hu.norm

end LEMA.LL.Lattice
