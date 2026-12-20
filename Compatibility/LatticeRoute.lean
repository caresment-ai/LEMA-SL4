import Compatibility.LatticeRestriction
import Compatibility.LatticeGap
import Compatibility.LatticeMoment

/-! No word-moment assumption in this route. The gap lives on the
original quotient and is only tested on bounded functions. -/
noncomputable section
namespace LEMA.LL.Lattice
open Thompson Radial Suspension MeasureTheory Set
open scoped Classical
set_option maxHeartbeats 650000

local instance cellAct : MulAction Z4 G4 where
  smul a x := liftZ a * x
  one_smul x := by change liftZ (1:Z4)*x = x; rw [map_one,one_mul]
  mul_smul a b x := by change liftZ (a*b)*x = liftZ a*(liftZ b*x); rw [map_mul,mul_assoc]

local instance cellMeas : MeasurableConstSMul Z4 G4 :=
  ⟨fun a => measurable_const_mul (liftZ a)⟩

variable {μ : Measure G4} (d : ChoiceOfCell)

theorem isCell : IsFundamentalDomain Z4 (region d) μ := by
  refine IsFundamentalDomain.mk' d.borel.nullMeasurableSet (fun x => ?_)
  refine ⟨(d.χ x)⁻¹,?_,?_⟩
  · change d.χ (liftZ (d.χ x)⁻¹ * x) = 1
    rw [d.equiv,inv_mul_cancel]
  · intro a ha
    change d.χ (liftZ a*x) = 1 at ha
    rw [d.equiv] at ha
    exact eq_inv_of_mul_eq_one_left ha

variable [μ.IsMulLeftInvariant]

local instance cellInvariant : SMulInvariantMeasure Z4 G4 μ :=
  ⟨fun a _ h => (measurePreserving_mul_left μ (liftZ a)).measure_preimage h.nullMeasurableSet⟩

variable (p : Gauge)

theorem improveCell (vol : μ (region d) = 1)
    (hi : IntegrableOn (fun x => height p x ^ 2) (region d) μ) (cmp : comparison p) :
    Nonempty (Domain μ) := by
  letI : Countable Z4 := countableLattice
  obtain ⟨u,hu⟩ := nearCell p d
  have a := isCell (μ := μ) d
  have b := isCell (μ := μ) u
  have vu : μ (region u) = 1 := (b.measure_eq a).trans vol
  refine domainOfHeight p u vu hu ?_ cmp
  have inv : ∀ (g : Z4) (x : G4), height p (g • x) ^ 2 = height p x ^ 2 := by
    intro g x
    change height p (liftZ g*x) ^ 2 = height p x ^ 2
    rw [heightShift]
  exact (a.integrableOn_iff b (f := fun x => height p x ^ 2) inv).mp hi

theorem squareIntegrableLattice (vol : μ (region d) = 1)
    (hg : gap p (μ.restrict (region d))) (cmp : comparison p) :
    Nonempty (Domain μ) := by
  letI : IsProbabilityMeasure (μ.restrict (region d)) :=
    ⟨by rw [Measure.restrict_apply MeasurableSet.univ,univ_inter,vol]⟩
  exact improveCell d p vol (heightSquare p hg) cmp

variable [μ.IsMulRightInvariant]

theorem byGap {H : Type} [Group H] (vol : μ (region d) = 1)
    (hg : gap p (μ.restrict (region d))) (cmp : comparison p)
    (i : Z4 →* H) (hi : Function.Injective i) (l : Data H) :
    (¬ control (l.l 1)) ∧ ∀ a : ℝ, 0 ≤ a →
      ¬ Summable (fun g => Real.exp (-a*l.l 1 g)) := by
  obtain ⟨D⟩ := squareIntegrableLattice d p vol hg cmp
  exact ⟨subgroup D i hi l,subgroupSum D i hi l⟩

theorem allOrders {n : ℕ} (hn : 4 ≤ n) (vol : μ (region d) = 1)
    (hg : gap p (μ.restrict (region d))) (cmp : comparison p) (l : Data (SLZ n)) :
    (¬ control (l.l 1)) ∧ ∀ a : ℝ, 0 ≤ a →
      ¬ Summable (fun g => Real.exp (-a*l.l 1 g)) :=
  byGap d p vol hg cmp (embed hn) (embedInj hn) l

end LEMA.LL.Lattice
