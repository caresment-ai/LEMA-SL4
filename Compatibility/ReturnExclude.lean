import Compatibility.ReturnAverage
import Compatibility.ReturnCount

/-! The geometric inputs refer only to the lattice, never to the given
length. A single chart of positive mass suffices, even for a noncompact quotient. -/
noncomputable section
namespace LEMA.LL.Induction
open Thompson Radial MeasureTheory
set_option maxHeartbeats 3200000
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

/-- A frame, its coordinate changes and a small chart with scaled weight. -/
structure Chart (p : Return μ) where
  frame : Ω → G4
  action : Ω → G4 →* G4
  move : ∀ z g, frame z * action z g = liftZ (p.c z g) * frame (p.T g z)
  weight : Ω → ℝ
  int : Integrable weight μ
  mass : 2 ≤ ∫ z, weight z ∂μ
  N : ℝ
  nn : 0 ≤ N
  cap : ∀ z, weight z ≤ N
  small : ∀ z x y (a : Z4), 0 < weight x → 0 < weight y →
    frame x * action z (liftZ a) = frame y → a = 1

variable (p : Return μ) (r : Chart p)

theorem noCollision (z : Ω) (g h : Z4)
    (hg : 0 < r.weight (p.T (liftZ g) z)) (hh : 0 < r.weight (p.T (liftZ h) z))
    (e : p.c z (liftZ g) = p.c z (liftZ h)) : g = h := by
  apply inv_mul_eq_one.mp
  apply r.small z _ _ _ hg hh
  apply mul_left_cancel (a := liftZ (p.c z (liftZ g)))
  rw [← mul_assoc,← r.move,map_mul,map_inv,map_mul,map_inv,mul_assoc,
    ← mul_assoc (r.action z (liftZ g)),mul_inv_cancel,one_mul,r.move z (liftZ h),e]

variable [IsProbabilityMeasure μ]
include r

theorem transfer (d : Data Z4) (h : ExpBalls (d.l 1)) :
    ExpBalls (fun g => L p d 1 (liftZ g)) := by
  simp only [lengthFormula]
  apply countMean (μ := μ) (d.l 1) (d.nonneg 1) (fun z g => p.c z (liftZ g))
    (fun g z => r.weight (p.T (liftZ g) z)) r.N r.nn
    (fun g => firstMoment p d (liftZ g)) _ (fun _ _ => r.cap _)
    _ (noCollision p r) h
  · intro g
    exact (p.mp (liftZ g)).integrable_comp_of_integrable r.int
  · intro g
    rw [(p.mp (liftZ g)).integral_comp' r.weight]
    exact r.mass

/-- Only geometric data, fixed independently of d, are used for induction.
Construction of the SL₄ lattice package is given on paper, not axiomatized. -/
theorem exclude (d : Data Z4) : ¬ ExpBalls (d.l 1) := by
  intro h
  exact onReal (induced p d) (symmetric p d) (atGroup p d) (transfer p r d h)

theorem divergence (d : Data Z4) (a : ℝ) (ha : 0 ≤ a) :
    ¬ Summable (fun g => Real.exp (-a*d.l 1 g)) :=
  Radial.notSummable (exclude p r d) a ha

end LEMA.LL.Induction
