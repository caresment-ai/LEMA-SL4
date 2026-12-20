import Compatibility.RadialProfile
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Quadratic word bound from the two anchored positive forms.
The random words and changes of variables below are independent of the kernels. -/
noncomputable section
namespace LEMA.LL.Induction
open Matrix Thompson Radial MeasureTheory Finset
open scoped ComplexConjugate
set_option maxHeartbeats 4200000

theorem quadratic (d : Data Z4) (x y z : Z4) (r : ℝ) :
    2*r*(d.l x z - d.l y z) ≤ 2*r^2*d.l x y + d.l x z + d.l y z := by
  have a := d.psd x univ ![y,z] ![-(r:ℂ),1]
  have b := d.psd y univ ![x,z] ![(r:ℂ),1]
  norm_num [Fin.sum_univ_succ,Complex.mul_re,Complex.mul_im,d.diag,
    d.flip x z y,d.flip y z x,d.sym y x] at a b
  rw [← d.diff x y z]
  linarith only [a,b]

theorem letterStep (a b c n M : ℝ) (hn : 0 ≤ n) (hm : 0 ≤ M)
    (hb : b ≤ 2*M*n^2) (hc : c ≤ M)
    (hq : 2*(n+1)*(a-b) ≤ 2*(n+1)^2*c+a+b) : a ≤ 2*M*(n+1)^2 := by
  apply le_of_mul_le_mul_left _ (show 0 < 2*n+1 by positivity)
  linarith only [hq,mul_le_mul_of_nonneg_left hb (show 0 ≤ 2*n+3 by positivity),
    mul_le_mul_of_nonneg_left hc (show 0 ≤ 2*(n+1)^2 by positivity),
    mul_nonneg hn hm,mul_nonneg (sq_nonneg n) hm]

theorem wordBound (d : Data Z4) (S : Finset Z4) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ w : List Z4, (∀ a ∈ w, a ∈ S) →
      d.l 1 w.prod ≤ 2*B*(w.length:ℝ)^2 := by
  obtain ⟨b,hb⟩ := (S.finite_toSet.image (d.l 1)).bddAbove
  let B := max b 0
  have p : 0 ≤ B := le_max_right _ _
  refine ⟨B,p,?_⟩
  intro w
  induction w with
  | nil => simp [d.zero]
  | cons a w ih =>
    intro h
    have hc : d.l 1 a ≤ B := le_trans (hb ⟨a,h a (by simp),rfl⟩) (le_max_left _ _)
    have r := quadratic d 1 a (a*w.prod) ((w.length:ℝ)+1)
    have u : d.l a (a*w.prod) = d.l 1 w.prod := by simpa only [mul_one] using d.inv a 1 w.prod
    rw [u] at r
    simp only [List.prod_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
    exact letterStep _ _ _ _ _ (Nat.cast_nonneg _) p (ih fun t ht => h t (by simp [ht])) hc r

theorem kernelBound (d : Data Z4) (x y z : Z4) :
    |d.k x y z| ≤ d.l x y + d.l x z := by
  have a := d.psd x univ ![y,z] ![1,1]
  have b := d.psd x univ ![y,z] ![-1,1]
  norm_num [Fin.sum_univ_succ,Complex.mul_re,Complex.mul_im,d.diag,d.flip x z y] at a b
  exact abs_le.mpr ⟨by linarith only [a,d.nonneg x y,d.nonneg x z],
    by linarith only [b,d.nonneg x y,d.nonneg x z]⟩

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

/-- An integrable integer return cocycle with a compact symmetry parameter.
The last two fields reindex this parameter. No length appears here. -/
structure Return (μ : Measure Ω) where
  c : Ω → G4 → Z4
  one : ∀ z, c z 1 = 1
  T : G4 → Ω ≃ᵐ Ω
  mp : ∀ g, MeasurePreserving (T g) μ μ
  cocycle : ∀ z g h, c z (g*h) = c z g * c (T g z) h
  tests : ∀ (x y u : G4) (f : Z4 → Z4 → Z4 → ℝ),
    AEStronglyMeasurable (fun z => f (c z x) (c z y) (c z u)) μ
  S : Finset Z4
  word : Ω → G4 → List Z4
  letters : ∀ z g a, a ∈ word z g → a ∈ S
  prod : ∀ z g, (word z g).prod = c z g
  moment : ∀ g, Integrable (fun z => ((word z g).length:ℝ)^2) μ
  orth : ∀ (R : M), Rᵀ*R = 1 → ∃ U : Ω ≃ᵐ Ω, MeasurePreserving U μ μ ∧
    ∀ (g h : G4), h.val = R*g.val*Rᵀ → ∀ z, c z h = c (U z) g
  dual : ∃ U : Ω ≃ᵐ Ω, MeasurePreserving U μ μ ∧
    ∀ (g h : G4), h.val = g.valᵀ → ∀ z, c z h = c (U z) g⁻¹

variable (p : Return μ) (d : Data Z4)

theorem firstMoment (g : G4) : Integrable (fun z => d.l 1 (p.c z g)) μ := by
  obtain ⟨B,_,hB⟩ := wordBound d p.S
  apply ((p.moment g).const_mul (2*B)).mono' (p.tests g g g (fun x _ _ => d.l 1 x))
  refine ae_of_all μ fun z => ?_
  have h := hB (p.word z g) (p.letters z g)
  rw [p.prod] at h
  rw [Real.norm_eq_abs,abs_of_nonneg (d.nonneg _ _)]
  exact h

theorem pairMoment (g h : G4) :
    Integrable (fun z => d.l (p.c z g) (p.c z h)) μ := by
  apply (((firstMoment p d g).add (firstMoment p d h)).const_mul (3:ℝ)).mono'
    (p.tests g h h (fun x y _ => d.l x y))
  refine ae_of_all μ fun z => ?_
  have r := quadratic d (p.c z g) 1 (p.c z h) 1
  rw [d.sym _ 1] at r
  simp only [Real.norm_eq_abs,abs_of_nonneg (d.nonneg _ _),Pi.add_apply]
  linarith only [r,d.nonneg 1 (p.c z g)]

theorem tripleMoment (g h u : G4) :
    Integrable (fun z => d.k (p.c z g) (p.c z h) (p.c z u)) μ := by
  apply ((pairMoment p d g h).add (pairMoment p d g u)).mono' (p.tests g h u d.k)
  refine ae_of_all μ fun z => ?_
  rw [Real.norm_eq_abs]
  exact kernelBound _ _ _ _

end LEMA.LL.Induction
