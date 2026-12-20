import Compatibility.ReturnMoment

/-! Average all three entries at the same sample. In particular the
diagonal and the anchored difference survive the integration. -/
noncomputable section
namespace LEMA.LL.Induction
open Matrix Thompson Radial MeasureTheory Finset
open scoped ComplexConjugate Classical
set_option maxHeartbeats 4500000
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable (p : Return μ) (d : Data Z4)

def L (g h : G4) := ∫ z, d.l (p.c z g) (p.c z h) ∂μ
def K (g h u : G4) := ∫ z, d.k (p.c z g) (p.c z h) (p.c z u) ∂μ

theorem invariant (a g h : G4) : L p d (a*g) (a*h) = L p d g h := by
  unfold L
  simp only [p.cocycle,d.inv]
  exact (p.mp a).integral_comp' (fun z => d.l (p.c z g) (p.c z h))

theorem equivariant (a g h u : G4) : K p d (a*g) (a*h) (a*u) = K p d g h u := by
  unfold K
  simp only [p.cocycle,d.equiv]
  exact (p.mp a).integral_comp' (fun z => d.k (p.c z g) (p.c z h) (p.c z u))

theorem averagePSD (g : G4) : Positive (fun h u => (K p d g h u : ℂ)) := by
  intro I s f b
  let q (i j : I) (z : Ω) :=
    d.k (p.c z g) (p.c z (f i)) (p.c z (f j)) * (b i * conj (b j)).re
  have int (i j : I) : Integrable (q i j) μ :=
    (tripleMoment p d g (f i) (f j)).mul_const _
  have aux (i : I) : Integrable (fun z => ∑ j ∈ s, q i j z) μ :=
    integrable_finsetSum s (fun j _ => int i j)
  have nn : 0 ≤ ∫ z, ∑ i ∈ s, ∑ j ∈ s, q i j z ∂μ := by
    apply integral_nonneg
    intro z
    have r := d.psd (p.c z g) s (fun i => p.c z (f i)) b
    simp only [Complex.re_sum,Complex.re_ofReal_mul] at r
    exact r
  rw [integral_finsetSum s (fun i _ => aux i)] at nn
  have e (i : I) : (∫ z, ∑ j ∈ s, q i j z ∂μ) =
      ∑ j ∈ s, K p d g (f i) (f j) * (b i * conj (b j)).re := by
    rw [integral_finsetSum s (fun j _ => int i j)]
    simp only [q,integral_mul_const,K]
  simp only [e] at nn
  simp only [Complex.re_sum,Complex.re_ofReal_mul]
  exact nn

theorem averageDiff (g h u : G4) :
    K p d g h u - K p d h g u = L p d g u - L p d h u := by
  unfold K L
  rw [← integral_sub (tripleMoment p d g h u) (tripleMoment p d h g u),
    ← integral_sub (pairMoment p d g u) (pairMoment p d h u)]
  simp only [d.diff]

def induced : Data G4 where
  l := L p d
  k := K p d
  nonneg g h := integral_nonneg (fun _ => d.nonneg _ _)
  zero g := by simp [L,d.zero]
  sym g h := by
    unfold L
    exact integral_congr_ae (ae_of_all _ (fun z => d.sym _ _))
  inv := invariant p d
  psd := averagePSD p d
  flip g h u := by
    unfold K
    exact integral_congr_ae (ae_of_all _ (fun z => d.flip _ _ _))
  equiv := equivariant p d
  diag g h := by simp only [K,L,d.diag]
  diff := averageDiff p d

def profile (X : M) : ℝ := if h : X.det = 1 then L p d 1 ⟨X,h⟩ else 0

theorem atGroup (g : G4) : profile p d g.val = L p d 1 g := by
  unfold profile
  rw [dif_pos g.property]
  rfl

theorem lengthFormula (g : G4) : L p d 1 g = ∫ z, d.l 1 (p.c z g) ∂μ := by
  simp only [L,p.one]

theorem rotateProfile (g h : G4) (U : Ω ≃ᵐ Ω) (m : MeasurePreserving U μ μ)
    (e : ∀ z, p.c z h = p.c (U z) g) : L p d 1 h = L p d 1 g := by
  simp only [lengthFormula,e]
  exact m.integral_comp' (fun z => d.l 1 (p.c z g))

theorem symmetric : Symmetry (profile p d) := by
  constructor
  · intro R X r x
    have v := congrArg Matrix.det r
    rw [det_mul,det_transpose,det_one] at v
    have y : (R*X*Rᵀ).det = 1 := by rw [det_mul,det_mul,x,mul_one,det_transpose,v]
    obtain ⟨U,m,e⟩ := p.orth R r
    let g : G4 := ⟨X,x⟩
    let h : G4 := ⟨R*X*Rᵀ,y⟩
    change profile p d h.val = profile p d g.val
    rw [atGroup,atGroup]
    exact rotateProfile p d g h U m (e g h rfl)
  · intro X x
    obtain ⟨U,m,e⟩ := p.dual
    let g : G4 := ⟨X,x⟩
    let h : G4 := ⟨Xᵀ,by rw [det_transpose,x]⟩
    change profile p d h.val = profile p d g.val
    rw [atGroup,atGroup,rotateProfile p d g⁻¹ h U m (e g h rfl)]
    have r := invariant p d g 1 g⁻¹
    rw [mul_one,mul_inv_cancel] at r
    exact r.symm.trans ((induced p d).sym g 1)

end LEMA.LL.Induction
