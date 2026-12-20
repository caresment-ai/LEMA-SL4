import Compatibility.FamilyBounds

/-! Spectral lengths. We only need invariance under orthogonal conjugation
and transpose, not a formula or any regularity of the singular profile. -/
noncomputable section
namespace LEMA.LL.Radial
open Matrix Thompson Shear Finset
open scoped ComplexConjugate
set_option maxHeartbeats 4500000
abbrev M := Matrix (Fin 4) (Fin 4) ℝ

structure Symmetry (F : M → ℝ) : Prop where
  orth : ∀ R X : M, Rᵀ*R = 1 → X.det = 1 → F (R*X*Rᵀ) = F X
  tr : ∀ X : M, X.det = 1 → F Xᵀ = F X

structure Law (F : M → ℝ) : Prop extends Symmetry F where
  nn : ∀ X, X.det = 1 → 0 ≤ F X
  cheap : ∀ A B : M, A.det = 1 → B.det = 1 → F (A*B) ≤ 3*(F A+F B)
  left : ∀ A B : M, A.det = 1 → B.det = 1 → F (A*B) ≤ 1001/1000*F B + 1002*F A
  right : ∀ A B : M, A.det = 1 → B.det = 1 → F (A*B) ≤ 1001/1000*F A + 1002*F B

variable {F : M → ℝ}

theorem quad (d : Data G4) (x y z : G4) (r : ℝ) :
    2*r*(d.l x z - d.l y z) ≤ 2*r^2*d.l x y + d.l x z + d.l y z := by
  have a := d.psd x univ ![y,z] ![-(r:ℂ),1]
  have b := d.psd y univ ![x,z] ![(r:ℂ),1]
  norm_num [Fin.sum_univ_succ,Complex.mul_re,Complex.mul_im,d.diag,
    d.flip x z y,d.flip y z x,d.sym y x] at a b
  rw [← d.diff x y z]
  linarith only [a,b]

theorem weakTriangle (d : Data G4) (x y z : G4) :
    d.l x z ≤ 1001/1000*d.l y z + 1002*d.l x y := by
  linarith only [quad d x y z 1001,d.nonneg y z,d.nonneg x y]

theorem realLaw (d : Data G4) (s : Symmetry F) (e : ∀ g : G4, F g.val = d.l 1 g) :
    Law F := by
  have aux (x y : G4) : d.l x (x*y) = d.l 1 y := by
    simpa only [mul_one] using d.inv x 1 y
  refine ⟨s,fun X h => (d.nonneg 1 ⟨X,h⟩).trans (e ⟨X,h⟩).symm.le,?_,?_,?_⟩
  · intro A B a b
    let x : G4 := ⟨A,a⟩
    let y : G4 := ⟨B,b⟩
    have q := quad d 1 x (x*y) 1
    rw [aux] at q
    change F (x*y).val ≤ 3*(F x.val + F y.val)
    rw [e,e,e]
    linarith only [q,d.nonneg 1 x]
  · intro A B a b
    let x : G4 := ⟨A,a⟩
    let y : G4 := ⟨B,b⟩
    have q := weakTriangle d 1 x (x*y)
    rw [aux] at q
    change F (x*y).val ≤ 1001/1000*F y.val + 1002*F x.val
    rw [e,e,e]
    exact q
  · intro A B a b
    let x : G4 := ⟨A,a⟩
    let y : G4 := ⟨B,b⟩
    have q := weakTriangle d (x*y) x 1
    rw [d.sym _ 1,d.sym x 1,d.sym (x*y) x,aux] at q
    change F (x*y).val ≤ 1001/1000*F x.val + 1002*F y.val
    rw [e,e,e]
    exact q

theorem ofLength (s : Symmetry F) (nn : ∀ X : M, X.det = 1 → 0 ≤ F X)
    (sub : ∀ A B : M, A.det = 1 → B.det = 1 → F (A*B) ≤ F A+F B) :
    Law F := by
  refine ⟨s,nn,?_,?_,?_⟩ <;> intro A B a b <;>
    linarith only [sub A B a b,nn A a,nn B b]

theorem sandwich (w : Law F) (A X B : M) (a : A.det = 1) (x : X.det = 1) (b : B.det = 1) :
    F (A*X*B) ≤ 101/100*F X + 2000*(F A+F B) := by
  have u := w.right (A*X) B (by rw [det_mul,a,x,mul_one]) b
  linarith only [u,w.left A X a x,w.nn A a,w.nn X x,w.nn B b]

end LEMA.LL.Radial
