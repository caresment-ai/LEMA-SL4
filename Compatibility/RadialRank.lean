import Compatibility.RadialShear
import Compatibility.RadialConjugation

/-! Fixed intertwiners for each of the two rank patterns. -/
noncomputable section
namespace LEMA.LL.Radial
open Matrix Thompson Shear Families
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192
attribute [local simp] Shear.indexTwo Shear.indexThree Shear.indexTail
variable {F : M → ℝ}

theorem full (w : Law F) (a b c d : ℝ) (nz : a*d-b*c ≠ 0) :
    ∃ C : ℝ, ∀ t : ℝ, F (H t t) ≤ 101/100*F (U (t*a) (t*b) (t*c) (t*d)) + C := by
  let r := a*d-b*c
  let P : M := !![1,0,0,0;0,1,0,0;0,0,a,b;0,0,c,d]
  let Q : M := !![r,0,0,0;0,r,0,0;0,0,d,-b;0,0,-c,a]
  have e : P*Q = r • (1 : M) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [P,Q,r,Matrix.mul_apply,Fin.sum_univ_four,Matrix.one_apply] <;> ring
  obtain ⟨C,h⟩ := factor w P Q r nz e
  refine ⟨C,?_⟩
  intro t
  apply h _ _ (detH _ _) (detU _ _ _ _)
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [P,H,U,Matrix.mul_apply,Fin.sum_univ_four]

theorem single (w : Law F) (a b c d : ℝ) (nz : a ≠ 0) (z : a*d-b*c = 0) :
    ∃ C : ℝ, ∀ t : ℝ, F (U (t*a) (t*b) (t*c) (t*d)) ≤ 101/100*F (H t 0) + C := by
  let P : M := !![a,0,0,0;c,1,0,0;0,0,1,-b;0,0,0,a]
  let Q : M := !![1,0,0,0;-c,a,0,0;0,0,a,b;0,0,0,1]
  have e : P*Q = a • (1:M) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [P,Q,Matrix.mul_apply,Fin.sum_univ_four,Matrix.one_apply]
  obtain ⟨C,h⟩ := factor w _ _ a nz e
  refine ⟨C,?_⟩
  intro t
  apply h _ _ (detU _ _ _ _) (detH _ _)
  have f : t*(a*d-b*c) = t*0 := congrArg (fun x : ℝ => t*x) z
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [P,H,U,Matrix.mul_apply,Fin.sum_univ_four] <;> linarith only [f]

theorem rankIn (w : Law F) (u v : Block) (h : minor (gap u v) ≠ 0) :
    ∃ C : ℝ, ∀ t : ℕ, B F t ≤ 101/100*dist F (shear t u) (shear t v) + C := by
  let z := gap u v
  have nz : (z.a:ℝ)*z.d - (z.b:ℝ)*z.c ≠ 0 := by
    change z.a*z.d-z.b*z.c ≠ 0 at h
    exact_mod_cast h
  obtain ⟨C,hC⟩ := full w _ _ _ _ nz
  refine ⟨C,fun t => ?_⟩
  rw [dist,quotientShear]
  exact hC t

theorem rankOut (w : Law F) {n : ℕ} (i j : Fin n) :
    ∃ C : ℝ, ∀ t : ℕ, dist F (shear t (D i)) (shear t (E j)) ≤ 101/100*A F t + C := by
  let z := gap (D i) (E j)
  have e : z.a ≠ 0 := by
    change 0 - ((i.val:ℤ)+1) ≠ 0
    omega
  have k : z.a*z.d-z.b*z.c = 0 := transverse i j
  obtain ⟨C,hC⟩ := single w z.a z.b z.c z.d (by exact_mod_cast e) (by exact_mod_cast k)
  refine ⟨C,fun t => ?_⟩
  rw [dist,quotientShear]
  exact hC t

theorem scaled (w : Law F) (d : ℝ) (nz : d ≠ 0) :
    ∃ C : ℝ, ∀ t : ℝ, F (H t 0) ≤ 101/100*F (H (t*d) 0) + C := by
  let P : M := !![1,0,0,0;0,1,0,0;0,0,d,0;0,0,0,1]
  let Q : M := !![d,0,0,0;0,d,0,0;0,0,1,0;0,0,0,d]
  have e : P*Q = d • (1:M) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [P,Q,Matrix.mul_apply,Fin.sum_univ_four,Matrix.one_apply]
  obtain ⟨C,h⟩ := factor w _ _ _ nz e
  refine ⟨C,fun t => ?_⟩
  apply h _ _ (detH _ _) (detH _ _)
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [P,H,U,Matrix.mul_apply,Fin.sum_univ_four]

end LEMA.LL.Radial
