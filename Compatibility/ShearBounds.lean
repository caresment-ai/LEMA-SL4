import Compatibility.Thompson
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! A rank-one versus rank-two configuration inside the integral upper unipotent group.
No diagonalization or appeal to a numerical singular value is used. -/
noncomputable section
namespace LEMA.LL.Shear
open Matrix Finset WithLp Thompson
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

structure Block where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ

def minor (u : Block) := u.a*u.d-u.b*u.c
def gap (x y : Block) : Block := ⟨y.a-x.a,y.b-x.b,y.c-x.c,y.d-x.d⟩

def raw (t : ℕ) (u : Block) : Matrix (Fin 4) (Fin 4) ℤ :=
  !![1,0,t*u.a,t*u.b;0,1,t*u.c,t*u.d;0,0,1,0;0,0,0,1]

theorem determinant (t : ℕ) (u : Block) : (raw t u).det = 1 := by
  have h : (raw t u).BlockTriangular id := by
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [raw,Fin.lt_def]
  rw [Matrix.det_of_upperTriangular (M := raw t u) h]
  have e : ∀ i, raw t u i i = 1 := by
    intro i
    fin_cases i <;> norm_num [raw]
  simp [e]

def shear (t : ℕ) (u : Block) : Z4 := ⟨raw t u,determinant t u⟩
def realShear (t : ℕ) (u : Block) := liftZ (shear t u)

-- Numerical indices for the four-term sum.
theorem indexTwo {α : Type} (x : α) (v : Fin 3 → α) :
    vecCons x v (2 : Fin 4) = v (Fin.succ 0) := rfl
theorem indexThree {α : Type} (x : α) (v : Fin 3 → α) :
    vecCons x v (3 : Fin 4) = v (Fin.succ (Fin.succ 0)) := rfl

theorem indexTail {α : Type} (x : α) (v : Fin 2 → α) :
    vecCons x v (2 : Fin 3) = v (Fin.succ 0) := rfl

attribute [local simp] indexTwo indexThree indexTail

theorem quotient (t : ℕ) (x y : Block) :
    (shear t x)⁻¹ * shear t y = shear t (gap x y) := by
  apply inv_mul_eq_iff_eq_mul.mpr
  apply Subtype.ext
  change raw t y = raw t x * raw t (gap x y)
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply,Fin.sum_univ_four,raw,gap] <;> ring

theorem quotientReal (t : ℕ) (x y : Block) :
    (realShear t x)⁻¹ * realShear t y = realShear t (gap x y) := by
  unfold realShear
  rw [← map_inv,← map_mul,quotient]

theorem entries (t : ℕ) (u : Block) :
    (realShear t u).val = !![1,0,(t:ℝ)*u.a,(t:ℝ)*u.b;0,1,(t:ℝ)*u.c,(t:ℝ)*u.d;0,0,1,0;0,0,0,1] := by
  change (raw t u).map (fun a => (a:ℝ)) = _
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [raw]

end LEMA.LL.Shear
