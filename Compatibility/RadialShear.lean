import Compatibility.RadialLaw
import Compatibility.PlaneFamily
import Compatibility.RankFamily

/-! Rotating a single column bounds every smaller transvection without
assuming continuity, measurability or monotonicity of the profile. -/
noncomputable section
namespace LEMA.LL.Radial
open Matrix Thompson Shear Families
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192
attribute [local simp] Shear.indexTwo Shear.indexThree Shear.indexTail

def U (a b c d : ℝ) : M := !![1,0,a,b;0,1,c,d;0,0,1,0;0,0,0,1]
def H (a b : ℝ) := U a 0 0 b
def R (a b : ℝ) : M := !![a,-b,0,0;b,a,0,0;0,0,1,0;0,0,0,1]
def swap : M := !![0,1,0,0;1,0,0,0;0,0,0,1;0,0,1,0]
def A (F : M → ℝ) (t : ℕ) := F (H t 0)
def B (F : M → ℝ) (t : ℕ) := F (H t t)
def quot (x y : Z4) : M := ((liftZ x)⁻¹ * liftZ y).val
def dist (F : M → ℝ) (x y : Z4) := F (quot x y)

theorem detQ (x y : Z4) : (quot x y).det = 1 :=
  ((liftZ x)⁻¹ * liftZ y).property

theorem detU (a b c d : ℝ) : (U a b c d).det = 1 := by
  have h : (U a b c d).BlockTriangular id := by
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [U,Fin.lt_def]
  rw [Matrix.det_of_upperTriangular (M := U a b c d) h]
  have e : ∀ i, U a b c d i i = 1 := by
    intro i
    fin_cases i <;> norm_num [U]
  simp [e]

theorem detH (a b : ℝ) : (H a b).det = 1 := detU _ _ _ _

theorem rotOrth (a b : ℝ) (e : a^2+b^2 = 1) : (R a b)ᵀ * R a b = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [R,Matrix.mul_apply,Fin.sum_univ_four,Matrix.one_apply] <;> nlinarith only [e]

theorem rotate (a b t : ℝ) (e : a^2+b^2 = 1) :
    R a b * H t 0 * (R a b)ᵀ = U (a*t) 0 (b*t) 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [R,H,U,Matrix.mul_apply,Fin.sum_univ_four] <;> nlinarith only [e]

variable {F : M → ℝ}

theorem swapH (w : Law F) (s t : ℝ) : F (H s t) = F (H t s) := by
  have o : swapᵀ * swap = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [swap,Matrix.mul_apply,Fin.sum_univ_four,Matrix.one_apply]
  have v : swap * H s t * swapᵀ = H t s := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [swap,H,U,Matrix.mul_apply,Fin.sum_univ_four]
  exact ((congrArg F v).symm.trans (w.orth _ _ o (detH s t))).symm

theorem spread (w : Law F) (s t : ℝ) (ht : 0 < t) (h : |s| ≤ t) :
    F (H s 0) ≤ 6*F (H t 0) := by
  let a := s/(2*t)
  let b := Real.sqrt (1-a^2)
  have he : a*(2*t) = s := div_mul_cancel₀ _ (by positivity)
  have ma : |a| ≤ 1 := by
    unfold a
    rw [abs_div,abs_of_pos (by positivity : 0 < 2*t)]
    exact (div_le_one (by positivity)).mpr (by linarith)
  have k := abs_le.mp ma
  have u : a^2+b^2 = 1 := by
    unfold b
    rw [Real.sq_sqrt (by nlinarith [k.1,k.2])]
    ring
  have v (z : ℝ) (hz : a^2+z^2 = 1) :
      F (U (a*t) 0 (z*t) 0) = F (H t 0) := by
    rw [← rotate a z t hz,w.orth _ _ (rotOrth _ _ hz) (detH _ _)]
  have m : U (a*t) 0 (b*t) 0 * U (a*t) 0 (-b*t) 0 = H s 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [U,H,Matrix.mul_apply,Fin.sum_univ_four]
    linarith only [he]
  have z := w.cheap _ _ (detU (a*t) 0 (b*t) 0) (detU (a*t) 0 (-b*t) 0)
  rw [m,v b u,v (-b) (by rw [neg_sq]; exact u)] at z
  linarith only [z]

theorem flipSign (w : Law F) (t : ℝ) : F (H (-t) t) = F (H t t) := by
  let D : M := !![-1,0,0,0;0,1,0,0;0,0,1,0;0,0,0,1]
  have o : Dᵀ * D = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [D,Matrix.mul_apply,Fin.sum_univ_four,Matrix.one_apply]
  have e : D * H t t * Dᵀ = H (-t) t := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [D,H,U,Matrix.mul_apply,Fin.sum_univ_four]
  rw [← e,w.orth _ _ o (detH _ _)]

theorem quotientShear (t : ℕ) (u v : Block) :
    quot (shear t u) (shear t v) =
      U ((t:ℝ)*(gap u v).a) ((t:ℝ)*(gap u v).b)
        ((t:ℝ)*(gap u v).c) ((t:ℝ)*(gap u v).d) := by
  change ((realShear t u)⁻¹ * realShear t v).val = _
  rw [quotientReal,entries]
  rfl

end LEMA.LL.Radial
