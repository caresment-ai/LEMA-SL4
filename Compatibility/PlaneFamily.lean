import Compatibility.FamilyBounds

/-! Two independent SL₂ planes, in the coordinates (0,2) and (1,3). -/
noncomputable section
namespace LEMA.LL.Families
open Matrix Thompson Shear
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
attribute [local simp] Shear.indexTwo Shear.indexThree Shear.indexTail

def low (a b : ℤ) : Z4 :=
  ⟨(raw 1 ⟨a,0,0,b⟩)ᵀ,by rw [Matrix.det_transpose,determinant]⟩
def point (a b r s : ℤ) : Z4 := low a b * shear 1 ⟨r,0,0,s⟩
def P {n : ℕ} (t : ℕ) (i : Fin n) := point i.val 0 t 0
def Q {n : ℕ} (t : ℕ) (i : Fin n) := point 0 i.val 0 t

theorem pointVal (a b r s : ℤ) :
    (liftZ (point a b r s)).val =
    !![(1:ℝ),0,r,0;0,1,0,s;a,0,1+(a:ℝ)*r,0;0,b,0,1+(b:ℝ)*s] := by
  change ((raw 1 ⟨a,0,0,b⟩)ᵀ * raw 1 ⟨r,0,0,s⟩).map (fun z => (z:ℝ)) = _
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply,Fin.sum_univ_four,raw,add_comm]

def pairMat (a b r s u v : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1-r*a,0,u-r-r*a*u,0; 0,1-s*b,0,v-s-s*b*v; a,0,1+a*u,0; 0,b,0,1+b*v]

theorem pairVal (a b c d r s u v : ℤ) :
    ((liftZ (point a b r s))⁻¹ * liftZ (point c d u v)).val =
    pairMat ((c:ℝ)-a) ((d:ℝ)-b) r s u v := by
  let g := liftZ (point a b r s)
  let f := liftZ (point c d u v)
  let m := pairMat ((c:ℝ)-a) ((d:ℝ)-b) r s u v
  have e : g.val * m = f.val := by
    unfold g f m
    rw [pointVal,pointVal]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply,Fin.sum_univ_four,pairMat] <;> ring
  change (g⁻¹*f).val = m
  rw [Matrix.SpecialLinearGroup.coe_mul,← e,← Matrix.mul_assoc,
    ← Matrix.SpecialLinearGroup.coe_mul,inv_mul_cancel]
  exact Matrix.one_mul m

end LEMA.LL.Families
