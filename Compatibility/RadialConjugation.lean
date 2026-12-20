import Compatibility.RadialLaw

/-! Intertwining by a fixed invertible matrix costs a constant.
A reflection and a scalar put the intertwiner in SL₄. -/
noncomputable section
namespace LEMA.LL.Radial
open Matrix Thompson Shear
set_option maxHeartbeats 4500000
variable {F : M → ℝ}

def J : M := diagonal ![-1,1,1,1]

theorem Jdet : J.det = -1 := by
  rw [J,det_diagonal]
  norm_num [Fin.prod_univ_succ]

theorem Jorth : Jᵀ*J = 1 := by
  rw [J,diagonal_transpose,diagonal_mul_diagonal]
  have e : (fun i : Fin 4 => (![-1,1,1,1] i : ℝ) * ![-1,1,1,1] i) = fun _ => 1 := by
    funext i
    fin_cases i <;> norm_num
  rw [e]
  exact diagonal_one

theorem positiveConj (w : Law F) (P : M) (p : 0 < P.det) :
    ∃ C : ℝ, ∀ X Y : M, X.det = 1 → Y.det = 1 → X*P = P*Y →
      F X ≤ 101/100*F Y + C := by
  let c := Real.sqrt (Real.sqrt (P.det)⁻¹)
  have e : c^4 = (P.det)⁻¹ := by
    rw [show c^4 = (c^2)^2 by ring]
    unfold c
    rw [Real.sq_sqrt (Real.sqrt_nonneg _),Real.sq_sqrt (by positivity)]
  let Q := c • P
  have q : Q.det = 1 := by
    unfold Q
    rw [det_smul,Fintype.card_fin,e,inv_mul_cancel₀ p.ne']
  have iq := Matrix.mul_nonsing_inv Q (by rw [q]; exact isUnit_one)
  have qi := congrArg Matrix.det iq
  rw [det_mul,q,one_mul,det_one] at qi
  refine ⟨2000*(F Q+F Q⁻¹),?_⟩
  intro X Y _ y h
  have a : X*Q = Q*Y := by
    unfold Q
    rw [Matrix.mul_smul,Matrix.smul_mul,h]
  have z := sandwich w Q Y Q⁻¹ q y qi
  rw [← a,Matrix.mul_assoc,iq,Matrix.mul_one] at z
  exact z

theorem conjugate (w : Law F) (P : M) (p : P.det ≠ 0) :
    ∃ C : ℝ, ∀ X Y : M, X.det = 1 → Y.det = 1 → X*P = P*Y →
      F X ≤ 101/100*F Y + C := by
  rcases lt_or_gt_of_ne p with v | v
  · have u : 0 < (J*P).det := by rw [det_mul,Jdet]; linarith
    obtain ⟨C,h⟩ := positiveConj w _ u
    refine ⟨C,?_⟩
    intro X Y x y e
    have d : (J*X*Jᵀ).det = 1 := by rw [det_mul,det_mul,det_transpose,Jdet,x]; norm_num
    have a : J*X*Jᵀ*(J*P) = J*P*Y := by
      rw [Matrix.mul_assoc (J*X),← Matrix.mul_assoc Jᵀ,Jorth,Matrix.one_mul,
        Matrix.mul_assoc,e,Matrix.mul_assoc]
    rw [← w.orth J X Jorth x]
    exact h _ _ d y a
  exact positiveConj w P v

theorem factor (w : Law F) (P Q : M) (r : ℝ) (nz : r ≠ 0) (u : P*Q = r • (1:M)) :
    ∃ C : ℝ, ∀ X Y : M, X.det = 1 → Y.det = 1 → X*P = P*Y →
      F X ≤ 101/100*F Y + C := by
  apply conjugate w
  intro z
  have v := congrArg Matrix.det u
  rw [det_mul,z,zero_mul,det_smul,det_one,mul_one] at v
  exact (pow_ne_zero _ nz) v.symm

end LEMA.LL.Radial
