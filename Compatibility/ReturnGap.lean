import Compatibility.ReturnExclude

/-! The integer lattice is separated from the identity even after a
varying orthogonal conjugation and inverse transpose. -/
noncomputable section
namespace LEMA.LL.Induction
open Matrix Thompson Radial MeasureTheory Finset
open scoped Classical
set_option maxHeartbeats 420000

def gap (X : M) := trace ((X-1)ᵀ*(X-1))

theorem gapOrth (R X : M) (h : Rᵀ*R = 1) (k : R*Rᵀ = 1) :
    gap (R*X*Rᵀ) = gap X := by
  have e : R*X*Rᵀ-1 = R*(X-1)*Rᵀ := by rw [mul_sub,mul_one,sub_mul,k]
  unfold gap
  rw [e,transpose_mul,transpose_mul,transpose_transpose]
  have u (A : M) : Rᵀ*(R*A) = A := by rw [← Matrix.mul_assoc,h,one_mul]
  simp only [Matrix.mul_assoc,u]
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,trace_mul_comm,
    ← Matrix.mul_assoc,← Matrix.mul_assoc,h,one_mul]

theorem gapTr (X : M) : gap Xᵀ = gap X := by
  unfold gap
  rw [show Xᵀ-1 = (X-1)ᵀ by rw [transpose_sub,transpose_one],
    transpose_transpose,trace_mul_comm]

theorem gapEntry (X : M) (i j : Fin 4) : ((X-1) i j)^2 ≤ gap X := by
  have e : gap X = ∑ v, ∑ u, ((X-1) u v)^2 := by
    simp only [gap,Matrix.trace,diag_apply,mul_apply,transpose_apply,pow_two]
  rw [e]
  apply le_trans (b := ∑ u, ((X-1) u j)^2)
  · exact single_le_sum (f := fun u => ((X-1) u j)^2) (fun _ _ => sq_nonneg _) (mem_univ i)
  exact single_le_sum (f := fun v => ∑ u, ((X-1) u v)^2)
    (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ j)

theorem integerGap (a : Z4) (h : gap (liftZ a).val < 1) : a = 1 := by
  apply Subtype.ext
  apply Matrix.ext
  intro i j
  let n : ℤ := a.val i j - (1 : Matrix (Fin 4) (Fin 4) ℤ) i j
  have e : ((liftZ a).val-1) i j = (n:ℝ) := by
    rw [Matrix.sub_apply]
    change (a.val i j:ℝ) - (1:M) i j = _
    simp [n,Matrix.one_apply]
  have s := (gapEntry (liftZ a).val i j).trans_lt h
  rw [e] at s
  have q : n^2 < 1 := by exact_mod_cast s
  have b : n^2 = 0 := by have := sq_nonneg n; omega
  change a.val i j = (1 : Matrix (Fin 4) (Fin 4) ℤ) i j
  apply sub_eq_zero.mp
  exact sq_eq_zero_iff.mp b

def angular (A : G4 →* G4) : Prop :=
  ∃ R : M, Rᵀ*R = 1 ∧ R*Rᵀ = 1 ∧
    ∀ g : G4, (A g).val = R*g.val*Rᵀ ∨ (A g).val = R*(g⁻¹).valᵀ*Rᵀ

theorem separated {A : G4 →* G4} (h : angular A) (a : Z4)
    (q : gap (A (liftZ a)).val < 1) : a = 1 := by
  obtain ⟨R,l,r,t⟩ := h
  rcases t (liftZ a) with e | e
  · rw [e,gapOrth R _ l r] at q
    exact integerGap _ q
  rw [e,gapOrth R _ l r,gapTr] at q
  apply inv_eq_one.mp
  apply integerGap
  rw [map_inv]
  exact q

end LEMA.LL.Induction
