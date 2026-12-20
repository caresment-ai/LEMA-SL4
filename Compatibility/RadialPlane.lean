import Compatibility.RadialRank

/-! Plane quotients become large transvections after conjugation
by lower transvections of amplitude at most one. -/
noncomputable section
namespace LEMA.LL.Radial
open Matrix Thompson Shear Families
set_option maxHeartbeats 8500000
set_option maxRecDepth 8192
attribute [local simp] Shear.indexTwo Shear.indexThree Shear.indexTail

def L (s t : ℝ) : M := (H s t)ᵀ

theorem detL (s t : ℝ) : (L s t).det = 1 := by rw [L,det_transpose,detH]

theorem cancelP (t d : ℝ) (p : t ≠ 0) :
    L t⁻¹ 0 * pairMat d 0 t 0 t 0 * L (-t⁻¹) 0 = H (t^2*(-d)) 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [L,H,U,pairMat,Matrix.mul_apply,Fin.sum_univ_four] <;> field_simp <;> ring

theorem cancelQ (t d : ℝ) (p : t ≠ 0) :
    L 0 t⁻¹ * pairMat 0 d 0 t 0 t * L 0 (-t⁻¹) = H 0 (t^2*(-d)) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [L,H,U,pairMat,Matrix.mul_apply,Fin.sum_univ_four] <;> field_simp <;> ring

theorem acrossPQ {n : ℕ} (i j : Fin n) (t : ℕ) :
    quot (P t i) (Q t j) = L 0 j.val * H (-(t:ℝ)) t * L (-(i.val:ℝ)) 0 := by
  unfold quot P Q
  rw [pairVal]
  ext u v
  fin_cases u <;> fin_cases v <;>
    norm_num [L,H,U,pairMat,Matrix.mul_apply,Fin.sum_univ_four]
  ring

variable {F : M → ℝ} {n : ℕ}

theorem smallL (w : Law F) (s : ℝ) (h : |s| ≤ 1) :
    F (L s 0) ≤ 6*F (H 1 0) ∧ F (L 0 s) ≤ 6*F (H 1 0) := by
  unfold L
  rw [w.tr _ (detH _ _),w.tr _ (detH _ _),swapH w 0 s]
  exact ⟨spread w _ _ zero_lt_one h,spread w _ _ zero_lt_one h⟩

theorem planeIn (w : Law F) (i j : Fin n) (hne : i ≠ j) :
    ∃ C : ℝ, ∀ t : ℕ, 1 ≤ t →
      A F (t^2) ≤ 1021/1000*dist F (P t i) (P t j) + C ∧
      A F (t^2) ≤ 1021/1000*dist F (Q t i) (Q t j) + C := by
  let d := (j.val:ℝ)-i.val
  have hn : -d ≠ 0 := by
    apply neg_ne_zero.mpr
    change (j.val:ℝ)-i.val ≠ 0
    exact_mod_cast (show (j.val:ℤ)-i.val ≠ 0 by omega)
  obtain ⟨C,hC⟩ := scaled w _ hn
  refine ⟨C+25000*F (H 1 0),?_⟩
  intro t ht
  have p : (1:ℝ) ≤ t := by exact_mod_cast ht
  have z : (0:ℝ) < t := by linarith
  have r : |(t:ℝ)⁻¹| ≤ 1 := by
    rw [abs_of_pos (inv_pos.mpr z)]
    exact inv_le_one_of_one_le₀ p
  have a := smallL w _ r
  have b := smallL w (-(t:ℝ)⁻¹) (by rwa [abs_neg])
  have x := sandwich w _ _ _ (detL (t:ℝ)⁻¹ 0) (detQ (P t i) (P t j)) (detL (-(t:ℝ)⁻¹) 0)
  have y := sandwich w _ _ _ (detL 0 (t:ℝ)⁻¹) (detQ (Q t i) (Q t j)) (detL 0 (-(t:ℝ)⁻¹))
  have p1 : quot (P t i) (P t j) = pairMat d 0 t 0 t 0 := by
    unfold quot P
    rw [pairVal]
    simp [d]
  have p2 : quot (Q t i) (Q t j) = pairMat 0 d 0 t 0 t := by
    unfold quot Q
    rw [pairVal]
    simp [d]
  have xp := w.nn _ (detQ (P t i) (P t j))
  have yp := w.nn _ (detQ (Q t i) (Q t j))
  unfold A dist
  rw [Nat.cast_pow,p1,p2]
  rw [p1,cancelP _ _ z.ne'] at x
  rw [p2,cancelQ _ _ z.ne',swapH w 0] at y
  rw [p1] at xp
  rw [p2] at yp
  have nn := w.nn _ (detH 1 0)
  constructor
  · linarith only [x,hC ((t:ℝ)^2),xp,a.1,b.1,nn]
  · linarith only [y,hC ((t:ℝ)^2),yp,a.2,b.2,nn]

theorem planeOut (w : Law F) (i j : Fin n) :
    ∃ C : ℝ, ∀ t : ℕ, dist F (P t i) (Q t j) ≤ 101/100*B F t + C := by
  refine ⟨2000*(F (L 0 j.val)+F (L (-(i.val:ℝ)) 0)),fun t => ?_⟩
  have h := sandwich w _ _ _ (detL 0 j.val) (detH (-(t:ℝ)) t) (detL (-(i.val:ℝ)) 0)
  rw [← acrossPQ,flipSign w] at h
  exact h

end LEMA.LL.Radial
