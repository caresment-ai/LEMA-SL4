import Compatibility.Tripod

/-! A necessary inequality for two lists, with repetitions and ordered pairs. -/
noncomputable section
namespace LEMA.LL.Families
open Finset
open scoped ComplexConjugate
set_option maxHeartbeats 3200000
variable {X : Type} {n : ℕ} {l : X → X → ℝ} {k : X → X → X → ℝ}

def total (d : X → X → ℝ) (A B : Fin n → X) := ∑ i, ∑ j, d (A i) (B j)
def corr (K : X → X → X → ℝ) (A B : Fin n → X) :=
  ∑ i, ∑ j, ∑ u, K (A i) (B j) (B u)

theorem rotated (K : X → X → X → ℝ) (A B : Fin n → X) :
    (∑ i, ∑ j, ∑ u, K (B u) (A i) (A j)) = corr K B A := by
  unfold corr
  calc
    _ = ∑ i, ∑ u, ∑ j, K (B u) (A i) (A j) :=
      sum_congr rfl fun _ _ => sum_comm
    _ = _ := sum_comm

theorem row (h : Tripod.Local l k) (a b : X) (B : Fin n → X) :
    3*(n:ℝ)^2*l a b + 4*(n:ℝ)*(∑ u, k (B u) a b) ≤
      4*(n:ℝ)*(∑ u, l b (B u)) + 4*total (k a) B B := by
  let K := shift (fun i j => (k a i j : ℂ)) b ((1/2:ℝ):ℂ)
  have ps : Positive K :=
    @Positive.shifted X (fun i j => (k a i j : ℂ)) (h.pos a) b ((1/2:ℝ):ℂ)
  have v := ps univ B (fun _ => 2)
  have e (x y : X) :
      (K x y * ((2:ℂ) * conj (2:ℂ))).re =
      4*k a x y - 2*k x a b - 2*k y a b - 3*l a b + 2*l b x + 2*l b y := by
    norm_num [K,shift,Complex.mul_re,Complex.mul_im]
    linarith only [h.diag a b,h.flip a b y,h.flip a b x,h.diff a y b,h.diff a x b,
      h.sym b x,h.sym b y]
  simp only [Complex.re_sum,e,sum_add_distrib,sum_sub_distrib,← mul_sum,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at v
  unfold total
  linarith only [v]

theorem half (h : Tripod.Local l k) (A B : Fin n → X) :
    3*(n:ℝ)^2*total l A A + 4*(n:ℝ)*corr k B A ≤
    4*(n:ℝ)^2*total l A B + 4*(n:ℝ)*corr k A B := by
  have v := sum_le_sum (s := univ) fun i _ =>
    sum_le_sum (s := univ) fun j _ => row h (A i) (A j) B
  simp only [sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at v
  rw [← rotated]
  unfold total corr at *
  linarith only [v]

theorem twoLists (h : Tripod.Local l k) (A B : Fin n → X) :
    3*(total l A A + total l B B) ≤ 8*total l A B := by
  by_cases hn : n = 0
  · subst n
    simp [total]
  have e : total l B A = total l A B := by
    unfold total
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => h.sym _ _
  have s := half h B A
  rw [e] at s
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (n:ℝ)^2)
  linarith only [half h A B,s]

theorem innerBound (A : Fin n → X) (s : ℝ)
    (diag : ∀ i, 0 ≤ l (A i) (A i))
    (lo : ∀ i j, i ≠ j → s ≤ l (A i) (A j)) :
    (n:ℝ)*((n:ℝ)-1)*s ≤ total l A A := by
  have r (i : Fin n) : ((n:ℝ)-1)*s ≤ ∑ j, l (A i) (A j) := by
    calc
      _ = ∑ j : Fin n, (s - if j = i then s else 0) := by
        simp [sum_sub_distrib]
        ring
      _ ≤ _ := by
        apply sum_le_sum
        intro j _
        by_cases e : j = i
        · subst j
          simpa using diag i
        · simpa [e] using lo i j (Ne.symm e)
  simpa [total,mul_assoc] using (sum_le_sum (s := univ) fun i _ => r i)

theorem test (h : Tripod.Local l k) (hn : 0 < n) (A B : Fin n → X)
    (diag : ∀ x, 0 ≤ l x x) (s r : ℝ)
    (hA : ∀ i j, i ≠ j → s ≤ l (A i) (A j))
    (hB : ∀ i j, i ≠ j → s ≤ l (B i) (B j))
    (cross : ∀ i j, l (A i) (B j) ≤ r) :
    3*((n:ℝ)-1)*s ≤ 4*(n:ℝ)*r := by
  have c : total l A B ≤ (n:ℝ)*((n:ℝ)*r) := by
    simpa [total] using (sum_le_sum (s := univ) fun i _ =>
      sum_le_sum (s := univ) fun j _ => cross i j)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (n:ℝ))
  linarith only [twoLists h A B,innerBound A s (fun i => diag _) hA,
    innerBound B s (fun i => diag _) hB,c]

end LEMA.LL.Families
