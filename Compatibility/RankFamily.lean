import Compatibility.FamilyBounds

/-! The two rulings of a split quadric give integral blocks of arbitrary cardinality. -/
noncomputable section
namespace LEMA.LL.Families
open Thompson Shear
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 3600000
variable {n : ℕ}

def fst (i : Fin n) : ℤ := (i.val:ℤ)+1
def snd (i : Fin n) : ℤ := (↑(n.factorial / (i.val+1)) : ℤ)
def D (i : Fin n) : Block := ⟨fst i,0,0,snd i⟩
def E (i : Fin n) : Block := ⟨0,fst i,snd i,0⟩

theorem product (i : Fin n) : fst i * snd i = (n.factorial:ℤ) := by
  have hd := Nat.dvd_factorial (Nat.succ_pos i.val) i.isLt
  unfold fst snd
  exact_mod_cast Nat.mul_div_cancel' hd

theorem diffs (i j : Fin n) (h : i ≠ j) :
    fst j - fst i ≠ 0 ∧ snd j - snd i ≠ 0 := by
  have f : fst j - fst i ≠ 0 := by unfold fst; omega
  refine ⟨f,?_⟩
  intro e
  have nz : snd i ≠ 0 := by
    intro z
    have v := product i
    rw [z,mul_zero] at v
    exact (by exact_mod_cast Nat.factorial_pos n : (0:ℤ) < n.factorial).ne v
  have v := product j
  rw [sub_eq_zero.mp e,← product i] at v
  exact f (sub_eq_zero.mpr (mul_right_cancel₀ nz v))

theorem parallel (i j : Fin n) (h : i ≠ j) :
    minor (gap (D i) (D j)) ≠ 0 ∧ minor (gap (E i) (E j)) ≠ 0 := by
  have z := mul_ne_zero (diffs i j h).1 (diffs i j h).2
  simp [minor,gap,D,E,z]

theorem transverse (i j : Fin n) : minor (gap (D i) (E j)) = 0 := by
  simp [minor,gap,D,E,product]

end LEMA.LL.Families
