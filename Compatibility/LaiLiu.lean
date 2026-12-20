import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The finite-list form and the data of equation (1). -/
noncomputable section
open Finset
open scoped ComplexConjugate
namespace LEMA.LL
set_option maxHeartbeats 3200000
variable {G : Type}

def Positive (K : G → G → ℂ) : Prop :=
  ∀ {ι : Type} (s : Finset ι) (f : ι → G) (c : ι → ℂ),
    0 ≤ (∑ i ∈ s, ∑ j ∈ s, K (f i) (f j) * (c i * conj (c j))).re

def shift (K : G → G → ℂ) (p : G) (u : ℂ) (i j : G) :=
  K i j - u*K p j - conj u*K i p + u*conj u*K p p

theorem Positive.shifted {K : G → G → ℂ} (h : Positive K) (p : G) (u : ℂ) :
    Positive (shift K p u) := by
  intro ι s f c
  let q : ι × Bool → G := fun a => if a.2 then p else f a.1
  let d : ι × Bool → ℂ := fun a => if a.2 then -u*c a.1 else c a.1
  suffices e : (∑ i ∈ s, ∑ j ∈ s, shift K p u (f i) (f j) * (c i * conj (c j))) =
      ∑ i ∈ s ×ˢ (univ : Finset Bool), ∑ j ∈ s ×ˢ (univ : Finset Bool),
        K (q i) (q j) * (d i * conj (d j)) by
    rw [e]
    exact h _ q d
  simp only [sum_product]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm (s := (univ : Finset Bool)) (t := s)]
  refine sum_congr rfl fun j _ => ?_
  simp [q,d,shift]
  ring

structure Data (G : Type) [Group G] where
  l : G → G → ℝ
  k : G → G → G → ℝ
  nonneg : ∀ x y, 0 ≤ l x y
  zero : ∀ x, l x x = 0
  sym : ∀ x y, l x y = l y x
  inv : ∀ g x y, l (g*x) (g*y) = l x y
  psd : ∀ x, Positive (fun y z => (k x y z : ℂ))
  flip : ∀ x y z, k x y z = k x z y
  equiv : ∀ g x y z, k (g*x) (g*y) (g*z) = k x y z
  diag : ∀ x y, k x y y = l x y
  diff : ∀ x y z, k x y z - k y x z = l x z - l y z

end LEMA.LL
