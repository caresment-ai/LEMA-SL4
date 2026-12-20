import Compatibility.SuspensionQuotient
import Mathlib.LinearAlgebra.Matrix.Reindex

/-! D026, Corollary 2. Restriction to an arbitrary embedded copy of the
integer group, followed by the concrete diagonal block embedding. -/
noncomputable section
namespace LEMA.LL.Lattice
open Thompson Radial Suspension MeasureTheory
open scoped Classical
set_option maxHeartbeats 650000

variable {H : Type} [Group H]

def control (f : H → ℝ) : Prop :=
  ∃ b c : ℝ, 0 ≤ c ∧ ∀ (s : Finset H) (R : ℝ), 0 ≤ R →
    (∀ g ∈ s, f g ≤ R) → (s.card : ℝ) ≤ Real.exp (c*R+b)

def pull (i : Z4 →* H) (d : Data H) : Data Z4 where
  l x y := d.l (i x) (i y)
  k x y z := d.k (i x) (i y) (i z)
  nonneg _ _ := d.nonneg _ _
  zero _ := d.zero _
  sym _ _ := d.sym _ _
  inv g x y := by simp only [map_mul, d.inv]
  psd x := by
    intro ι s f c
    exact d.psd (i x) s (fun j => i (f j)) c
  flip _ _ _ := d.flip _ _ _
  equiv g x y z := by simp only [map_mul, d.equiv]
  diag _ _ := d.diag _ _
  diff _ _ _ := d.diff _ _ _

theorem restrictCount (i : Z4 →* H) (hi : Function.Injective i) (d : Data H)
    (h : control (d.l 1)) : ExpBalls ((pull i d).l 1) := by
  obtain ⟨b,c,hc,h⟩ := h
  refine ⟨b,c,hc,?_⟩
  intro s R hR hmem
  have v := h (s.image i) R hR (by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    have e : d.l (i 1) (i x) ≤ R := hmem x hx
    rwa [map_one] at e)
  rw [Finset.card_image_of_injective s hi] at v
  exact v

theorem restrictSum (i : Z4 →* H) (hi : Function.Injective i) (d : Data H) (a : ℝ)
    (h : Summable (fun g => Real.exp (-a*d.l 1 g))) :
    Summable (fun g => Real.exp (-a*(pull i d).l 1 g)) := by
  change Summable (fun g => Real.exp (-a*d.l (i 1) (i g)))
  rw [map_one]
  exact h.comp_injective hi

abbrev SLZ (n : ℕ) := Matrix.SpecialLinearGroup (Fin n) ℤ

def block (m : ℕ) (g : Z4) : Matrix (Fin 4 ⊕ Fin m) (Fin 4 ⊕ Fin m) ℤ :=
  Matrix.fromBlocks g.val 0 0 1

theorem blockDet (m : ℕ) (g : Z4) : (block m g).det = 1 := by
  unfold block
  rw [Matrix.det_fromBlocks_zero₂₁,g.property,Matrix.det_one,mul_one]

theorem blockMul (m : ℕ) (g h : Z4) : block m (g*h) = block m g * block m h := by
  simp only [block,Matrix.SpecialLinearGroup.coe_mul,Matrix.fromBlocks_multiply,
    Matrix.zero_mul,Matrix.mul_zero,zero_add,add_zero,one_mul]

theorem blockInj (m : ℕ) : Function.Injective (block m) := by
  intro g h e
  exact Subtype.ext (Matrix.fromBlocks_inj.mp e).1

def indices {n : ℕ} (hn : 4 ≤ n) : Fin 4 ⊕ Fin (n-4) ≃ Fin n :=
  finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hn))

def embed {n : ℕ} (hn : 4 ≤ n) : Z4 →* SLZ n where
  toFun g := ⟨Matrix.reindexAlgEquiv ℤ ℤ (indices hn) (block (n-4) g), by
    rw [Matrix.reindexAlgEquiv_apply,Matrix.det_reindex_self,blockDet]⟩
  map_one' := by
    apply Subtype.ext
    change Matrix.reindexAlgEquiv ℤ ℤ (indices hn) (block (n-4) 1) = 1
    have e : block (n-4) 1 = 1 := Matrix.fromBlocks_one
    rw [e,map_one]
  map_mul' g h := by
    apply Subtype.ext
    exact (congrArg (Matrix.reindexAlgEquiv ℤ ℤ (indices hn)) (blockMul (n-4) g h)).trans
      (map_mul _ _ _)

theorem embedInj {n : ℕ} (hn : 4 ≤ n) : Function.Injective (embed hn) := by
  intro g h e
  apply blockInj (n-4)
  apply (Matrix.reindexAlgEquiv ℤ ℤ (indices hn)).injective
  exact congrArg (fun x : SLZ n => x.val) e

variable {μ : Measure G4} [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant]
variable (D : Domain μ)
include D

theorem subgroup (i : Z4 →* H) (hi : Function.Injective i) (d : Data H) :
    ¬ control (d.l 1) :=
  fun h => fromDomain D (pull i d) (restrictCount i hi d h)

theorem subgroupSum (i : Z4 →* H) (hi : Function.Injective i) (d : Data H)
    (a : ℝ) (ha : 0 ≤ a) : ¬ Summable (fun g => Real.exp (-a*d.l 1 g)) :=
  fun h => fromDomainSum D (pull i d) a ha (restrictSum i hi d a h)

theorem higher {n : ℕ} (hn : 4 ≤ n) (d : Data (SLZ n)) : ¬ control (d.l 1) :=
  subgroup D (embed hn) (embedInj hn) d

theorem higherSum {n : ℕ} (hn : 4 ≤ n) (d : Data (SLZ n)) (a : ℝ) (ha : 0 ≤ a) :
    ¬ Summable (fun g => Real.exp (-a*d.l 1 g)) :=
  subgroupSum D (embed hn) (embedInj hn) d a ha

end LEMA.LL.Lattice
