import Compatibility.SuspensionDomain

/-! A Borel selector with no integrability assumption. Replace it by one
within one unit of the infimum in its orbit. -/
noncomputable section
namespace LEMA.LL.Lattice
open Thompson Radial Suspension MeasureTheory Set
open scoped Classical
set_option maxHeartbeats 650000

structure Gauge where
  L : G4 → ℝ
  borel : Measurable L
  nonneg : ∀ x, 0 ≤ L x
  inv : ∀ x, L x⁻¹ = L x
  mul : ∀ x y, L (x*y) ≤ L x + L y

structure ChoiceOfCell where
  χ : G4 → Z4
  equiv : ∀ a g, χ (liftZ a * g) = a * χ g
  borel : MeasurableSet {g | χ g = 1}

variable (p : Gauge) (d : ChoiceOfCell)

def region := {x : G4 | d.χ x = 1}

def height (x : G4) : ℝ := ⨅ a : Z4, p.L (liftZ a * x)

theorem heightNonneg (x : G4) : 0 ≤ height p x :=
  le_ciInf (fun _ => p.nonneg _)

theorem heightBorel : Measurable (height p) := by
  letI : Countable Z4 := countableLattice
  exact Measurable.iInf (fun a : Z4 => p.borel.comp (measurable_const_mul (liftZ a)))

theorem heightLe (x : G4) (a : Z4) : height p x ≤ p.L (liftZ a * x) := by
  unfold height
  apply ciInf_le
  exact ⟨0,by rintro _ ⟨b,rfl⟩; exact p.nonneg _⟩

theorem heightShift (a : Z4) (x : G4) : height p (liftZ a * x) = height p x := by
  apply le_antisymm
  · apply le_ciInf
    intro b
    have e := heightLe p (liftZ a * x) (b*a⁻¹)
    rwa [map_mul,map_inv,mul_assoc,inv_mul_cancel_left] at e
  · apply le_ciInf
    intro b
    rw [← mul_assoc,← map_mul]
    exact heightLe p _ _

theorem heightRight (x g : G4) : height p (x*g) ≤ height p x + p.L g := by
  apply sub_le_iff_le_add.mp
  apply le_ciInf
  intro a
  apply sub_le_iff_le_add.mpr
  exact (heightLe p _ a).trans (by rw [← mul_assoc]; exact p.mul _ _)

theorem heightDiff (x g : G4) : |height p (x*g) - height p x| ≤ p.L g := by
  have v := heightRight p (x*g) g⁻¹
  rw [mul_inv_cancel_right,p.inv] at v
  exact abs_le.mpr ⟨by linarith, by linarith [heightRight p x g]⟩

theorem rawFiber (a : Z4) : MeasurableSet {x | d.χ x = a} := by
  have e : {x | d.χ x = a} = (fun x => liftZ a⁻¹ * x) ⁻¹' region d := by
    ext x
    change d.χ x = a ↔ d.χ (liftZ a⁻¹ * x) = 1
    rw [d.equiv,inv_mul_eq_one,eq_comm]
  rw [e]
  exact (measurable_const_mul (liftZ a⁻¹)) d.borel

theorem rawMeasurable {Y : Type} [MeasurableSpace Y] (f : Z4 → Y) :
    Measurable (fun x => f (d.χ x)) := by
  letI : Countable Z4 := countableLattice
  intro B _
  have e : (fun x => f (d.χ x)) ⁻¹' B =
      ⋃ a : {t : Z4 // f t ∈ B}, {x | d.χ x = a.val} := by
    ext x
    constructor
    · intro h
      exact mem_iUnion.mpr ⟨⟨d.χ x,h⟩,rfl⟩
    · intro h
      obtain ⟨i,hi⟩ := mem_iUnion.mp h
      change d.χ x = i.val at hi
      change f (d.χ x) ∈ B
      rw [hi]
      exact i.property
  rw [e]
  exact MeasurableSet.iUnion fun _ => rawFiber d _

def rep (x : G4) := liftZ (d.χ x)⁻¹ * x

theorem repBorel : Measurable (rep d) :=
  (rawMeasurable d (fun a => liftZ a⁻¹)).mul measurable_id

theorem repShift (a : Z4) (x : G4) : rep d (liftZ a*x) = rep d x := by
  unfold rep
  rw [d.equiv,mul_inv_rev,map_mul,map_inv liftZ a,mul_assoc,inv_mul_cancel_left]

theorem repId {x : G4} (h : x ∈ region d) : rep d x = x := by
  change d.χ x = 1 at h
  unfold rep
  rw [h,inv_one,map_one,one_mul]

theorem enumerateLattice : ∃ f : ℕ → Z4, Function.Surjective f := by
  letI : Countable Z4 := countableLattice
  obtain ⟨i,hi⟩ := exists_injective_nat Z4
  exact ⟨Function.invFun i,fun x => ⟨i x,Function.leftInverse_invFun hi x⟩⟩

include d
theorem nearCell : ∃ u : ChoiceOfCell, ∀ x ∈ region u, p.L x ≤ height p x + 1 := by
  obtain ⟨e,he⟩ := enumerateLattice
  let good (x : G4) (n : ℕ) := p.L (liftZ (e n) * x) < height p x + 1
  have existsGood (x : G4) : ∃ n, good x n := by
    have h : (⨅ a : Z4, p.L (liftZ a*x)) < height p x + 1 := lt_add_one _
    obtain ⟨a,ha⟩ := exists_lt_of_ciInf_lt h
    obtain ⟨n,rfl⟩ := he a
    exact ⟨n,ha⟩
  let index (x : G4) := Nat.find (existsGood x)
  have im : Measurable index :=
    measurable_find (p := good) existsGood (fun n =>
      measurableSet_lt (p.borel.comp (measurable_const_mul (liftZ (e n))))
        ((heightBorel p).add measurable_const))
  let sel (x : G4) := d.χ x * (e (index (rep d x)))⁻¹
  have eqv (a : Z4) (x : G4) : sel (liftZ a*x) = a * sel x := by
    unfold sel
    rw [d.equiv,repShift,mul_assoc]
  have eq (x : G4) : sel x = 1 ↔ d.χ x = e (index (rep d x)) := mul_inv_eq_one
  have mb : MeasurableSet {x | sel x = 1} := by
    have E : {x | sel x = 1} =
        ⋃ n : ℕ, {x | index (rep d x) = n} ∩ {x | d.χ x = e n} := by
      ext x
      simp only [mem_setOf_eq,eq,mem_iUnion,mem_inter_iff]
      exact ⟨fun h => ⟨_,rfl,h⟩,fun ⟨n,hn,hs⟩ => by rw [hn,hs]⟩
    rw [E]
    exact MeasurableSet.iUnion fun n =>
      ((im.comp (repBorel d)) (measurableSet_singleton n)).inter (rawFiber d _)
  refine ⟨⟨sel,eqv,mb⟩,?_⟩
  intro x hx
  have h := (eq x).mp hx
  have H : p.L (liftZ (e (index (rep d x))) * rep d x) < height p (rep d x) + 1 :=
    Nat.find_spec (existsGood (rep d x))
  rw [← h] at H
  unfold rep at H
  rw [heightShift,map_inv,mul_inv_cancel_left] at H
  exact H.le

end LEMA.LL.Lattice
