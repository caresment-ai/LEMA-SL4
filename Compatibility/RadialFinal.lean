import Compatibility.RadialPlane
import Compatibility.RadialGrowth

/-! A squaring obstruction. The lists only use integral points. -/
noncomputable section
namespace LEMA.LL.Radial
open Thompson Shear Families
set_option maxHeartbeats 5500000
variable {F : M → ℝ} {k : Z4 → Z4 → Z4 → ℝ}

theorem finiteBound {n : ℕ} (p : Fin n → Fin n → ℝ → Prop)
    (ex : ∀ i j, ∃ C, p i j C)
    (up : ∀ i j c d, c ≤ d → p i j c → p i j d) :
    ∃ C, ∀ i j, p i j C := by
  choose c h using ex
  obtain ⟨C,hC⟩ := (Set.finite_range (fun x : Fin n × Fin n => c x.1 x.2)).bddAbove
  exact ⟨C,fun i j => up i j _ _ (hC ⟨(i,j),rfl⟩) (h i j)⟩

theorem shrink (w : Law F) (h : Tripod.Local (dist F) k)
    (X Y : ℕ → Fin 100 → Z4) (f g : ℕ → ℝ) (nn : ∀ t, 0 ≤ g t)
    (interior : ∀ i j, i ≠ j → ∃ C : ℝ, ∀ t : ℕ, 1 ≤ t →
      f t ≤ 1021/1000*dist F (X t i) (X t j) + C ∧
      f t ≤ 1021/1000*dist F (Y t i) (Y t j) + C)
    (cross : ∀ i j, ∃ C : ℝ, ∀ t : ℕ, dist F (X t i) (Y t j) ≤ 101/100*g t+C) :
    ∃ C : ℝ, ∀ t : ℕ, 1 ≤ t → f t ≤ 7/5*g t+C := by
  obtain ⟨S,hs⟩ := finiteBound (fun i j c => i ≠ j → ∀ t : ℕ, 1 ≤ t →
      f t ≤ 1021/1000*dist F (X t i) (X t j) + c ∧
      f t ≤ 1021/1000*dist F (Y t i) (Y t j) + c) (by
        intro i j
        by_cases e : i = j
        · exact ⟨0,fun h => (h e).elim⟩
        obtain ⟨c,hc⟩ := interior i j e
        exact ⟨c,fun _ => hc⟩) (by
        intro i j c d le H e t ht
        exact ⟨(H e t ht).1.trans (add_le_add le_rfl le),
          (H e t ht).2.trans (add_le_add le_rfl le)⟩)
  obtain ⟨R,hr⟩ := finiteBound (fun i j c => ∀ t : ℕ,
    dist F (X t i) (Y t j) ≤ 101/100*g t+c) cross (by
      intro i j c d le H t
      exact (H t).trans (add_le_add le_rfl le))
  refine ⟨S+2*|R|,?_⟩
  intro t ht
  have v := Families.test h (by decide : 0 < 100) (X t) (Y t)
    (fun x => w.nn _ (detQ x x)) ((f t-S)/(1021/1000)) (101/100*g t+R)
    (by intro i j e; linarith only [(hs i j e t ht).1])
    (by intro i j e; linarith only [(hs i j e t ht).2])
    (fun i j => hr i j t)
  norm_num at v
  linarith only [v,nn t,le_abs_self R,abs_nonneg R]

theorem recurrence (w : Law F) (h : Tripod.Local (dist F) k) :
    ∃ C : ℝ, ∀ t : ℕ, 1 ≤ t → A F (t^2) ≤ 199/100*A F t+C := by
  have nn (t : ℕ) : 0 ≤ A F t := w.nn _ (detH _ _)
  have r : ∃ C : ℝ, ∀ t : ℕ, 1 ≤ t → B F t ≤ 7/5*A F t+C := by
    apply shrink w h (fun t i => shear t (D i)) (fun t i => shear t (E i)) _ _ nn
    · intro i j e
      obtain ⟨a,ha⟩ := rankIn w _ _ (parallel i j e).1
      obtain ⟨b,hb⟩ := rankIn w _ _ (parallel i j e).2
      refine ⟨max a b,fun t _ => ?_⟩
      have u (x y : Z4) : 0 ≤ dist F x y := w.nn _ (detQ x y)
      constructor
      · linarith only [ha t,le_max_left a b,u (shear t (D i)) (shear t (D j))]
      · linarith only [hb t,le_max_right a b,u (shear t (E i)) (shear t (E j))]
    exact rankOut w
  have s := shrink w h P Q (fun t => A F (t^2)) (B F)
    (fun _ => w.nn _ (detH _ _)) (planeIn w) (planeOut w)
  obtain ⟨a,ha⟩ := r
  obtain ⟨b,hb⟩ := s
  refine ⟨7/5*a+b,fun t ht => ?_⟩
  linarith only [nn t,ha t ht,hb t ht]

theorem obstruction (w : Law F) (h : Tripod.Local (dist F) k) :
    ¬ ExpBalls (fun x => F (liftZ x).val) := by
  obtain ⟨C,hC⟩ := recurrence w h
  apply counting _ (A F) (fun _ => w.nn _ (detH _ _)) _ C hC
  intro t ht i hi
  have p : (0:ℝ) < t := by exact_mod_cast (show 0 < t by omega)
  have e : (liftZ (ray i)).val = H (i:ℝ) 0 := by
    change (realShear i ⟨1,0,0,0⟩).val = _
    rw [entries]
    simp [H,U]
  rw [e]
  apply spread w _ _ p
  rw [abs_of_nonneg (Nat.cast_nonneg i)]
  exact_mod_cast hi.le

theorem onLattice (d : Data Z4) (s : Symmetry F)
    (nn : ∀ X : M, X.det = 1 → 0 ≤ F X)
    (sub : ∀ A B : M, A.det = 1 → B.det = 1 → F (A*B) ≤ F A+F B)
    (e : ∀ g : Z4, F (liftZ g).val = d.l 1 g) : ¬ ExpBalls (d.l 1) := by
  have u : dist F = d.l := by
    funext x y
    have r := d.inv x⁻¹ x y
    rw [inv_mul_cancel,← e,map_mul,map_inv] at r
    exact r
  have v : Tripod.Local (dist F) d.k := by
    rw [u]
    exact ⟨d.sym,d.psd,d.flip,d.diag,d.diff⟩
  have a : (fun x => F (liftZ x).val) = d.l 1 := funext e
  rw [← a]
  exact obstruction (ofLength s nn sub) v

theorem onReal (d : Data G4) (s : Symmetry F) (e : ∀ g : G4, F g.val = d.l 1 g) :
    ¬ ExpBalls (fun x => d.l 1 (liftZ x)) := by
  have u : dist F = (fun x y => d.l (liftZ x) (liftZ y)) := by
    funext x y
    have r := d.inv (liftZ x)⁻¹ (liftZ x) (liftZ y)
    rw [inv_mul_cancel,← e] at r
    exact r
  have v : Tripod.Local (dist F) (fun x y z => d.k (liftZ x) (liftZ y) (liftZ z)) := by
    rw [u]
    refine ⟨fun _ _ => d.sym _ _,?_,fun _ _ _ => d.flip _ _ _,
      fun _ _ => d.diag _ _,fun _ _ _ => d.diff _ _ _⟩
    intro x I S f c
    exact d.psd _ S (fun i => liftZ (f i)) c
  have a := obstruction (realLaw d s e) v
  simpa only [e] using a

end LEMA.LL.Radial
