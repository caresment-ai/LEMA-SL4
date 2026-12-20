import Compatibility.SuspensionTopology

/-! The second orthogonal coordinate supplies the parity. Left multiplication
by a reflection switches the two branches without changing the Haar law. -/
noncomputable section
namespace LEMA.LL.Suspension
open Matrix Thompson Radial Induction MeasureTheory
open scoped Classical
set_option maxHeartbeats 600000

def rotor (q : Rot) : G4 →* G4 where
  toFun g := ⟨q.valᵀ*g.val*q.val,by
    rw [det_mul,det_mul,g.property,mul_one,← det_mul,orthL,det_one]⟩
  map_one' := by
    apply Subtype.ext
    change q.valᵀ*1*q.val = 1
    rw [mul_one,orthL]
  map_mul' g h := by
    apply Subtype.ext
    change q.valᵀ*(g.val*h.val)*q.val = (q.valᵀ*g.val*q.val)*(q.valᵀ*h.val*q.val)
    have aux (X : M) : q.val*(q.valᵀ*X) = X := by rw [← Matrix.mul_assoc,orthR,one_mul]
    simp only [Matrix.mul_assoc,aux]

def mirror : G4 →* G4 where
  toFun g := ⟨(g⁻¹).valᵀ,by rw [det_transpose,(g⁻¹).property]⟩
  map_one' := by
    apply Subtype.ext
    change ((1:G4)⁻¹).valᵀ = (1:M)
    rw [inv_one,Matrix.SpecialLinearGroup.coe_one,transpose_one]
  map_mul' g h := by
    apply Subtype.ext
    change ((g*h)⁻¹).valᵀ = (g⁻¹).valᵀ*(h⁻¹).valᵀ
    rw [_root_.mul_inv_rev,Matrix.SpecialLinearGroup.coe_mul,transpose_mul]

theorem mirrorVal (g : G4) : (mirror g).val = (g⁻¹).valᵀ := rfl
theorem mirrorTwice (g : G4) : mirror (mirror g) = g := by
  apply Subtype.ext
  rw [mirrorVal,← map_inv,mirrorVal,inv_inv,transpose_transpose]

theorem rotorVal (q : Rot) (g : G4) : (rotor q g).val = q.valᵀ*g.val*q.val := rfl

theorem commuteMirror (q : Rot) (g : G4) : mirror (rotor q g) = rotor q (mirror g) := by
  apply Subtype.ext
  rw [mirrorVal,← map_inv,rotorVal,rotorVal,mirrorVal,transpose_mul,transpose_mul,
    transpose_transpose,Matrix.mul_assoc]

theorem composeRotor (r q : Rot) (g : G4) : rotor (r*q) g = rotor q (rotor r g) := by
  apply Subtype.ext
  rw [rotorVal,rotorVal,rotorVal]
  change (r.val*q.val)ᵀ*g.val*(r.val*q.val) = _
  rw [transpose_mul]
  simp only [Matrix.mul_assoc]

def act (q : Angles) : G4 →* G4 :=
  if 0 < q.2.val.det then rotor q.1 else (rotor q.1).comp mirror

theorem angleForm (q : Angles) : angular (act q) := by
  refine ⟨q.1.valᵀ,by rw [transpose_transpose,orthR],by rw [transpose_transpose,orthL],?_⟩
  intro g
  rw [transpose_transpose]
  unfold act
  split
  · exact Or.inl rfl
  · exact Or.inr rfl

def switch : Rot := ⟨J,(Matrix.mem_orthogonalGroup_iff' (Fin 4) ℝ).mpr Jorth⟩

theorem changeSign (q : Angles) (g : G4) :
    act ((1,switch)*q) g = act q (mirror g) := by
  have p := congrArg Matrix.det (orthL q.2)
  rw [det_mul,det_transpose,det_one] at p
  have h : q.2.val.det ≠ 0 := by intro e; rw [e,zero_mul] at p; exact zero_ne_one p
  have v : (((1,switch)*q : Angles).2.val).det = -q.2.val.det := by
    change (J*q.2.val).det = _
    rw [det_mul,Jdet,neg_one_mul]
  have u : ((1,switch)*q : Angles).1 = q.1 := one_mul _
  unfold act
  rw [v,u]
  rcases lt_or_gt_of_ne h with a | a
  · rw [if_pos (neg_pos.mpr a),if_neg a.not_gt,MonoidHom.comp_apply,mirrorTwice]
  · rw [if_neg (not_lt.mpr (neg_nonpos.mpr a.le)),if_pos a]
    rfl

theorem changeBasis (r : Rot) (q : Angles) (g : G4) :
    act ((r,1)*q) g = act q (rotor r g) := by
  have v : ((r,1)*q : Angles).2 = q.2 := one_mul _
  have u : ((r,1)*q : Angles).1 = r*q.1 := rfl
  unfold act
  rw [v,u]
  split
  · exact composeRotor _ _ _
  · rw [MonoidHom.comp_apply,MonoidHom.comp_apply,commuteMirror,composeRotor]

theorem continuousRotor (g : G4) : Continuous (fun q : Angles => rotor q.1 g) := by
  have c : Continuous (fun q : Angles => q.1.val) := continuous_subtype_val.comp continuous_fst
  exact liftContinuous ((c.matrix_transpose.mul (continuous_const (y := g.val))).mul c)

theorem measurableAction (g : G4) : Measurable (fun q : Angles => act q g) := by
  have c : Continuous (fun q : Angles => q.2.val) := continuous_subtype_val.comp continuous_snd
  have v (q : Angles) : act q g =
      if 0 < q.2.val.det then rotor q.1 g else rotor q.1 (mirror g) := by
    unfold act
    split <;> rfl
  simp only [v]
  exact Measurable.ite (isOpen_lt continuous_const c.matrix_det).measurableSet
    (continuousRotor g).measurable (continuousRotor (mirror g)).measurable

theorem compactOrbit (g : G4) : ∃ K : Set G4, IsCompact K ∧ ∀ q, act q g ∈ K := by
  refine ⟨_,(isCompact_range (continuousRotor g)).union
    (isCompact_range (continuousRotor (mirror g))),?_⟩
  intro q
  unfold act
  split
  · exact Or.inl ⟨q,rfl⟩
  · exact Or.inr ⟨q,rfl⟩

end LEMA.LL.Suspension
