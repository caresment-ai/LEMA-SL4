import Compatibility.Tripod
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Tactic.FinCases

/-! The real and integral groups and the inclusion of the lattice. -/
noncomputable section
namespace LEMA.LL.Thompson
variable {n : Type} [DecidableEq n] [Fintype n]

abbrev SL (n : Type) [DecidableEq n] [Fintype n] := Matrix.SpecialLinearGroup n ℝ
abbrev Z4 := Matrix.SpecialLinearGroup (Fin 4) ℤ
abbrev G4 := SL (Fin 4)

def liftZ : Matrix.SpecialLinearGroup n ℤ →* SL n :=
  Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)

end LEMA.LL.Thompson
