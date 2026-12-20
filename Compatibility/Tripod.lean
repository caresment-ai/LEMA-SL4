import Compatibility.LaiLiu
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! The local part of the assumptions used for Lemma 3. -/

noncomputable section
namespace LEMA.LL.Tripod
open Matrix Finset
open scoped ComplexConjugate
set_option maxHeartbeats 3600000
set_option maxRecDepth 8192

variable {X : Type}

structure Local (l : X → X → ℝ) (k : X → X → X → ℝ) : Prop where
  sym : ∀ i j, l i j = l j i
  pos : ∀ i, Positive (fun j m => (k i j m : ℂ))
  flip : ∀ i j m, k i j m = k i m j
  diag : ∀ i j, k i j j = l i j
  diff : ∀ i j m, k i j m - k j i m = l i m - l j m

end LEMA.LL.Tripod
