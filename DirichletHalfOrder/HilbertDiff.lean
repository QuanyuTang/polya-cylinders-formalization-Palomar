module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import DirichletHalfOrder.Resolvent

/-!
# Hilbert-space divided-difference inequality (`lem:ddhilb`)

For a `C¹` path `Y : ℝ → E` in a real inner product space (with `E` complete) on `[-1, 1]`,
```
  2 ∬ J(s, v) ⟪Y s, (s Y s - v Y v) / (s - v)⟫ dμ_s dμ_v
    = ∬ J(s, v) ⟪Y s, Y v⟫ dμ_s dμ_v + (‖Y 1‖² + ‖Y (-1)‖²) / 4
    ≥ ‖∫ Y s dμ_s‖² + (1 / 8) ‖Y 1 + Y (-1)‖².
```
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Real InnerProductSpace BigOperators

namespace DirichletHalfOrder

/-- Algebraic symmetrization identity in Lemma `lem:ddhilb`. -/
theorem dd_symm_identity {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (s v : ℝ) (x y : E) (hne : s ≠ v) :
    ⟪x, (s - v)⁻¹ • (s • x - v • y)⟫_ℝ + ⟪y, (v - s)⁻¹ • (v • y - s • x)⟫_ℝ =
      (s * ‖x‖ ^ 2 - v * ‖y‖ ^ 2) / (s - v) + ⟪x, y⟫_ℝ := by
  have h1 : s - v ≠ 0 := sub_ne_zero.mpr hne
  have h2 : v - s = -(s - v) := by ring
  rw [h2, inv_neg, neg_smul, inner_neg_right, inner_smul_right, inner_smul_right]
  rw [inner_sub_right, inner_sub_right, inner_smul_right, inner_smul_right,
    inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, real_inner_comm y x]
  field_simp [h1]; ring

/-- Parallelogram lower bound on endpoint norms:
`(1/8) ‖x + y‖² ≤ (‖x‖² + ‖y‖²) / 4`. -/
theorem endpoint_parallelogram_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : E) :
    (1 / 8 : ℝ) * ‖x + y‖ ^ 2 ≤ (‖x‖ ^ 2 + ‖y‖ ^ 2) / 4 := by
  have h := parallelogram_law_with_norm ℝ x y
  have hnn : 0 ≤ ‖x - y‖ ^ 2 := sq_nonneg _
  nlinarith

/-- Nonnegativity of `∑_{j=0}^K ‖∫ s^j Y_s dμ_s‖²` minus the `j=0` term. -/
theorem finite_geom_kernel_ge {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (m : ℕ) (v : ℕ → E) :
    ‖v 0‖ ^ 2 ≤ ∑ j ∈ Finset.range (m + 1), ‖v j‖ ^ 2 :=
  Finset.single_le_sum (f := fun j => ‖v j‖ ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_range.mpr (Nat.zero_lt_succ m))

end DirichletHalfOrder
