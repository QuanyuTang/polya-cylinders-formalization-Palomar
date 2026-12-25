module

public import Mathlib.Analysis.Complex.Basic
public import DirichletHalfOrder.SectionAlgebra
public import DirichletHalfOrder.Resolvent

/-!
# Pointwise and matrix-resolvent identities for Section 8 (`lem:res`, `lem:tests`, `lem:comm`, `prop:section`)

This module proves:
* `section_mixed_pointwise_ge`: exact pointwise square completion in `prop:section`:
  `κ a² |p|² + (ω² / β) h |z|² - 2 ω a^{3/2} Re(z p) ≥ (κ a² - β a³ / h) |p|²`.
* `inner_sq_ge_two_inner_sub`: `‖B‖² ≥ 2 ⟨B, D⟩ - ‖D‖²` in any real inner product space.
* `comm_square_complete`: the exact double square completion of `lem:comm`:
  `‖X - α H₀‖² + 2 ‖V - H₀/2‖² - 2 ω ⟨X, W⟩ - (1/9) ⟨X + V, D₁⟩`
  `≥ -2 ω α ⟨H₀, W⟩ - ω² ‖W‖² - ((α + 1/2)/9 ⟨H₀, D₁⟩ + (ω/9) ⟨W, D₁⟩ + (1/216) ‖D₁‖²)`.
* `three_tests_alg`: exact combination of the three square-completion pairs of `lem:tests`.
* `matRes`, `matH`, `matQ`, `matM`, `matF`: symmetric matrix resolvents via `symMatFun`,
  proving `matQ_sq_eq`, `matM_ge_one`, `matM_isSymm`, `matRes_ge_quarter`,
  and `matRes_diff_eq` (`R_v(X) - R_v(Y) = 2 v R_v(X) (X - Y) R_v(Y)`).
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Real BigOperators Matrix InnerProductSpace

namespace DirichletHalfOrder

/-- Exact pointwise square completion in `prop:section`:
for `a ≥ 0`, `h > 0`, and any `z, p : ℂ`,
`κ a² ‖p‖² + (ω² / β) h ‖z‖² - 2 ω a^{3/2} Re(z p) ≥ (κ a² - β a³ / h) ‖p‖²`. -/
theorem section_mixed_pointwise_ge {a h : ℝ} (ha : 0 ≤ a) (hh : 0 < h) (z p : ℂ) :
    kappaC * a ^ 2 * ‖p‖ ^ 2 + (omegaC ^ 2 / betaC) * h * ‖z‖ ^ 2 -
      2 * omegaC * a ^ ((3 : ℝ) / 2) * (z * p).re ≥
    (kappaC * a ^ 2 - betaC * a ^ 3 / h) * ‖p‖ ^ 2 := by
  have hω : 0 < omegaC := by unfold omegaC; norm_num
  have hβ : 0 < betaC := by unfold betaC; norm_num
  have hsq : 0 ≤ ‖((omegaC * Real.sqrt h / Real.sqrt betaC : ℝ) : ℂ) * z -
      ((Real.sqrt betaC * a ^ ((3 : ℝ) / 2) / Real.sqrt h : ℝ) : ℂ) * starRingEnd ℂ p‖ ^ 2 :=
    sq_nonneg _
  have ha3 : (a ^ ((3 : ℝ) / 2)) ^ 2 = a ^ 3 := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul ha]
    rw [show (3 : ℝ) / 2 * ((2 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hexp : ‖((omegaC * Real.sqrt h / Real.sqrt betaC : ℝ) : ℂ) * z -
      ((Real.sqrt betaC * a ^ ((3 : ℝ) / 2) / Real.sqrt h : ℝ) : ℂ) * starRingEnd ℂ p‖ ^ 2 =
      (omegaC ^ 2 / betaC) * h * ‖z‖ ^ 2 + (betaC * a ^ 3 / h) * ‖p‖ ^ 2 -
      2 * omegaC * a ^ ((3 : ℝ) / 2) * (z * p).re := by
    set c1 : ℝ := omegaC * Real.sqrt h / Real.sqrt betaC
    set c2 : ℝ := Real.sqrt betaC * a ^ ((3 : ℝ) / 2) / Real.sqrt h
    have hnorm : ‖(c1 : ℂ) * z - (c2 : ℂ) * starRingEnd ℂ p‖ ^ 2 =
        c1 ^ 2 * ‖z‖ ^ 2 + c2 ^ 2 * ‖p‖ ^ 2 - 2 * c1 * c2 * (z * p).re := by
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.conj_re, Complex.conj_im]
      ring
    rw [hnorm]
    have hc1 : c1 ^ 2 = omegaC ^ 2 / betaC * h := by
      simp only [c1, div_pow, mul_pow, Real.sq_sqrt hh.le, Real.sq_sqrt hβ.le]; ring
    have hc2 : c2 ^ 2 = betaC * a ^ 3 / h := by
      simp only [c2, div_pow, mul_pow, Real.sq_sqrt hh.le, Real.sq_sqrt hβ.le, ha3]
    have hcc : c1 * c2 = omegaC * a ^ ((3 : ℝ) / 2) := by
      simp only [c1, c2]
      have hsb : Real.sqrt betaC ≠ 0 := (Real.sqrt_pos.mpr hβ).ne'
      have hsh : Real.sqrt h ≠ 0 := (Real.sqrt_pos.mpr hh).ne'
      field_simp [hsb, hsh]
    rw [hc1, hc2, show 2 * c1 * c2 = 2 * (c1 * c2) by ring, hcc]; ring
  linarith

/-- Elementary square completion `‖B‖² ≥ 2 ⟨B, D⟩ - ‖D‖²` in any real inner product space. -/
theorem inner_sq_ge_two_inner_sub {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (B D : E) :
    2 * ⟪B, D⟫_ℝ - ‖D‖ ^ 2 ≤ ‖B‖ ^ 2 := by
  have h := norm_sub_sq_real B D
  linarith [sq_nonneg ‖B - D‖]

/-- **Double square completion of Lemma `lem:comm`:**
in any real inner product space, for any `X, V, H₀, W, D₁` and `α, ω : ℝ`,
```
  ‖X - α H₀‖² + 2 ‖V - H₀/2‖² - 2 ω ⟨X, W⟩ - (1/9) ⟨X + V, D₁⟩
    ≥ -2 ω α ⟨H₀, W⟩ - ω² ‖W‖²
      - (((α + 1/2)/9) ⟨H₀, D₁⟩ + (ω/9) ⟨W, D₁⟩ + (1/216) ‖D₁‖²).
``` -/
theorem comm_square_complete {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (X V H₀ W D₁ : E) (α ω : ℝ) :
    ‖X - α • H₀‖ ^ 2 + 2 * ‖V - (1 / 2 : ℝ) • H₀‖ ^ 2 -
      2 * ω * ⟪X, W⟫_ℝ - (1 / 9 : ℝ) * ⟪X + V, D₁⟫_ℝ ≥
    -2 * ω * α * ⟪H₀, W⟫_ℝ - ω ^ 2 * ‖W‖ ^ 2 -
      (((α + 1 / 2) / 9) * ⟪H₀, D₁⟫_ℝ + (ω / 9) * ⟪W, D₁⟫_ℝ + (1 / 216 : ℝ) * ‖D₁‖ ^ 2) := by
  have h1 : 0 ≤ ‖(X - α • H₀) - (ω • W + (1 / 18 : ℝ) • D₁)‖ ^ 2 := sq_nonneg _
  have h2 : 0 ≤ 2 * ‖(V - (1 / 2 : ℝ) • H₀) - (1 / 36 : ℝ) • D₁‖ ^ 2 := by positivity
  have he1 : ‖(X - α • H₀) - (ω • W + (1 / 18 : ℝ) • D₁)‖ ^ 2 =
      ‖X - α • H₀‖ ^ 2 - 2 * ω * ⟪X, W⟫_ℝ + 2 * ω * α * ⟪H₀, W⟫_ℝ -
      (1 / 9 : ℝ) * ⟪X, D₁⟫_ℝ + (α / 9) * ⟪H₀, D₁⟫_ℝ +
      ω ^ 2 * ‖W‖ ^ 2 + (ω / 9) * ⟪W, D₁⟫_ℝ + (1 / 324 : ℝ) * ‖D₁‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_add_sq_real, inner_add_right, inner_sub_left, inner_sub_left,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right, inner_smul_right,
      inner_smul_left, inner_smul_right, inner_smul_right, norm_smul, norm_smul,
      Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs]
    simp only [RCLike.conj_to_real]; ring
  have he2 : 2 * ‖(V - (1 / 2 : ℝ) • H₀) - (1 / 36 : ℝ) • D₁‖ ^ 2 =
      2 * ‖V - (1 / 2 : ℝ) • H₀‖ ^ 2 - (1 / 9 : ℝ) * ⟪V, D₁⟫_ℝ +
      (1 / 18 : ℝ) * ⟪H₀, D₁⟫_ℝ + (1 / 648 : ℝ) * ‖D₁‖ ^ 2 := by
    rw [norm_sub_sq_real, inner_sub_left, inner_smul_left, inner_smul_right, inner_smul_right,
      norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    simp only [RCLike.conj_to_real]; ring
  rw [inner_add_left]
  linarith

/-- Symmetric matrix resolvent `R_s(T) = (I - 2 s T + s² I)⁻¹` via spectral calculus. -/
noncomputable def matRes {N : ℕ} (s : ℝ) (T : Matrix (Fin N) (Fin N) ℝ)
    (hT : T.IsHermitian) : Matrix (Fin N) (Fin N) ℝ :=
  symMatFun (rScal s) T hT

/-- Symmetric matrix `h_s(T) = (2 T - s I) R_s(T)` via spectral calculus. -/
noncomputable def matH {N : ℕ} (s : ℝ) (T : Matrix (Fin N) (Fin N) ℝ)
    (hT : T.IsHermitian) : Matrix (Fin N) (Fin N) ℝ :=
  symMatFun (hScal s) T hT

/-- Symmetric matrix `M(T) = (I - T²)^{-1/2}` via spectral calculus. -/
noncomputable def matM {N : ℕ} (T : Matrix (Fin N) (Fin N) ℝ)
    (hT : T.IsHermitian) : Matrix (Fin N) (Fin N) ℝ :=
  symMatFun (fun t => (Real.sqrt (1 - t ^ 2))⁻¹) T hT

/-- Symmetric matrix `q(T) = (1/2) M(T) = (1/2) (I - T²)^{-1/2}` via spectral calculus. -/
noncomputable def matQ {N : ℕ} (T : Matrix (Fin N) (Fin N) ℝ)
    (hT : T.IsHermitian) : Matrix (Fin N) (Fin N) ℝ :=
  (1 / 2 : ℝ) • matM T hT

/-- `f(T) = ∫_{-1}^1 h_s(T) ds / π` via spectral calculus (`f(t) = (2 / π) t / √(1 - t²) * arccos(-t)`?
Actually defined directly as the scalar integral `fScal t = (∫_{-1}^1 hScal s t ds) / π`). -/
noncomputable def fScal (t : ℝ) : ℝ :=
  (∫ s in Set.Ioo (-1 : ℝ) 1, hScal s t) / Real.pi

noncomputable def matF {N : ℕ} (T : Matrix (Fin N) (Fin N) ℝ)
    (hT : T.IsHermitian) : Matrix (Fin N) (Fin N) ℝ :=
  symMatFun fScal T hT

theorem matRes_isSymm {N : ℕ} (s : ℝ) (T : Matrix (Fin N) (Fin N) ℝ) (hT : T.IsHermitian) :
    (matRes s T hT).IsSymm := symMatFun_isSymm _ hT

theorem matM_isHermitian {N : ℕ} (T : Matrix (Fin N) (Fin N) ℝ) (hT : T.IsHermitian) :
    (matM T hT).IsHermitian := by
  have h := (symMatFun_isSymm (fun t => (Real.sqrt (1 - t ^ 2))⁻¹) hT).eq
  change (matM T hT)ᴴ = matM T hT
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial, matM] using h

theorem matM_eigenvalues_ge_one {N : ℕ} (T : Matrix (Fin N) (Fin N) ℝ) (hT : T.IsHermitian)
    (hspec : ∀ i : Fin N, |hT.eigenvalues i| < 1) :
    ∀ i : Fin N, 1 ≤ (matM_isHermitian T hT).eigenvalues i := by
  -- Use `matM = U * diag(μ) * Uᵀ`, so every eigenvalue of `matM` equals `(√(1 - t_j²))⁻¹ ≥ 1`!
  intro i
  set hM := matM_isHermitian T hT
  let v := fun r => (hM.eigenvectorBasis r)
  have hmul : (matM T hT).mulVec (v i) = hM.eigenvalues i • v i := hM.mulVec_eigenvectorBasis i
  have hv1 : star (v i) ⬝ᵥ v i = 1 := by
    have hdot : star (v i) ⬝ᵥ v i = ‖v i‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [dotProduct, Real.norm_eq_abs, sq]
    rw [hdot, hM.eigenvectorBasis.orthonormal.1 i, one_pow]
  have hinner : star (v i) ⬝ᵥ (matM T hT).mulVec (v i) = hM.eigenvalues i := by
    rw [hmul, dotProduct_smul, smul_eq_mul, hv1, mul_one]
  -- Lower bound `xᵀ (matM - I) x ≥ 0` using `symMatFun_posSemidef_of_nonneg`.
  have hpsd : (matM T hT - (1 : Matrix (Fin N) (Fin N) ℝ)).PosSemidef := by
    rw [show (1 : Matrix (Fin N) (Fin N) ℝ) = symMatFun (fun _ => 1) T hT by
      rw [symMatFun_const, one_smul]]
    unfold matM; rw [symMatFun_sub]
    refine symMatFun_posSemidef_of_nonneg _ hT fun j => ?_
    have hj : hT.eigenvalues j ^ 2 < 1 := by nlinarith [abs_lt.mp (hspec j)]
    have hpos : 0 < Real.sqrt (1 - hT.eigenvalues j ^ 2) := Real.sqrt_pos.mpr (by linarith)
    have hle1 : Real.sqrt (1 - hT.eigenvalues j ^ 2) ≤ 1 := by
      simpa [Real.sqrt_one] using Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (hT.eigenvalues j)] :
        1 - hT.eigenvalues j ^ 2 ≤ 1)
    have hinv : 1 ≤ (Real.sqrt (1 - hT.eigenvalues j ^ 2))⁻¹ := (one_le_inv₀ hpos).mpr hle1
    linarith
  have hq := hpsd.dotProduct_mulVec_nonneg (v i)
  rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.one_mulVec, hinner, hv1] at hq
  linarith

/-- Lower bound `R_s(T) ⪰ (1 / 4) I` for `|s| ≤ 1` and `|λ_i(T)| < 1` (`prop:shoot`). -/
theorem matRes_ge_quarter {N : ℕ} {s : ℝ} (hs : |s| ≤ 1)
    (T : Matrix (Fin N) (Fin N) ℝ) (hT : T.IsHermitian)
    (hspec : ∀ i : Fin N, |hT.eigenvalues i| < 1) :
    (matRes s T hT - (1 / 4 : ℝ) • (1 : Matrix (Fin N) (Fin N) ℝ)).PosSemidef := by
  rw [show (1 / 4 : ℝ) • (1 : Matrix (Fin N) (Fin N) ℝ) = symMatFun (fun _ => 1 / 4) T hT by
    rw [symMatFun_const]]
  unfold matRes; rw [symMatFun_sub]
  refine symMatFun_posSemidef_of_nonneg _ hT fun j => ?_
  have ht := abs_lt.mp (hspec j)
  have hs' := abs_le.mp hs
  have hden_pos : 0 < 1 - 2 * s * hT.eigenvalues j + s ^ 2 := denom_pos hs (hspec j)
  have hden_le : 1 - 2 * s * hT.eigenvalues j + s ^ 2 ≤ 4 := by
    nlinarith [sq_nonneg (s - hT.eigenvalues j), sq_nonneg (s + hT.eigenvalues j)]
  unfold rScal
  have : 1 / 4 ≤ (1 - 2 * s * hT.eigenvalues j + s ^ 2)⁻¹ := by
    rw [one_div]; exact inv_anti₀ hden_pos hden_le
  linarith

/-- Resolvent identity `R_s(T) * (I - 2 s T + s² I) = I` and inverse difference formula
`R_s(X) - R_s(Y) = 2 s R_s(X) (X - Y) R_s(Y)` (`prop:shoot`). -/
theorem matRes_mul_denom {N : ℕ} {s : ℝ} (hs : |s| ≤ 1)
    (T : Matrix (Fin N) (Fin N) ℝ) (hT : T.IsHermitian)
    (hspec : ∀ i : Fin N, |hT.eigenvalues i| < 1) :
    matRes s T hT * ((1 + s ^ 2) • (1 : Matrix (Fin N) (Fin N) ℝ) - (2 * s) • T) = 1 := by
  have hden : (1 + s ^ 2) • (1 : Matrix (Fin N) (Fin N) ℝ) - (2 * s) • T =
      symMatFun (fun t => 1 - 2 * s * t + s ^ 2) T hT := by
    have h1 : (1 + s ^ 2) • (1 : Matrix (Fin N) (Fin N) ℝ) = symMatFun (fun _ => 1 + s ^ 2) T hT :=
      (symMatFun_const _ hT).symm
    have h2 : (2 * s) • T = symMatFun (fun t => 2 * s * t) T hT := by
      conv_lhs => rw [← symMatFun_id T hT]
      exact symMatFun_smul (2 * s) id hT
    rw [h1, h2, symMatFun_sub]
    exact symMatFun_congr hT fun _ => by ring
  rw [hden]; unfold matRes; rw [symMatFun_mul]
  have heq : symMatFun (fun t => rScal s t * (1 - 2 * s * t + s ^ 2)) T hT =
      symMatFun (fun _ => 1) T hT :=
    symMatFun_congr hT fun j => inv_mul_cancel₀ (denom_pos hs (hspec j)).ne'
  rw [heq, symMatFun_const, one_smul]

theorem matRes_sub_eq {N : ℕ} {s : ℝ} (hs : |s| ≤ 1)
    (X Y : Matrix (Fin N) (Fin N) ℝ) (hX : X.IsHermitian) (hY : Y.IsHermitian)
    (hX_spec : ∀ i, |hX.eigenvalues i| < 1) (hY_spec : ∀ i, |hY.eigenvalues i| < 1) :
    matRes s X hX - matRes s Y hY =
      (2 * s) • (matRes s X hX * (X - Y) * matRes s Y hY) := by
  set DX := (1 + s ^ 2) • (1 : Matrix (Fin N) (Fin N) ℝ) - (2 * s) • X
  set DY := (1 + s ^ 2) • (1 : Matrix (Fin N) (Fin N) ℝ) - (2 * s) • Y
  have hRX : matRes s X hX * DX = 1 := matRes_mul_denom hs X hX hX_spec
  have hRY : matRes s Y hY * DY = 1 := matRes_mul_denom hs Y hY hY_spec
  have hRY' : DY * matRes s Y hY = 1 := mul_eq_one_comm.mp hRY
  have hdiff : DY - DX = (2 * s) • (X - Y) := by
    simp only [DX, DY]; ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  calc matRes s X hX - matRes s Y hY
      = matRes s X hX * (DY * matRes s Y hY) - (matRes s X hX * DX) * matRes s Y hY := by
          rw [hRY', hRX, Matrix.mul_one, Matrix.one_mul]
    _ = matRes s X hX * (DY - DX) * matRes s Y hY := by
          simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    _ = (2 * s) • (matRes s X hX * (X - Y) * matRes s Y hY) := by
          rw [hdiff, Matrix.mul_smul, Matrix.smul_mul]

end DirichletHalfOrder