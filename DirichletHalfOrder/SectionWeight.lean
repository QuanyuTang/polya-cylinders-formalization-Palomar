module

public import DirichletHalfOrder.ScalarSplitProofs
public import DirichletHalfOrder.ScalarLineProofs
public import DirichletHalfOrder.SectionPointwise

/-!
# Unconditional scalar comparison and weight matrix for the section estimate

This module combines:
1. `Fint_ge_Wfun`: the unconditional scalar comparison
   `Wfun (r / a0C) + gammaC * min (r ^ 2) 1 ≤ Fint r` for all `r ≥ 0`,
   wiring `ScalarLineProofs.{Uint_div_sq_le_poly, Tint_div_sq_le_Pstar, Tint_le_out}`
   into `ScalarSplitProofs.{Fint_ge_Wfun_short, Fint_ge_Wfun_long}`.
2. The matrix weight `b = lamW (52 I + M)⁻¹` (`lamW = 199/5`, `betaG = 11/96`,
   `gammaG = 17/20`) satisfying:
   * `K b + b K ⪰ (omegaC² / betaC) Z Zᵀ` (from `M K + K M ⪰ 2 Z Zᵀ + M Z Zᵀ M` and `2 K ⪰ π Z Zᵀ`),
   * `b² ⪯ (2 / 3) I`,
   * `b² q² ⪯ omegaC * M - I + betaG * (q + gammaG * q²)`,
   * `alphaC + gammaG / 2 ≤ omegaC`,
   * `kappaC ≤ 1 - omegaC * betaG`,
   * `betaG * (1 / 4 + gammaG² / 8) ≤ omegaC / 3`.
3. The rational scalar inequalities for `G(r) = 3 r (1 - r) / (1 + 2 r)` on `[0, 1]`.
-/

@[expose] public section

open scoped BigOperators Matrix Real

namespace DirichletHalfOrder

/-! ### 1. Unconditional scalar comparison (`prop:comparison`) -/

/-- Unconditional scalar comparison for `0 ≤ r ≤ 2`. -/
theorem Fint_ge_Wfun_short_uncond {r : ℝ} (hr0 : 0 ≤ r) (hr2 : r ≤ 2) :
    Wfun (r / a0C) + gammaC * r ^ 2 ≤ Fint r :=
  Fint_ge_Wfun_short hr0 hr2
    (fun hr_pos => by
      have h := Uint_div_sq_le_poly (w := r / 2) (by positivity) (by linarith)
      simpa only [show 2 * (r / 2) = r by ring] using h)
    (fun hr_pos => by
      have h := Tint_div_sq_le_Pstar (w := r / 2) (by positivity) (by linarith)
      simpa only [show 2 * (r / 2) = r by ring] using h)

/-- Unconditional scalar comparison for `r ≥ 2`. -/
theorem Fint_ge_Wfun_long_uncond {r : ℝ} (hr : 2 ≤ r) :
    Wfun (r / a0C) + gammaC ≤ Fint r :=
  Fint_ge_Wfun_long hr (by
    have h := Tint_le_out (w := r / 2) (by linarith)
    simpa only [show 2 * (r / 2) = r by ring] using h)

/-- Unified unconditional scalar comparison for all `r ≥ 0`:
`Wfun (r / a0C) + gammaC * min (r ^ 2) 1 ≤ Fint r`. -/
theorem Fint_ge_Wfun {r : ℝ} (hr0 : 0 ≤ r) :
    Wfun (r / a0C) + gammaC * min (r ^ 2) 1 ≤ Fint r := by
  have hγ : 0 ≤ gammaC := by unfold gammaC; norm_num
  by_cases hr2 : r ≤ 2
  · have h := Fint_ge_Wfun_short_uncond hr0 hr2
    have hmin : min (r ^ 2) 1 ≤ r ^ 2 := min_le_left _ _
    nlinarith
  · push Not at hr2
    have h := Fint_ge_Wfun_long_uncond hr2.le
    have hmin : min (r ^ 2) 1 ≤ 1 := min_le_right _ _
    nlinarith

/-! ### 2. Weight matrix constants and scalar inequalities -/

noncomputable def rW : ℝ := 52
noncomputable def lamW : ℝ := 199 / 5
noncomputable def betaG : ℝ := 11 / 96
noncomputable def gammaG : ℝ := 17 / 20
noncomputable def nuW : ℝ := 4 * (omegaC - 1) + 2 * betaG

noncomputable def bW (x : ℝ) : ℝ := lamW / (rW + x)

theorem alphaC_add_half_gammaG_le_omegaC : alphaC + gammaG / 2 ≤ omegaC := by
  unfold alphaC gammaG omegaC
  have hpi : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have h1 : 2 / Real.pi < 2 / 3.1415 := by gcongr
  linarith

theorem kappaC_le_one_sub_omegaC_betaG : kappaC ≤ 1 - omegaC * betaG := by
  unfold kappaC omegaC betaG; norm_num

theorem betaG_quad_le_omegaC_div_three :
    betaG * (1 / 4 + gammaG ^ 2 / 8) ≤ omegaC / 3 := by
  unfold betaG gammaG omegaC; norm_num

theorem bW_sq_le_two_thirds {x : ℝ} (hx : 1 ≤ x) : bW x ^ 2 ≤ 2 / 3 := by
  unfold bW lamW rW
  have hpos : 0 < 52 + x := by linarith
  have hle : 199 / 5 / (52 + x) ≤ 199 / 5 / 53 := by gcongr; linarith
  have hnn : 0 ≤ 199 / 5 / (52 + x) := by positivity
  calc (199 / 5 / (52 + x)) ^ 2 ≤ (199 / 5 / 53) ^ 2 := pow_le_pow_left₀ hnn hle 2
    _ ≤ 2 / 3 := by norm_num

theorem bW_coeff_ge : omegaC ^ 2 / betaC ≤ lamW / (rW ^ 2 / (rW * Real.pi + 2) + 1) := by
  unfold omegaC betaC lamW rW
  have hpi : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have h1 : 52 * 3.1415 + 2 < 52 * Real.pi + 2 := by linarith
  have h2 : (52 : ℝ) ^ 2 / (52 * Real.pi + 2) + 1 ≤ 52 ^ 2 / (52 * 3.1415 + 2) + 1 := by
    gcongr
  have h3 : (199 / 5 : ℝ) / (52 ^ 2 / (52 * 3.1415 + 2) + 1) ≤
      (199 / 5 : ℝ) / (52 ^ 2 / (52 * Real.pi + 2) + 1) := by gcongr
  have h4 : (17 / 16 : ℝ) ^ 2 / (495 / 1000) ≤ (199 / 5 : ℝ) / (52 ^ 2 / (52 * 3.1415 + 2) + 1) := by
    norm_num
  exact h4.trans h3

theorem bW_sq_mul_q_sq_le {x : ℝ} (hx : 1 ≤ x) :
    bW x ^ 2 * (x / 2) ^ 2 ≤
      omegaC * x - 1 + betaG * (x / 2 + gammaG * (x / 2) ^ 2) := by
  have hx_pos : 0 < x := by linarith
  have hrx_pos : 0 < rW + x := by unfold rW; linarith
  have hden_pos : 0 < x ^ 2 * (rW + x) ^ 2 := by positivity
  -- Clear denominators: show `P(x) ≥ 0`.
  have hP : 0 ≤ (betaG * gammaG * x ^ 2 + (4 + nuW) * x - 4) * (rW + x) ^ 2 - lamW ^ 2 * x ^ 2 := by
    unfold nuW betaG gammaG omegaC rW lamW
    by_cases h13 : x ≤ 13
    · set u : ℝ := x - 1
      have hu0 : 0 ≤ u := by linarith only [hx]
      have hu12 : u ≤ 12 := by linarith only [h13]
      have heq : ((11 / 96 : ℝ) * (17 / 20) * x ^ 2 + (4 + (4 * (17 / 16 - 1) + 2 * (11 / 96))) * x - 4) *
          (52 + x) ^ 2 - (199 / 5) ^ 2 * x ^ 2 =
          (187 / 1920) * u ^ 4 + (7199 / 480) * u ^ 3 - (3909307 / 4800) * u ^ 2 +
            (24053243 / 2400) * u + (113677 / 3200) := by
        simp only [u]; ring
      rw [heq]
      have hlin : 0 ≤ u * ((24053243 / 2400 : ℝ) - (3909307 / 4800) * u) :=
        mul_nonneg hu0 (by linarith only [hu12])
      have h3 : 0 ≤ (7199 / 480 : ℝ) * u ^ 3 := mul_nonneg (by norm_num) (pow_nonneg hu0 3)
      have h4 : 0 ≤ (187 / 1920 : ℝ) * u ^ 4 := mul_nonneg (by norm_num) (pow_nonneg hu0 4)
      linarith only [hlin, h3, h4]
    · push Not at h13
      set v : ℝ := x - 20
      have hv_ge : -7 ≤ v := by linarith only [h13]
      have heq : ((11 / 96 : ℝ) * (17 / 20) * x ^ 2 + (4 + (4 * (17 / 16 - 1) + 2 * (11 / 96))) * x - 4) *
          (52 + x) ^ 2 - (199 / 5) ^ 2 * x ^ 2 =
          (187 / 1920) * v ^ 4 + (112 / 5) * v ^ 3 + (150841 / 600) * v ^ 2 -
            (10058 / 5) * v + 12008 := by
        simp only [v]; ring
      rw [heq]
      by_cases hv0 : 0 ≤ v
      · have hq : 0 ≤ (150841 / 600 : ℝ) * v ^ 2 - (10058 / 5) * v + 12008 := by
          have hcomp : (150841 / 600 : ℝ) * v ^ 2 - (10058 / 5) * v + 12008 =
              (150841 / 600 : ℝ) * (v - 4) ^ 2 - (29 / 75) * v + 598918 / 75 := by ring
          have hdiff_nn : 0 ≤ ((150841 / 600 : ℝ) - 250) * (v - 4) ^ 2 :=
            mul_nonneg (by norm_num) (sq_nonneg _)
          have h2 : 0 ≤ (250 : ℝ) * (v - 4 - 29 / 37500) ^ 2 :=
            mul_nonneg (by norm_num) (sq_nonneg _)
          have hlin : (250 : ℝ) * (v - 4) ^ 2 - (29 / 75) * v + 598918 / 75 =
              (250 : ℝ) * (v - 4 - 29 / 37500) ^ 2 +
              (598918 / 75 - 29 * 4 / 75 - 250 * (29 / 37500) ^ 2) := by ring
          rw [hcomp]; linarith only [hdiff_nn, h2, hlin]
        have h3 : 0 ≤ (112 / 5 : ℝ) * v ^ 3 := mul_nonneg (by norm_num) (pow_nonneg hv0 3)
        have h4 : 0 ≤ (187 / 1920 : ℝ) * v ^ 4 := mul_nonneg (by norm_num) (pow_nonneg hv0 4)
        linarith only [hq, h3, h4]
      · push Not at hv0
        have hv_fac : v ^ 3 - (-7 : ℝ) ^ 3 = (v + 7) * ((v - 7 / 2) ^ 2 + 147 / 4) := by ring
        have hv3 : (-7 : ℝ) ^ 3 ≤ v ^ 3 := by
          have : 0 ≤ (v + 7) * ((v - 7 / 2) ^ 2 + 147 / 4) :=
            mul_nonneg (by linarith only [hv_ge]) (by linarith only [sq_nonneg (v - 7 / 2)])
          linarith only [hv_fac, this]
        have hv4 : 0 ≤ v ^ 4 := by
          have : v ^ 4 = (v ^ 2) ^ 2 := by ring
          rw [this]; exact sq_nonneg _
        have hv2 : 0 ≤ (150841 / 600 : ℝ) * v ^ 2 := mul_nonneg (by norm_num) (sq_nonneg v)
        have hv1 : 0 ≤ -(10058 / 5 : ℝ) * v := by linarith only [hv0]
        linarith only [hv3, hv4, hv2, hv1]
  have hrhs_eq : omegaC * x - 1 + betaG * (x / 2 + gammaG * (x / 2) ^ 2) =
      (betaG * gammaG * x ^ 2 + (4 + nuW) * x - 4) / 4 := by
    unfold nuW; ring
  rw [hrhs_eq]
  unfold bW
  have hdiff : (betaG * gammaG * x ^ 2 + (4 + nuW) * x - 4) / 4 -
      (lamW / (rW + x)) ^ 2 * (x / 2) ^ 2 =
      ((betaG * gammaG * x ^ 2 + (4 + nuW) * x - 4) * (rW + x) ^ 2 - lamW ^ 2 * x ^ 2) /
      (4 * (rW + x) ^ 2) := by
    field_simp [hrx_pos.ne']; ring
  have hge0 : 0 ≤ ((betaG * gammaG * x ^ 2 + (4 + nuW) * x - 4) * (rW + x) ^ 2 - lamW ^ 2 * x ^ 2) /
      (4 * (rW + x) ^ 2) := div_nonneg hP (by positivity)
  linarith

/-! ### 3. Matrix weight inequalities (`lem:weight`) -/

noncomputable def bWMat {N : ℕ} {M : Matrix (Fin N) (Fin N) ℝ} (hM : M.IsHermitian) :=
  symMatFun bW M hM

theorem bWMat_sq_le_two_thirds {N : ℕ} {M : Matrix (Fin N) (Fin N) ℝ} (hM : M.IsHermitian)
    (heig : ∀ i, 1 ≤ hM.eigenvalues i) :
    ((2 / 3 : ℝ) • (1 : Matrix (Fin N) (Fin N) ℝ) - bWMat hM * bWMat hM).PosSemidef := by
  unfold bWMat
  rw [symMatFun_mul, show (2 / 3 : ℝ) • (1 : Matrix (Fin N) (Fin N) ℝ) =
    symMatFun (fun _ => 2 / 3) M hM by rw [symMatFun_const], symMatFun_sub]
  refine symMatFun_posSemidef_of_nonneg _ hM fun i => ?_
  have := bW_sq_le_two_thirds (heig i)
  linarith [show bW (hM.eigenvalues i) * bW (hM.eigenvalues i) = bW (hM.eigenvalues i) ^ 2 by ring]

theorem bWMat_sq_q_sq_le {N : ℕ} {M : Matrix (Fin N) (Fin N) ℝ} (hM : M.IsHermitian)
    (heig : ∀ i, 1 ≤ hM.eigenvalues i) :
    let q := (1 / 2 : ℝ) • M
    (omegaC • M - 1 + betaG • (q + gammaG • (q * q)) -
      bWMat hM * bWMat hM * (q * q)).PosSemidef := by
  intro q
  have hM_eq : M = symMatFun id M hM := (symMatFun_id M hM).symm
  have hq_eq : q = symMatFun (fun t => t / 2) M hM := by
    dsimp only [q]; conv_lhs => rw [hM_eq]
    rw [symMatFun_smul]; exact symMatFun_congr hM fun _ => by simp [id]; ring
  have hqq : q * q = symMatFun (fun t => (t / 2) ^ 2) M hM := by
    rw [hq_eq, symMatFun_mul]; exact symMatFun_congr hM fun _ => by ring
  unfold bWMat
  rw [symMatFun_mul, hqq, symMatFun_mul,
    show omegaC • M = symMatFun (fun t => omegaC * t) M hM by
      conv_lhs => rw [hM_eq]; rw [symMatFun_smul]
      exact symMatFun_congr hM fun _ => by simp,
    show (1 : Matrix (Fin N) (Fin N) ℝ) = symMatFun (fun _ => 1) M hM by
      rw [symMatFun_const, one_smul],
    hq_eq, symMatFun_smul gammaG, symMatFun_add, symMatFun_smul betaG,
    symMatFun_sub, symMatFun_add, symMatFun_sub]
  refine symMatFun_posSemidef_of_nonneg _ hM fun i => ?_
  have := bW_sq_mul_q_sq_le (heig i)
  linarith [show bW (hM.eigenvalues i) * bW (hM.eigenvalues i) = bW (hM.eigenvalues i) ^ 2 by ring]

/-- Lower bound `K * b + b * K ⪰ (omegaC² / betaC) * (Z * Zᵀ)` (`lem:weight`). -/
theorem bWMat_Kb_add_bK_ge {N k : ℕ}
    {M K : Matrix (Fin N) (Fin N) ℝ} {Z : Matrix (Fin N) (Fin k) ℝ}
    (hM : M.IsHermitian) (heig : ∀ i, 1 ≤ hM.eigenvalues i)
    (hKM1 : (M * K + K * M - (2 : ℝ) • (Z * Zᵀ) - M * (Z * Zᵀ) * M).PosSemidef)
    (hKM2 : ((2 : ℝ) • K - Real.pi • (Z * Zᵀ)).PosSemidef) :
    (K * bWMat hM + bWMat hM * K - (omegaC ^ 2 / betaC) • (Z * Zᵀ)).PosSemidef := by
  set B : Matrix (Fin N) (Fin N) ℝ := symMatFun (fun t => (rW + t)⁻¹) M hM
  have hb_eq : bWMat hM = lamW • B := by
    unfold bWMat; rw [show B = symMatFun (fun t => (rW + t)⁻¹) M hM from rfl, symMatFun_smul]
    exact symMatFun_congr hM fun _ => by unfold bW; ring
  have hB_sym : B.IsSymm := symMatFun_isSymm _ hM
  have hBM_id : B * (rW • (1 : Matrix (Fin N) (Fin N) ℝ) + M) = 1 := by
    have h1 : rW • (1 : Matrix (Fin N) (Fin N) ℝ) = symMatFun (fun _ => rW) M hM :=
      (symMatFun_const rW hM).symm
    have h2 : M = symMatFun id M hM := (symMatFun_id M hM).symm
    conv_lhs => arg 2; arg 2; rw [h2]
    rw [h1, symMatFun_add, show B = symMatFun (fun t => (rW + t)⁻¹) M hM from rfl, symMatFun_mul]
    have heq : symMatFun (fun t => (rW + t)⁻¹ * (rW + id t)) M hM =
        symMatFun (fun _ => 1) M hM :=
      symMatFun_congr hM fun i => inv_mul_cancel₀ (by unfold rW; linarith [heig i])
    rw [heq, symMatFun_const, one_smul]
  have hMB_comm : M * B = B * M := by
    have h2 : M = symMatFun id M hM := (symMatFun_id M hM).symm
    conv_lhs => rw [h2]
    conv_rhs => rw [h2]
    change symMatFun id M hM * symMatFun (fun t => (rW + t)⁻¹) M hM =
      symMatFun (fun t => (rW + t)⁻¹) M hM * symMatFun id M hM
    rw [symMatFun_mul, symMatFun_mul]
    exact symMatFun_congr hM fun _ => mul_comm _ _
  have hKB_id : K * B + B * K = B * ((2 * rW) • K + M * K + K * M) * B := by
    have hDB : rW • B + B * M = 1 := by
      have := hBM_id; rwa [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one] at this
    have hDB' : rW • B + M * B = 1 := by rwa [hMB_comm]
    calc K * B + B * K
        = 1 * K * B + B * K * 1 := by simp
      _ = (rW • B + B * M) * K * B + B * K * (rW • B + M * B) := by rw [hDB, hDB']
      _ = B * ((2 * rW) • K + M * K + K * M) * B := by
          simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
          ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  set cstar : ℝ := rW * Real.pi + 2
  have hcstar_pos : 0 < cstar := by unfold cstar rW; positivity [Real.pi_pos]
  have hcore : ((2 * rW) • K + M * K + K * M - (cstar • (Z * Zᵀ) + M * (Z * Zᵀ) * M)).PosSemidef := by
    have heq : (2 * rW) • K + M * K + K * M - (cstar • (Z * Zᵀ) + M * (Z * Zᵀ) * M) =
        rW • ((2 : ℝ) • K - Real.pi • (Z * Zᵀ)) +
        (M * K + K * M - (2 : ℝ) • (Z * Zᵀ) - M * (Z * Zᵀ) * M) := by
      ext i j; simp only [cstar, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
    rw [heq]; exact (hKM2.smul (by unfold rW; norm_num)).add hKM1
  have hK_sym : (K * bWMat hM + bWMat hM * K - (omegaC ^ 2 / betaC) • (Z * Zᵀ)).IsHermitian := by
    have hKS : K.IsHermitian := by
      have := hKM2.1
      have hZ : (Real.pi • (Z * Zᵀ)).IsHermitian := by
        simp [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul]
      have h2K : ((2 : ℝ) • K).IsHermitian := by simpa [sub_add_cancel] using this.add hZ
      simpa [smul_smul] using h2K.smul (IsSelfAdjoint.all (1 / 2 : ℝ))
    have hbH : (bWMat hM).IsHermitian := by
      have h := (symMatFun_isSymm bW hM).eq
      change (bWMat hM)ᴴ = bWMat hM
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial, bWMat] using h
    have hZ : ((omegaC ^ 2 / betaC) • (Z * Zᵀ)).IsHermitian := by
      simp [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul]
    rw [Matrix.IsHermitian]
    simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
      hKS.eq, hbH.eq, hZ.eq, add_comm]
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hK_sym, fun v => ?_⟩
  rw [hb_eq, Matrix.mul_smul, Matrix.smul_mul, ← smul_add, hKB_id]
  set w : Fin N → ℝ := B.mulVec v
  set u1 : Fin k → ℝ := Zᵀ.mulVec w
  set u2 : Fin k → ℝ := Zᵀ.mulVec (M.mulVec w)
  have hZv : Zᵀ.mulVec v = rW • u1 + u2 := by
    have hv : v = (rW • (1 : Matrix (Fin N) (Fin N) ℝ) + M).mulVec w := by
      simp only [w, Matrix.mulVec_mulVec]
      have : (rW • (1 : Matrix (Fin N) (Fin N) ℝ) + M) * B = 1 := by
        rw [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, hMB_comm]
        rwa [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one] at hBM_id
      rw [this, Matrix.one_mulVec]
    conv_lhs => rw [hv]
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_add, Matrix.mulVec_smul]
  have hquad_Z : ∀ (X : Matrix (Fin N) (Fin k) ℝ) (x : Fin N → ℝ),
      star x ⬝ᵥ (X * Xᵀ).mulVec x = ∑ j : Fin k, (Xᵀ.mulVec x j) ^ 2 := fun X x => by
    have hpull : star x ⬝ᵥ (X * Xᵀ).mulVec x = (Xᵀ.mulVec x) ⬝ᵥ (Xᵀ.mulVec x) := by
      rw [star_trivial, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    rw [hpull]; simp only [dotProduct, sq]
  have hcs : ∑ j : Fin k, (Zᵀ.mulVec v j) ^ 2 ≤
      (rW ^ 2 / cstar + 1) * (cstar * ∑ j : Fin k, u1 j ^ 2 + ∑ j : Fin k, u2 j ^ 2) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
    calc ∑ j : Fin k, (Zᵀ.mulVec v j) ^ 2
        = ∑ j : Fin k, (rW * u1 j + u2 j) ^ 2 := by
            refine Finset.sum_congr rfl fun j _ => ?_; rw [hZv]; simp [Pi.add_apply, Pi.smul_apply]
      _ ≤ ∑ j : Fin k, (rW ^ 2 / cstar + 1) * (cstar * u1 j ^ 2 + u2 j ^ 2) := by
            refine Finset.sum_le_sum fun j _ => ?_
            have hnn := sq_nonneg (rW * u2 j - cstar * u1 j)
            have hexp : (rW ^ 2 / cstar + 1) * (cstar * u1 j ^ 2 + u2 j ^ 2) -
                (rW * u1 j + u2 j) ^ 2 = (rW * u2 j - cstar * u1 j) ^ 2 / cstar := by
              field_simp [hcstar_pos.ne']; ring
            linarith [div_nonneg hnn hcstar_pos.le]
  have hcore_w : cstar * ∑ j : Fin k, u1 j ^ 2 + ∑ j : Fin k, u2 j ^ 2 ≤
      star w ⬝ᵥ ((2 * rW) • K + M * K + K * M).mulVec w := by
    have h := hcore.dotProduct_mulVec_nonneg w
    rw [Matrix.sub_mulVec, dotProduct_sub] at h
    have hrhs : star w ⬝ᵥ (cstar • (Z * Zᵀ) + M * (Z * Zᵀ) * M).mulVec w =
        cstar * ∑ j : Fin k, u1 j ^ 2 + ∑ j : Fin k, u2 j ^ 2 := by
      rw [Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
        hquad_Z Z w]
      congr 1
      have hM_sym : Mᵀ = M := by
        simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hM.eq
      have hMw : star w ⬝ᵥ (M * (Z * Zᵀ) * M).mulVec w =
          star (M.mulVec w) ⬝ᵥ (Z * Zᵀ).mulVec (M.mulVec w) := by
        rw [star_trivial, star_trivial, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hM_sym]
      rw [hMw, hquad_Z Z (M.mulVec w)]
    linarith
  have hB_pull : star v ⬝ᵥ (B * ((2 * rW) • K + M * K + K * M) * B).mulVec v =
      star w ⬝ᵥ ((2 * rW) • K + M * K + K * M).mulVec w := by
    rw [star_trivial, star_trivial, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hB_sym.eq]
  rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, hB_pull, hquad_Z Z v]
  have hden_pos : 0 < rW ^ 2 / cstar + 1 := by positivity
  have hlam : (omegaC ^ 2 / betaC) * (rW ^ 2 / cstar + 1) ≤ lamW :=
    (le_div_iff₀ hden_pos).mp bW_coeff_ge
  have h1 : (omegaC ^ 2 / betaC) * ∑ j : Fin k, (Zᵀ.mulVec v j) ^ 2 ≤
      lamW * (cstar * ∑ j : Fin k, u1 j ^ 2 + ∑ j : Fin k, u2 j ^ 2) := by
    calc (omegaC ^ 2 / betaC) * ∑ j : Fin k, (Zᵀ.mulVec v j) ^ 2
        ≤ (omegaC ^ 2 / betaC) *
            ((rW ^ 2 / cstar + 1) * (cstar * ∑ j : Fin k, u1 j ^ 2 + ∑ j : Fin k, u2 j ^ 2)) :=
          mul_le_mul_of_nonneg_left hcs (by unfold omegaC betaC; positivity)
      _ = ((omegaC ^ 2 / betaC) * (rW ^ 2 / cstar + 1)) *
            (cstar * ∑ j : Fin k, u1 j ^ 2 + ∑ j : Fin k, u2 j ^ 2) := by ring
      _ ≤ lamW * (cstar * ∑ j : Fin k, u1 j ^ 2 + ∑ j : Fin k, u2 j ^ 2) :=
          mul_le_mul_of_nonneg_right hlam (by positivity)
  have h2 := mul_le_mul_of_nonneg_left hcore_w (by unfold lamW; norm_num : 0 ≤ lamW)
  linarith only [h1, h2]

/-! ### 4. Scalar inequalities for `G = 3 R (I - R) (I + 2 R)⁻¹` -/

noncomputable def gFun (r : ℝ) : ℝ := 3 * r * (1 - r) / (1 + 2 * r)

theorem gFun_nonneg {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) : 0 ≤ gFun r := by
  unfold gFun; exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)

theorem gFun_le_three_mul {r : ℝ} (hr0 : 0 ≤ r) (_hr1 : r ≤ 1) : gFun r ≤ 3 * r := by
  unfold gFun
  rw [div_le_iff₀ (by linarith)]
  nlinarith

theorem gFun_le_one_sub {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) : gFun r ≤ 1 - r := by
  unfold gFun
  rw [div_le_iff₀ (by linarith)]
  nlinarith

theorem gFun_comm_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    r * gFun r + gFun r ^ 2 / 3 ≤ r * (1 - r) := by
  have hg_nn : 0 ≤ gFun r := gFun_nonneg hr0 hr1
  have hg_le : gFun r ≤ 1 - r := gFun_le_one_sub hr0 hr1
  have h1 : gFun r ^ 2 / 3 ≤ (1 - r) * gFun r / 3 := by nlinarith
  have h2 : r * gFun r + (1 - r) * gFun r / 3 = r * (1 - r) := by
    unfold gFun; field_simp [show 1 + 2 * r ≠ 0 by linarith]; ring
  linarith

end DirichletHalfOrder
