module

public import Mathlib.Analysis.Real.Sqrt
public import DirichletHalfOrder.ScalarLine

/-!
# Scalar inequalities for auxiliary matrix functions (`lem:aux`)

This module proves the exact 1D eigenvalue inequalities underlying Lemma `lem:aux`:
* `D_* = 155/4`, `b_*(t) = 30 / (D_* + t)`, `e(t) = √(1 - b_*(t)²)`,
  `d_*(t) = min(√(1 + 2/t) / 3, b_*(t) / e(t))`, `J_*(t) = (t/2) (1 - e(t) d_*(t) / b_*(t))`.
* For every `t ≥ 1`: `1 + J_*(t)² ≤ ω t`.
* Weighted Cauchy–Schwarz coefficient: `30 / (D_*² / (3.1415 D_* + 2) + 1) > ω² / β`.
-/

@[expose] public section

open scoped Real

namespace DirichletHalfOrder

noncomputable def DstarC : ℝ := 155 / 4
noncomputable def bStar (t : ℝ) : ℝ := 30 / (DstarC + t)
noncomputable def eStar (t : ℝ) : ℝ := Real.sqrt (1 - bStar t ^ 2)
noncomputable def dStar (t : ℝ) : ℝ := min (Real.sqrt (1 + 2 / t) / 3) (bStar t / eStar t)
noncomputable def JStar (t : ℝ) : ℝ := (t / 2) * (1 - eStar t * dStar t / bStar t)

theorem bStar_pos {t : ℝ} (ht : 1 ≤ t) : 0 < bStar t := by
  unfold bStar DstarC; positivity

theorem bStar_lt_one {t : ℝ} (ht : 1 ≤ t) : bStar t < 1 := by
  unfold bStar DstarC; rw [div_lt_one (by linarith)]; linarith

theorem eStar_pos {t : ℝ} (ht : 1 ≤ t) : 0 < eStar t := by
  unfold eStar
  have h1 := bStar_pos ht
  have h2 := bStar_lt_one ht
  exact Real.sqrt_pos.mpr (by nlinarith)

theorem eStar_sq_add_bStar_sq {t : ℝ} (ht : 1 ≤ t) : eStar t ^ 2 + bStar t ^ 2 = 1 := by
  unfold eStar
  have h1 := bStar_pos ht
  have h2 := bStar_lt_one ht
  rw [Real.sq_sqrt (by nlinarith)]; ring

theorem bStar_mul_JStar_eq {t : ℝ} (ht : 1 ≤ t) :
    bStar t * (t / 2 - JStar t) = eStar t * dStar t * (t / 2) := by
  unfold JStar
  have hb := (bStar_pos ht).ne'
  field_simp [hb]
  ring

theorem dStar_sq_bound {t : ℝ} (ht : 1 ≤ t) :
    9 * dStar t ^ 2 * (t / 2) ^ 2 ≤ (t / 2) ^ 2 + t / 2 := by
  have hd_nn : 0 ≤ dStar t := le_min (by positivity) (div_nonneg (bStar_pos ht).le (eStar_pos ht).le)
  have hd_le : dStar t ≤ Real.sqrt (1 + 2 / t) / 3 := min_le_left _ _
  have hsq : 9 * dStar t ^ 2 ≤ 1 + 2 / t := by
    have := pow_le_pow_left₀ hd_nn hd_le 2
    rw [div_pow, Real.sq_sqrt (by positivity)] at this
    linarith
  have ht_pos : 0 < t := by linarith
  have hmul := mul_le_mul_of_nonneg_right hsq (sq_nonneg (t / 2))
  calc 9 * dStar t ^ 2 * (t / 2) ^ 2
      ≤ (1 + 2 / t) * (t / 2) ^ 2 := hmul
    _ = (t / 2) ^ 2 + t / 2 := by field_simp [ht_pos.ne']

/-- Key scalar bound of Lemma `lem:aux`: `1 + J_*(t)² ≤ ω t` for all `t ≥ 1`. -/
theorem one_add_JStar_sq_le {t : ℝ} (ht : 1 ≤ t) :
    1 + JStar t ^ 2 ≤ omegaC * t := by
  set u := t - 1
  have hu : 0 ≤ u := by linarith
  set j := (60 - t) / 90
  have hJ_eq : 2 * JStar t = max (t - Real.sqrt (t * (t + 2) * ((t + DstarC) ^ 2 - 900)) / 90) 0 := by
    unfold JStar dStar eStar bStar
    have hD : 0 < DstarC + t := by unfold DstarC; linarith
    have he_pos : 0 < Real.sqrt (1 - (30 / (DstarC + t)) ^ 2) := by
      have h1 : 30 / (DstarC + t) < 1 := (div_lt_one hD).mpr (by unfold DstarC; linarith)
      have h2 : 0 < 30 / (DstarC + t) := by positivity
      exact Real.sqrt_pos.mpr (by nlinarith)
    have hprod_eq : t * (Real.sqrt (1 - (30 / (DstarC + t)) ^ 2) *
        (Real.sqrt (1 + 2 / t) / 3) / (30 / (DstarC + t))) =
        Real.sqrt (t * (t + 2) * ((t + DstarC) ^ 2 - 900)) / 90 := by
      have ht_pos : 0 < t := by linarith
      have h1 : 1 - (30 / (DstarC + t)) ^ 2 = ((t + DstarC) ^ 2 - 900) / (t + DstarC) ^ 2 := by
        have hne : t + DstarC ≠ 0 := by linarith
        rw [show DstarC + t = t + DstarC by ring]; field_simp [hne]; ring
      have h2 : 1 + 2 / t = (t + 2) / t := by field_simp [ht_pos.ne']
      rw [h1, h2, Real.sqrt_div (by unfold DstarC; nlinarith),
        Real.sqrt_sq (by linarith : 0 ≤ t + DstarC),
        Real.sqrt_div (by linarith), Real.sqrt_mul (by nlinarith : 0 ≤ t * (t + 2)),
        Real.sqrt_mul ht_pos.le]
      have hst : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht_pos.le
      have hst_ne : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht_pos).ne'
      have hD_eq : DstarC + t = t + DstarC := by ring
      rw [hD_eq]
      field_simp [show t + DstarC ≠ 0 by linarith, hst_ne]
      rw [Real.sq_sqrt ht_pos.le]; ring
    by_cases hmin : Real.sqrt (1 + 2 / t) / 3 ≤
        (30 / (DstarC + t)) / Real.sqrt (1 - (30 / (DstarC + t)) ^ 2)
    · rw [min_eq_left hmin]
      have hge0 : 0 ≤ t - Real.sqrt (t * (t + 2) * ((t + DstarC) ^ 2 - 900)) / 90 := by
        rw [← hprod_eq]
        have hle : Real.sqrt (1 - (30 / (DstarC + t)) ^ 2) * (Real.sqrt (1 + 2 / t) / 3) ≤
            30 / (DstarC + t) := by
          have := (le_div_iff₀ he_pos).mp hmin; linarith
        have hdiv : Real.sqrt (1 - (30 / (DstarC + t)) ^ 2) * (Real.sqrt (1 + 2 / t) / 3) /
            (30 / (DstarC + t)) ≤ 1 := (div_le_one (by positivity)).mpr hle
        nlinarith
      rw [max_eq_left hge0, ← hprod_eq]; ring
    · push Not at hmin
      rw [min_eq_right hmin.le]
      have hle0 : t - Real.sqrt (t * (t + 2) * ((t + DstarC) ^ 2 - 900)) / 90 ≤ 0 := by
        rw [← hprod_eq]
        have hge : 30 / (DstarC + t) ≤ Real.sqrt (1 - (30 / (DstarC + t)) ^ 2) *
            (Real.sqrt (1 + 2 / t) / 3) := by
          have := (div_lt_iff₀ he_pos).mp hmin; linarith
        have hdiv : 1 ≤ Real.sqrt (1 - (30 / (DstarC + t)) ^ 2) * (Real.sqrt (1 + 2 / t) / 3) /
            (30 / (DstarC + t)) := (one_le_div (by positivity)).mpr hge
        nlinarith
      rw [max_eq_right hle0]
      have hb_ne : 30 / (DstarC + t) ≠ 0 := by positivity
      have he_ne : Real.sqrt (1 - (30 / (DstarC + t)) ^ 2) ≠ 0 := he_pos.ne'
      rw [show Real.sqrt (1 - (30 / (DstarC + t)) ^ 2) *
            (30 / (DstarC + t) / Real.sqrt (1 - (30 / (DstarC + t)) ^ 2)) /
            (30 / (DstarC + t)) = 1 by
        rw [mul_div_cancel₀ _ he_ne, div_self hb_ne]]
      ring
  have hpoly_pos : 0 < t * (t + 2) * ((t + DstarC) ^ 2 - 900) - (t ^ 2 + 29 * t + 15) ^ 2 := by
    have hfac : 16 * (t * (t + 2) * ((t + DstarC) ^ 2 - 900) - (t ^ 2 + 29 * t + 15) ^ 2) =
        u * (344 * u ^ 2 - 799 * u + 2700) + 243 := by
      simp only [u, DstarC]; ring
    have hquad : 0 < 344 * u ^ 2 - 799 * u + 2700 := by nlinarith [sq_nonneg (344 * u - 399.5)]
    linarith [mul_nonneg hu hquad.le]
  have h2J_le : 2 * JStar t ≤ max (1 / 2 + u * j) 0 := by
    rw [hJ_eq]
    refine max_le_max_right 0 ?_
    have hsq_lt : (t ^ 2 + 29 * t + 15) < Real.sqrt (t * (t + 2) * ((t + DstarC) ^ 2 - 900)) :=
      (Real.lt_sqrt (by nlinarith)).mpr (by linarith)
    have hsub : t - (t ^ 2 + 29 * t + 15) / 90 = 1 / 2 + u * j := by
      simp only [u, j]; ring
    linarith
  have hJ_nn : 0 ≤ JStar t := by
    have h1 : 0 ≤ 2 * JStar t := by rw [hJ_eq]; exact le_max_right _ _
    linarith
  by_cases hj : j ≤ 0
  · have h2J : 2 * JStar t ≤ 1 / 2 := h2J_le.trans (max_le (by nlinarith) (by norm_num))
    unfold omegaC; nlinarith
  · push Not at hj
    have ht_lt : t < 60 := by simp only [j] at hj; linarith
    have h1 : j - j ^ 2 ≤ 1 / 4 := by nlinarith [sq_nonneg (j - 1 / 2)]
    have hcub : t * (60 - t) ^ 2 ≤ 32000 := by
      have : 32000 - t * (60 - t) ^ 2 = (t - 20) ^ 2 * (80 - t) := by ring
      nlinarith [sq_nonneg (t - 20)]
    have h2 : j + u * j ^ 2 ≤ 17 / 4 := by
      have hterm : t * j ^ 2 ≤ 32000 / 8100 := by
        simp only [j]; nlinarith [hcub]
      have : j + u * j ^ 2 = (j - j ^ 2) + t * j ^ 2 := by simp only [u]; ring
      linarith
    have hpos_m : 0 ≤ 1 / 2 + u * j := by nlinarith
    have h2J : 2 * JStar t ≤ 1 / 2 + u * j := by rwa [max_eq_left hpos_m] at h2J_le
    have hsq : 4 * JStar t ^ 2 ≤ (1 / 2 + u * j) ^ 2 := by nlinarith
    unfold omegaC
    have hexp : (1 / 2 + u * j) ^ 2 = 1 / 4 + u * (j + u * j ^ 2) := by ring
    nlinarith

/-- Numerical constant inequality of Lemma `lem:aux`. -/
theorem aux_coeff_gt :
    omegaC ^ 2 / betaC < 30 / (DstarC ^ 2 / (3.1415 * DstarC + 2) + 1) := by
  unfold omegaC betaC DstarC; norm_num

end DirichletHalfOrder
