module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import DirichletHalfOrder.ScalarSplit

/-!
# Short translations, long translations, and scalar comparison (`lem:short`, `lem:long`, `prop:comparison`)

This module finishes Section 5 of the paper:
* `Fint_ge_Wfun_short`: for `0 ≤ r ≤ 2`, `F(r) ≥ W(r / a_0) + γ r²` (`lem:short`),
  given the overlap bound `lem:u` and mixed bound `lem:t` (in-range).
* `Fint_ge_Wfun_long`: for `r ≥ 2`, `F(r) ≥ W(r / a_0) + γ` (`lem:long`),
  given the mixed bound `lem:t` (out-of-range).
* `Fint_ge_comparison`: for every `r ≥ 0`,
  `F(r) ≥ γ min(r², 1) + ∫ 𝔼[1 + φ(r/t) - φ(σ r/t) - φ((1-σ) r/t)] dν(t)` (`prop:comparison`).
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Real

namespace DirichletHalfOrder

/-- `∫_0^1 s^j ds = 1 / (j + 1)`. -/
private theorem integral_pow_Ioo_zero_one (j : ℕ) :
    ∫ s in Set.Ioo (0 : ℝ) 1, s ^ j = 1 / ((j : ℝ) + 1) := by
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  have hd : ∀ s : ℝ, HasDerivAt (fun t => t ^ (j + 1) / ((j : ℝ) + 1)) (s ^ j) s := fun s => by
    have h := (hasDerivAt_pow (j + 1) s).div_const ((j : ℝ) + 1)
    convert h using 1
    have hne : ((j : ℝ) + 1) ≠ 0 := by positivity
    push_cast; field_simp [hne]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
    ((continuous_pow j).intervalIntegrable _ _)]
  simp [zero_pow (Nat.succ_ne_zero j)]

/-- `∫_0^1 s² log s ds = -1 / 9`. -/
private theorem integral_sq_mul_log_Ioo_zero_one :
    ∫ s in Set.Ioo (0 : ℝ) 1, s ^ 2 * Real.log s = -1 / 9 := by
  have hcont_on : ContinuousOn (fun s : ℝ => s ^ 2 * Real.log s) (Set.Ioo 0 1) :=
    (continuousOn_pow 2).mul (Real.continuousOn_log.mono fun s hs => hs.1.ne')
  have hbd : ∀ s ∈ Set.Ioo (0 : ℝ) 1, |s ^ 2 * Real.log s| ≤ 1 := fun s hs => by
    rw [abs_mul, abs_of_pos (pow_pos hs.1 2), abs_of_nonpos (Real.log_nonpos hs.1.le hs.2.le)]
    have hl : -Real.log s ≤ s⁻¹ - 1 := by
      have := Real.log_le_sub_one_of_pos (inv_pos.mpr hs.1)
      rwa [Real.log_inv] at this
    have h1 : s ^ 2 * (-Real.log s) ≤ s ^ 2 * (s⁻¹ - 1) :=
      mul_le_mul_of_nonneg_left hl (by positivity)
    have h2 : s ^ 2 * (s⁻¹ - 1) = s - s ^ 2 := by field_simp [hs.1.ne']
    nlinarith [hs.1, hs.2]
  have hint : IntegrableOn (fun s : ℝ => s ^ 2 * Real.log s) (Set.Ioo 0 1) volume := by
    refine (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := (1 : ℝ))).mono'
      (hcont_on.aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    simpa [Real.norm_eq_abs] using hbd s hs
  have hlim : ∀ ε : ℝ, 0 < ε → ε < 1 →
      ∫ s in ε..(1 : ℝ), s ^ 2 * Real.log s =
        -1 / 9 - (ε ^ 3 * Real.log ε / 3 - ε ^ 3 / 9) := by
    intro ε hε0 hε1
    have hd : ∀ s ∈ Set.uIcc ε 1,
        HasDerivAt (fun t => t ^ 3 * Real.log t / 3 - t ^ 3 / 9) (s ^ 2 * Real.log s) s := by
      intro s hs; rw [Set.uIcc_of_le hε1.le] at hs
      have hs0 : 0 < s := lt_of_lt_of_le hε0 hs.1
      have h1 : HasDerivAt (fun t => t ^ 3 * Real.log t / 3)
          ((3 * s ^ 2 * Real.log s + s ^ 3 * s⁻¹) / 3) s := by
        have h := ((hasDerivAt_pow 3 s).mul (Real.hasDerivAt_log hs0.ne')).div_const 3
        convert h using 1
      have h2 : HasDerivAt (fun t => t ^ 3 / 9) (s ^ 2 / 3) s := by
        have h := (hasDerivAt_pow 3 s).div_const 9
        convert h using 1; ring
      convert h1.sub h2 using 1; field_simp [hs0.ne']; ring
    have hc : ContinuousOn (fun s : ℝ => s ^ 2 * Real.log s) (Set.Icc ε 1) :=
      (continuousOn_pow 2).mul (Real.continuousOn_log.mono fun s hs => (lt_of_lt_of_le hε0 hs.1).ne')
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable_of_Icc hε1.le)]
    simp [Real.log_one]; ring
  have hL : Tendsto (fun n : ℕ => ∫ s in ((1 : ℝ) / ((n : ℝ) + 2))..(1 : ℝ), s ^ 2 * Real.log s)
      atTop (nhds (∫ s in Set.Ioo (0 : ℝ) 1, s ^ 2 * Real.log s)) := by
    have hseq : ∀ n : ℕ, ∫ s in ((1 : ℝ) / ((n : ℝ) + 2))..(1 : ℝ), s ^ 2 * Real.log s =
        ∫ s in Set.Ioo (0 : ℝ) 1,
          (Set.Ioo ((1 : ℝ) / ((n : ℝ) + 2)) 1).indicator (fun s => s ^ 2 * Real.log s) s := by
      intro n
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
      have hlt : (1 : ℝ) / ((n : ℝ) + 2) < 1 := by rw [div_lt_one (by positivity)]; linarith
      rw [setIntegral_indicator measurableSet_Ioo,
        Set.inter_eq_self_of_subset_right (Set.Ioo_subset_Ioo_left hpos.le),
        setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hlt.le]
    simp_rw [hseq]
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
      (fun n => hint.aestronglyMeasurable.indicator measurableSet_Ioo)
      (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := (1 : ℝ)))
      (fun n => by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        by_cases hm : s ∈ Set.Ioo ((1 : ℝ) / ((n : ℝ) + 2)) 1
        · rw [Set.indicator_of_mem (by simpa [one_div] using hm), Real.norm_eq_abs]; exact hbd s hs
        · rw [Set.indicator_of_notMem (by simpa [one_div] using hm), norm_zero]; norm_num) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    refine tendsto_const_nhds.congr' ?_
    have hε : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    filter_upwards [hε.eventually (gt_mem_nhds hs.1)] with n hn
    have hm : s ∈ Set.Ioo ((1 : ℝ) / ((n : ℝ) + 2)) 1 := ⟨hn, hs.2⟩
    rw [Set.indicator_of_mem (by simpa [one_div] using hm)]
  have hR : Tendsto (fun n : ℕ =>
      -1 / 9 - ((1 / ((n : ℝ) + 2)) ^ 3 * Real.log (1 / ((n : ℝ) + 2)) / 3 -
        (1 / ((n : ℝ) + 2)) ^ 3 / 9)) atTop (nhds (-1 / 9)) := by
    have hε : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hlog : Tendsto (fun n : ℕ => (1 / ((n : ℝ) + 2)) ^ 3 * Real.log (1 / ((n : ℝ) + 2)))
        atTop (nhds 0) := by
      have h1 : Tendsto (fun n : ℕ => (1 / ((n : ℝ) + 2)) * Real.log (1 / ((n : ℝ) + 2)))
          atTop (nhds 0) := by
        have hc := (Real.continuous_mul_log.tendsto 0).comp hε
        simpa [Function.comp_def] using hc
      simpa only [zero_pow two_ne_zero, zero_mul, pow_succ, mul_assoc] using (hε.pow 2).mul h1
    simpa using tendsto_const_nhds.sub ((hlog.div_const 3).sub ((hε.pow 3).div_const 9))
  exact tendsto_nhds_unique (hL.congr fun n => hlim _ (by positivity)
    (by rw [div_lt_one (by positivity)]; linarith)) hR

/-- Action of `𝒯` on `Jfun` for `u > 0`:
`(𝒯 J)(u) = u² (B m_2 log u + B m'_2 + C m_2 + D m_3 u + E m_4 u²)`. -/
theorem Top_Jfun_eq {u : ℝ} (hu : 0 < u) :
    Top Jfun u = u ^ 2 * (BC * mC 2 * Real.log u + BC * m2pC + CC * mC 2 +
      DC * mC 3 * u + EC * mC 4 * u ^ 2) := by
  have hlin_pow : ∀ j : ℕ, (u ^ j - 2 * Esigma (fun s => (s * u) ^ j)) = mC j * u ^ j := by
    intro j
    unfold Esigma mC
    have hint : ∫ s in Set.Ioo (0 : ℝ) 1, (s * u) ^ j = u ^ j / ((j : ℝ) + 1) := by
      simp_rw [mul_pow, integral_mul_const, integral_pow_Ioo_zero_one]
      ring
    rw [hint]; dsimp only; rw [mul_pow]
    have hpow2 : (1 / 2 : ℝ) ^ j = (2 : ℝ) ^ (-(j : ℤ)) := by
      rw [one_div, inv_pow, zpow_neg, zpow_natCast]
    have hpow2' : (2 : ℝ) * (2 : ℝ) ^ (-(j : ℤ)) = (2 : ℝ) ^ (1 - (j : ℤ)) := by
      rw [show (1 - (j : ℤ)) = 1 + (-(j : ℤ)) by ring, zpow_add₀ (by norm_num), zpow_one]
    rw [hpow2]
    have hadd : (1 : ℝ) + (j : ℝ) = (j : ℝ) + 1 := by ring
    rw [hadd]
    calc u ^ j - 2 * ((1 - b0C) * ((2 : ℝ) ^ (-(j : ℤ)) * u ^ j) + b0C * (u ^ j / ((j : ℝ) + 1)))
        = (1 - (2 * (2 : ℝ) ^ (-(j : ℤ))) * (1 - b0C) - 2 * b0C / ((j : ℝ) + 1)) * u ^ j := by ring
      _ = (1 - (2 : ℝ) ^ (1 - (j : ℤ)) * (1 - b0C) - 2 * b0C / ((j : ℝ) + 1)) * u ^ j := by
          rw [hpow2']
  have hlin_log : (u ^ 2 * Real.log u - 2 * Esigma (fun s => (s * u) ^ 2 * Real.log (s * u))) =
      u ^ 2 * (mC 2 * Real.log u + m2pC) := by
    unfold Esigma mC m2pC
    have hsplit : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
        (s * u) ^ 2 * Real.log (s * u) = u ^ 2 * Real.log u * s ^ 2 + u ^ 2 * (s ^ 2 * Real.log s) :=
      fun s hs => by
        rw [Real.log_mul hs.1.ne' hu.ne']; ring
    have hint1 : IntegrableOn (fun s : ℝ => u ^ 2 * Real.log u * s ^ 2) (Set.Ioo 0 1) volume :=
      Integrable.const_mul
        ((continuous_pow 2 : Continuous fun s : ℝ => s ^ 2).continuousOn.integrableOn_Icc (a := 0) (b := 1) |>.mono_set Set.Ioo_subset_Icc_self) _
    have hint2 : IntegrableOn (fun s : ℝ => u ^ 2 * (s ^ 2 * Real.log s)) (Set.Ioo 0 1) volume := by
      have hcont : ContinuousOn (fun s : ℝ => s ^ 2 * Real.log s) (Set.Ioo 0 1) :=
        (continuousOn_pow 2).mul (Real.continuousOn_log.mono fun s hs => hs.1.ne')
      refine ((integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := (1 : ℝ))).mono'
        (hcont.aestronglyMeasurable measurableSet_Ioo) ?_).const_mul _
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos hs.1 2),
        abs_of_nonpos (Real.log_nonpos hs.1.le hs.2.le)]
      have hl : -Real.log s ≤ s⁻¹ - 1 := by
        have := Real.log_le_sub_one_of_pos (inv_pos.mpr hs.1)
        rwa [Real.log_inv] at this
      have h1 : s ^ 2 * (-Real.log s) ≤ s ^ 2 * (s⁻¹ - 1) :=
        mul_le_mul_of_nonneg_left hl (by positivity)
      have h2 : s ^ 2 * (s⁻¹ - 1) = s - s ^ 2 := by field_simp [hs.1.ne']
      nlinarith [hs.1, hs.2]
    rw [setIntegral_congr_fun measurableSet_Ioo hsplit, integral_add hint1 hint2,
      integral_const_mul, integral_const_mul, integral_pow_Ioo_zero_one,
      integral_sq_mul_log_Ioo_zero_one]
    dsimp only
    rw [Real.log_mul (by norm_num) hu.ne', Real.log_div one_ne_zero (by norm_num), Real.log_one]
    norm_num
    ring
  unfold Top Esigma
  have hJu : Jfun u = A0C + u ^ 2 * (BC * Real.log u + CC + DC * u + EC * u ^ 2) := by
    unfold Jfun; rw [ite_eq_right hu.ne']
  have hJhalf : Jfun (1 / 2 * u) =
      A0C + (1 / 2 * u) ^ 2 * (BC * Real.log (1 / 2 * u) + CC + DC * (1 / 2 * u) + EC * (1 / 2 * u) ^ 2) := by
    unfold Jfun; rw [ite_eq_right (by positivity)]
  have hcongr : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
      Jfun (s * u) = A0C + BC * ((s * u) ^ 2 * Real.log (s * u)) + CC * (s * u) ^ 2 +
        DC * (s * u) ^ 3 + EC * (s * u) ^ 4 := fun s hs => by
    unfold Jfun; rw [ite_eq_right (mul_pos hs.1 hu).ne']; ring
  dsimp only
  rw [hJu, hJhalf, setIntegral_congr_fun measurableSet_Ioo hcongr]
  have hi_log : IntegrableOn (fun s : ℝ => (s * u) ^ 2 * Real.log (s * u)) (Set.Ioo 0 1) volume := by
    have hsplit : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
        (s * u) ^ 2 * Real.log (s * u) = u ^ 2 * Real.log u * s ^ 2 + u ^ 2 * (s ^ 2 * Real.log s) :=
      fun s hs => by rw [Real.log_mul hs.1.ne' hu.ne']; ring
    have hi2 : IntegrableOn (fun s : ℝ => u ^ 2 * (s ^ 2 * Real.log s)) (Set.Ioo 0 1) volume := by
      have hcont : ContinuousOn (fun s : ℝ => s ^ 2 * Real.log s) (Set.Ioo 0 1) :=
        (continuousOn_pow 2).mul (Real.continuousOn_log.mono fun s hs => hs.1.ne')
      refine ((integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := (1 : ℝ))).mono'
        (hcont.aestronglyMeasurable measurableSet_Ioo) ?_).const_mul _
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos hs.1 2),
        abs_of_nonpos (Real.log_nonpos hs.1.le hs.2.le)]
      have hl : -Real.log s ≤ s⁻¹ - 1 := by
        have := Real.log_le_sub_one_of_pos (inv_pos.mpr hs.1)
        rwa [Real.log_inv] at this
      have h1 : s ^ 2 * (-Real.log s) ≤ s ^ 2 * (s⁻¹ - 1) :=
        mul_le_mul_of_nonneg_left hl (by positivity)
      have h2 : s ^ 2 * (s⁻¹ - 1) = s - s ^ 2 := by field_simp [hs.1.ne']
      nlinarith [hs.1, hs.2]
    have hi1 : IntegrableOn (fun s : ℝ => u ^ 2 * Real.log u * s ^ 2) (Set.Ioo 0 1) volume :=
      ((continuous_pow 2 : Continuous fun s : ℝ => s ^ 2).continuousOn.integrableOn_Icc (a := 0) (b := 1)
        |>.mono_set Set.Ioo_subset_Icc_self).const_mul (u ^ 2 * Real.log u)
    exact (hi1.add hi2).congr_fun (fun s hs => (hsplit s hs).symm) measurableSet_Ioo
  have hi_p : ∀ j : ℕ, IntegrableOn (fun s : ℝ => (s * u) ^ j) (Set.Ioo 0 1) volume := fun j =>
    ((continuous_id.mul continuous_const).pow j).continuousOn.integrableOn_Icc.mono_set
      Set.Ioo_subset_Icc_self
  have hi_c : IntegrableOn (fun _ : ℝ => A0C) (Set.Ioo 0 1) volume :=
    integrableOn_const (hs := measure_Ioo_lt_top.ne)
  have hsplit_int : ∫ s in Set.Ioo (0 : ℝ) 1,
      A0C + BC * ((s * u) ^ 2 * Real.log (s * u)) + CC * (s * u) ^ 2 +
        DC * (s * u) ^ 3 + EC * (s * u) ^ 4 =
      A0C + BC * (∫ s in Set.Ioo (0 : ℝ) 1, (s * u) ^ 2 * Real.log (s * u)) +
        CC * (∫ s in Set.Ioo (0 : ℝ) 1, (s * u) ^ 2) +
        DC * (∫ s in Set.Ioo (0 : ℝ) 1, (s * u) ^ 3) +
        EC * (∫ s in Set.Ioo (0 : ℝ) 1, (s * u) ^ 4) := by
    have h1 := integral_add
      (((hi_c.add (hi_log.const_mul BC)).add ((hi_p 2).const_mul CC)).add ((hi_p 3).const_mul DC))
      ((hi_p 4).const_mul EC)
    have h2 := integral_add
      ((hi_c.add (hi_log.const_mul BC)).add ((hi_p 2).const_mul CC))
      ((hi_p 3).const_mul DC)
    have h3 := integral_add
      (hi_c.add (hi_log.const_mul BC))
      ((hi_p 2).const_mul CC)
    have h4 := integral_add hi_c (hi_log.const_mul BC)
    have hconst_int : ∫ _s in Set.Ioo (0 : ℝ) 1, A0C = A0C := by
      simp [Measure.real_def, Real.volume_Ioo]
    simp only [Pi.add_apply] at h1 h2 h3 h4
    rw [h1, h2, h3, h4, hconst_int, integral_const_mul, integral_const_mul,
      integral_const_mul, integral_const_mul]
  rw [hsplit_int]
  have hp2 := hlin_pow 2; have hp3 := hlin_pow 3; have hp4 := hlin_pow 4
  unfold Esigma at hp2 hp3 hp4 hlin_log
  dsimp only at hp2 hp3 hp4 hlin_log
  have hCC : CC * ((u ^ 2 - 2 * ((1 - b0C) * ((1 / 2 * u) ^ 2) + b0C * ∫ s in Set.Ioo (0 : ℝ) 1, (s * u) ^ 2))) =
      CC * (mC 2 * u ^ 2) := congrArg (CC * ·) hp2
  have hDC : DC * ((u ^ 3 - 2 * ((1 - b0C) * ((1 / 2 * u) ^ 3) + b0C * ∫ s in Set.Ioo (0 : ℝ) 1, (s * u) ^ 3))) =
      DC * (mC 3 * u ^ 3) := congrArg (DC * ·) hp3
  have hEC : EC * ((u ^ 4 - 2 * ((1 - b0C) * ((1 / 2 * u) ^ 4) + b0C * ∫ s in Set.Ioo (0 : ℝ) 1, (s * u) ^ 4))) =
      EC * (mC 4 * u ^ 4) := congrArg (EC * ·) hp4
  have hBC : BC * ((u ^ 2 * Real.log u - 2 * ((1 - b0C) * ((1 / 2 * u) ^ 2 * Real.log (1 / 2 * u)) +
      b0C * ∫ s in Set.Ioo (0 : ℝ) 1, (s * u) ^ 2 * Real.log (s * u)))) =
      BC * (u ^ 2 * (mC 2 * Real.log u + m2pC)) := congrArg (BC * ·) hlin_log
  linarith [hCC, hDC, hEC, hBC]

/-- Lemma `lem:short`: for `0 ≤ r ≤ 2`, `F(r) ≥ W(r / a_0) + γ r²`
(given the overlap bound `lem:u` and inner mixed bound `lem:t`). -/
theorem Fint_ge_Wfun_short {r : ℝ} (hr0 : 0 ≤ r) (hr2 : r ≤ 2)
    (hu_bd : 0 < r → Uint r / r ^ 2 ≤
      cC * (-Real.log (r / 2) - (1 - r / 2)) + b2C * (1 - r / 2) ^ 2 + b3C * (1 - r / 2) ^ 3)
    (ht_bd : 0 < r → Tint r / r ^ 2 ≤ Pstar (r / 2)) :
    Wfun (r / a0C) + gammaC * r ^ 2 ≤ Fint r := by
  by_cases h0 : r = 0
  · subst h0
    have hW0 : Wfun 0 = 0 := by
      unfold Wfun Top Esigma; simp [Gfun_zero]; ring
    simp [Fint_zero, hW0]
  have hr_pos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm h0)
  set w := r / 2
  set u := r / a0C
  set l := 1 - w
  have hw0 : 0 < w := by positivity
  have hw1 : w ≤ 1 := by simp only [w]; linarith
  have hu0 : 0 < u := div_pos hr_pos (by unfold a0C; norm_num)
  have hu_eq : u = 2 * w / a0C := by simp only [u, w]; ring
  have hlog_u : Real.log u = Real.log w + Real.log (11 / 9) := by
    have : u = w * (11 / 9) := by simp only [u, w, a0C]; ring
    rw [this, Real.log_mul hw0.ne' (by norm_num)]
  have hTJ : Top Jfun u / r ^ 2 =
      (BC * mC 2 * (Real.log w + Real.log (11 / 9)) + BC * m2pC + CC * mC 2 +
        DC * mC 3 * u + EC * mC 4 * u ^ 2) / a0C ^ 2 := by
    rw [Top_Jfun_eq hu0, hlog_u]
    have ha0_ne : a0C ≠ 0 := by unfold a0C; norm_num
    have hrat : u ^ 2 / r ^ 2 = (a0C ^ 2)⁻¹ := by
      simp only [u]; field_simp [hr_pos.ne', ha0_ne]
    calc u ^ 2 * (BC * mC 2 * (Real.log w + Real.log (11 / 9)) + BC * m2pC + CC * mC 2 +
            DC * mC 3 * u + EC * mC 4 * u ^ 2) / r ^ 2
        = (u ^ 2 / r ^ 2) * (BC * mC 2 * (Real.log w + Real.log (11 / 9)) + BC * m2pC + CC * mC 2 +
            DC * mC 3 * u + EC * mC 4 * u ^ 2) := by ring
      _ = _ := by rw [hrat]; ring
  have hV : Vint r / r ^ 2 = 1 - 2 * w / 3 := by
    rw [Vint_eq hr0, ite_eq_left hr2]
    simp only [w]; field_simp [hr_pos.ne']
  have hF_sub_TJ : Qpoly w ≤ (Fint r - Top Jfun u) / r ^ 2 - gammaC := by
    have hF_div : Fint r / r ^ 2 = kappaC * (Vint r / r ^ 2) - Uint r / r ^ 2 - betaC * (Tint r / r ^ 2) := by
      unfold Fint; ring
    rw [sub_div, hF_div, hV, hTJ]
    have hU := hu_bd hr_pos
    have hT := ht_bd hr_pos
    have hBm : BC * mC 2 = cC * a0C ^ 2 := BC_mul_m2C
    have hlog_cancel : BC * mC 2 * (Real.log w + Real.log (11 / 9)) / a0C ^ 2 =
        cC * (Real.log w + Real.log (11 / 9)) := by
      rw [hBm]; field_simp [(show a0C ≠ 0 by unfold a0C; norm_num)]
    have hbeta_nn : 0 ≤ betaC := by unfold betaC; norm_num
    have hQ : Qpoly w = kappaC * (1 - 2 * w / 3) - betaC * Pstar w + cC * (l - Real.log (11 / 9)) -
        b2C * l ^ 2 - b3C * l ^ 3 -
        (BC * m2pC + CC * mC 2 + DC * mC 3 * u + EC * mC 4 * u ^ 2) / a0C ^ 2 - gammaC := by
      unfold Qpoly; rw [← hu_eq]
    rw [hQ]
    have : (BC * mC 2 * (Real.log w + Real.log (11 / 9)) + BC * m2pC + CC * mC 2 +
        DC * mC 3 * u + EC * mC 4 * u ^ 2) / a0C ^ 2 =
        cC * (Real.log w + Real.log (11 / 9)) +
          (BC * m2pC + CC * mC 2 + DC * mC 3 * u + EC * mC 4 * u ^ 2) / a0C ^ 2 := by
      rw [← hlog_cancel]; ring
    rw [this]
    have hbetaT : betaC * (Tint r / r ^ 2) ≤ betaC * Pstar w :=
      mul_le_mul_of_nonneg_left hT hbeta_nn
    linarith [hU, hbetaT]
  have hQ_ge : w ^ 4 / 60 ≤ Qpoly w := by
    have h := Qpoly_ge hw0.le
    have hpos : 0 ≤ (1 - 2 * w) ^ 2 * (6 / 1000 + 225 / 10000 * w - 16 / 1000 * w ^ 2) := by
      refine mul_nonneg (sq_nonneg _) ?_
      have hw_term : 0 ≤ w * (225 / 10000 - 16 / 1000 * w) :=
        mul_nonneg hw0.le (by linarith [hw1])
      linarith [hw_term]
    linarith
  have hgap : (Fint r - Top Jfun u) / r ^ 2 - gammaC ≥ w ^ 4 / 60 := hQ_ge.trans hF_sub_TJ
  have hW_sub_TJ : (Wfun u - Top Jfun u) / r ^ 2 ≤ w ^ 4 / 60 := by
    have hGJ_nn : ∀ v : ℝ, 0 ≤ v → v ≤ 11 / 9 → Jfun v ≤ Gfun v := fun v hv0 hv1 => by
      by_cases hv : v ≤ 1
      · rw [Gfun_eq_Jfun_of_mem_Icc hv0 hv]
      · exact sub_nonneg.mp (Gfun_sub_Jfun_bounds (lt_of_not_ge hv) hv1).1
    have hu_le : u ≤ 11 / 9 := by simp only [u, a0C]; linarith
    have hE_ge : Esigma (fun s => Jfun (s * u)) ≤ Esigma (fun s => Gfun (s * u)) := by
      unfold Esigma
      have hb0 : 0 ≤ b0C := by unfold b0C; norm_num
      have h1b0 : 0 ≤ 1 - b0C := by unfold b0C; norm_num
      have h1 : Jfun (1 / 2 * u) ≤ Gfun (1 / 2 * u) :=
        hGJ_nn _ (by linarith) (by linarith)
      have h2 : ∫ s in Set.Ioo (0 : ℝ) 1, Jfun (s * u) ≤
          ∫ s in Set.Ioo (0 : ℝ) 1, Gfun (s * u) := by
        have hcontJ : ContinuousOn (fun s : ℝ => Jfun (s * u)) (Set.Ioo 0 1) := by
          refine ContinuousOn.congr (f := fun s => A0C + (s * u) ^ 2 *
            (BC * Real.log (s * u) + CC + DC * (s * u) + EC * (s * u) ^ 2)) ?_ (fun s hs => by
              unfold Jfun; rw [ite_eq_right (mul_pos hs.1 hu0).ne'])
          refine continuousOn_const.add (((continuousOn_id.mul continuousOn_const).pow 2).mul ?_)
          refine (((continuousOn_const.mul (Real.continuousOn_log.comp
            (continuousOn_id.mul continuousOn_const) (fun s (hs : s ∈ Set.Ioo (0 : ℝ) 1) =>
              (mul_pos hs.1 hu0).ne'))).add
            continuousOn_const).add (continuousOn_const.mul (continuousOn_id.mul continuousOn_const))).add
            (continuousOn_const.mul ((continuousOn_id.mul continuousOn_const).pow 2))
        have hJ_int : IntegrableOn (fun s : ℝ => Jfun (s * u)) (Set.Ioo 0 1) volume := by
          have hbd : ∀ s ∈ Set.Ioo (0 : ℝ) 1, |Jfun (s * u)| ≤ |A0C| +
              u ^ 2 * (|BC| * (1 + |Real.log u|) + |CC| + |DC| * u + |EC| * u ^ 2) := fun s hs => by
            unfold Jfun; rw [ite_eq_right (mul_pos hs.1 hu0).ne']
            have hs_log : s ^ 2 * |Real.log s| ≤ 1 := by
              rw [abs_of_nonpos (Real.log_nonpos hs.1.le hs.2.le)]
              have hl : -Real.log s ≤ s⁻¹ - 1 := by
                have := Real.log_le_sub_one_of_pos (inv_pos.mpr hs.1); rwa [Real.log_inv] at this
              have h1' : s ^ 2 * (-Real.log s) ≤ s ^ 2 * (s⁻¹ - 1) :=
                mul_le_mul_of_nonneg_left hl (by positivity)
              have h2' : s ^ 2 * (s⁻¹ - 1) = s - s ^ 2 := by field_simp [hs.1.ne']
              nlinarith [hs.1, hs.2]
            have hs2_le : s ^ 2 ≤ 1 := by nlinarith [hs.1, hs.2]
            have hterm : (s * u) ^ 2 * |Real.log (s * u)| ≤ u ^ 2 * (1 + |Real.log u|) := by
              rw [Real.log_mul hs.1.ne' hu0.ne', mul_pow]
              have habs : |Real.log s + Real.log u| ≤ |Real.log s| + |Real.log u| :=
                abs_add_le _ _
              calc s ^ 2 * u ^ 2 * |Real.log s + Real.log u|
                  ≤ s ^ 2 * u ^ 2 * (|Real.log s| + |Real.log u|) :=
                    mul_le_mul_of_nonneg_left habs (by positivity)
                _ = u ^ 2 * (s ^ 2 * |Real.log s| + s ^ 2 * |Real.log u|) := by ring
                _ ≤ u ^ 2 * (1 + 1 * |Real.log u|) := by
                    refine mul_le_mul_of_nonneg_left (add_le_add hs_log ?_) (sq_nonneg u)
                    exact mul_le_mul_of_nonneg_right hs2_le (abs_nonneg _)
                _ = u ^ 2 * (1 + |Real.log u|) := by ring
            calc |A0C + (s * u) ^ 2 * (BC * Real.log (s * u) + CC + DC * (s * u) + EC * (s * u) ^ 2)|
                ≤ |A0C| + (s * u) ^ 2 * (|BC| * |Real.log (s * u)| + |CC| + |DC| * (s * u) + |EC| * (s * u) ^ 2) := by
                  refine (abs_add_le _ _).trans (add_le_add_right ?_ _)
                  rw [abs_mul, abs_of_pos (pow_pos (mul_pos hs.1 hu0) 2)]
                  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                  calc |BC * Real.log (s * u) + CC + DC * (s * u) + EC * (s * u) ^ 2|
                      ≤ |BC * Real.log (s * u) + CC + DC * (s * u)| + |EC * (s * u) ^ 2| := abs_add_le _ _
                    _ ≤ (|BC * Real.log (s * u) + CC| + |DC * (s * u)|) + |EC * (s * u) ^ 2| :=
                        add_le_add_left (abs_add_le _ _) _
                    _ ≤ ((|BC * Real.log (s * u)| + |CC|) + |DC * (s * u)|) + |EC * (s * u) ^ 2| :=
                        add_le_add_left (add_le_add_left (abs_add_le _ _) _) _
                    _ = _ := by
                        simp only [abs_mul, abs_of_pos (mul_pos hs.1 hu0), abs_of_pos (pow_pos (mul_pos hs.1 hu0) 2)]
              _ ≤ |A0C| + u ^ 2 * (|BC| * (1 + |Real.log u|) + |CC| + |DC| * u + |EC| * u ^ 2) := by
                  refine add_le_add_right ?_ _
                  have hsu : s * u ≤ u := by nlinarith [hs.2]
                  have hsu2 : (s * u) ^ 2 ≤ u ^ 2 := by nlinarith [hs.1, hs.2]
                  have h1_b : |BC| * ((s * u) ^ 2 * |Real.log (s * u)|) ≤ |BC| * (u ^ 2 * (1 + |Real.log u|)) :=
                    mul_le_mul_of_nonneg_left hterm (abs_nonneg BC)
                  have h2_c : (s * u) ^ 2 * |CC| ≤ u ^ 2 * |CC| :=
                    mul_le_mul_of_nonneg_right hsu2 (abs_nonneg CC)
                  have h3_d : (s * u) ^ 2 * (|DC| * (s * u)) ≤ u ^ 2 * (|DC| * u) :=
                    mul_le_mul hsu2 (mul_le_mul_of_nonneg_left hsu (abs_nonneg DC))
                      (mul_nonneg (abs_nonneg DC) (mul_pos hs.1 hu0).le) (sq_nonneg u)
                  have h4_e : (s * u) ^ 2 * (|EC| * (s * u) ^ 2) ≤ u ^ 2 * (|EC| * u ^ 2) :=
                    mul_le_mul hsu2 (mul_le_mul_of_nonneg_left hsu2 (abs_nonneg EC))
                      (mul_nonneg (abs_nonneg EC) (sq_nonneg _)) (sq_nonneg u)
                  linarith [h1_b, h2_c, h3_d, h4_e]
          refine (integrableOn_const (hs := measure_Ioo_lt_top.ne)
            (C := |A0C| + u ^ 2 * (|BC| * (1 + |Real.log u|) + |CC| + |DC| * u + |EC| * u ^ 2))).mono'
            (hcontJ.aestronglyMeasurable measurableSet_Ioo) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
          rw [Real.norm_eq_abs]; exact hbd s hs
        have hG_int : IntegrableOn (fun s : ℝ => Gfun (s * u)) (Set.Ioo 0 1) volume := by
          have hmeas : AEStronglyMeasurable (fun s : ℝ => Gfun (s * u))
              (volume.restrict (Set.Ioo 0 1)) := by
            let A : Set ℝ := {s : ℝ | s * u ≤ 1}
            have hA_meas : MeasurableSet A :=
              isClosed_le (continuous_id.mul continuous_const) continuous_const |>.measurableSet
            have h1 : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
                Gfun (s * u) = A.indicator (fun t => Jfun (t * u)) s := fun s hs => by
              by_cases h : s ∈ A
              · rw [Set.indicator_of_mem h]
                exact Gfun_eq_Jfun_of_mem_Icc (mul_pos hs.1 hu0).le h
              · rw [Set.indicator_of_notMem h]
                exact Gfun_eq_zero_of_ge_one (le_of_not_ge h)
            refine ((hcontJ.aestronglyMeasurable measurableSet_Ioo).indicator hA_meas).congr ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs; exact (h1 s hs).symm
          refine (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := A0C)).mono' hmeas ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
          rw [Real.norm_eq_abs, abs_of_nonneg (Gfun_nonneg (mul_pos hs.1 hu0).le)]
          exact Gfun_le_A0 (mul_pos hs.1 hu0).le
        exact setIntegral_mono_on hJ_int hG_int measurableSet_Ioo fun s hs =>
          hGJ_nn (s * u) (mul_pos hs.1 hu0).le (by nlinarith [hs.2])
      have h1_le := mul_le_mul_of_nonneg_left h1 h1b0
      have h2_le := mul_le_mul_of_nonneg_left h2 hb0
      linarith [h1_le, h2_le]
    have hdiff_le : Wfun u - Top Jfun u ≤ Gfun u - Jfun u := by
      unfold Wfun Top; linarith
    by_cases hu1 : u ≤ 1
    · rw [Gfun_eq_Jfun_of_mem_Icc hu0.le hu1, sub_self] at hdiff_le
      calc (Wfun u - Top Jfun u) / r ^ 2 ≤ 0 / r ^ 2 :=
            div_le_div_of_nonneg_right hdiff_le (by positivity)
        _ = 0 := zero_div _
        _ ≤ w ^ 4 / 60 := by positivity
    · have hgu : Gfun u - Jfun u ≤ 6 * (u - 1) ^ 3 :=
        (Gfun_sub_Jfun_bounds (lt_of_not_ge hu1) hu_le).2
      have humin1 : u - 1 ≤ 2 * w ^ 2 / 9 := by
        have : 0 ≤ (1 - w) * (9 - 2 * w) := mul_nonneg (by linarith) (by linarith)
        have : u = 11 * w / 9 := by simp only [u, w, a0C]; ring
        linarith
      have humin1_nn : 0 ≤ u - 1 := sub_nonneg.mpr (le_of_not_ge hu1)
      have hcub : 6 * (u - 1) ^ 3 / (4 * w ^ 2) ≤ w ^ 4 / 60 := by
        have h1 : (u - 1) ^ 3 ≤ (2 * w ^ 2 / 9) ^ 3 := pow_le_pow_left₀ humin1_nn humin1 3
        calc 6 * (u - 1) ^ 3 / (4 * w ^ 2)
            ≤ 6 * (2 * w ^ 2 / 9) ^ 3 / (4 * w ^ 2) := by gcongr
          _ = 4 / 243 * w ^ 4 := by field_simp [hw0.ne']; ring
          _ ≤ w ^ 4 / 60 := by nlinarith [pow_nonneg hw0.le 4]
      calc (Wfun u - Top Jfun u) / r ^ 2
          ≤ (Gfun u - Jfun u) / r ^ 2 := div_le_div_of_nonneg_right hdiff_le (by positivity)
        _ ≤ 6 * (u - 1) ^ 3 / (4 * w ^ 2) := by
            rw [show r ^ 2 = 4 * w ^ 2 by simp only [w]; ring]
            exact div_le_div_of_nonneg_right hgu (by positivity)
        _ ≤ w ^ 4 / 60 := hcub
  have : (Wfun u - Top Jfun u) / r ^ 2 ≤ (Fint r - Top Jfun u) / r ^ 2 - gammaC :=
    hW_sub_TJ.trans hgap
  have hr2_pos : 0 < r ^ 2 := by positivity
  have hmul := mul_le_mul_of_nonneg_right this hr2_pos.le
  rw [div_mul_cancel₀ _ hr2_pos.ne', sub_mul, div_mul_cancel₀ _ hr2_pos.ne'] at hmul
  linarith

/-- Lemma `lem:long`: for `r ≥ 2`, `F(r) ≥ W(r / a_0) + γ`
(given the outer mixed bound `lem:t`). -/
theorem Fint_ge_Wfun_long {r : ℝ} (hr : 2 ≤ r)
    (ht_out : Tint r ≤ (3 * Real.pi / 16) * (r / 2)⁻¹ + (TstarC - 3 * Real.pi / 16) * (r / 2)⁻¹ ^ 3) :
    Wfun (r / a0C) + gammaC ≤ Fint r := by
  set u := r / a0C
  set y := u / 2
  have ha0 : a0C = 18 / 11 := rfl
  have hr_eq : r = 2 * a0C * y := by simp only [y, u]; field_simp [(show a0C ≠ 0 by rw [ha0]; norm_num)]
  have hy_ge : 11 / 18 ≤ y := by simp only [y, u, ha0]; linarith
  have hy_pos : 0 < y := by linarith
  have hu_ge : 1 ≤ u := by simp only [u, ha0]; linarith
  have hr_pos : 0 < r := by linarith
  have hV' : Vint r = 4 / 3 := by
    rw [Vint_eq (by linarith)]
    split_ifs with h2
    · have : r = 2 := le_antisymm h2 hr; subst this; norm_num
    · rfl
  have hU : Uint r = 0 := Uint_eq_zero_of_ge_two hr
  have hG_avg : ∫ s in Set.Ioo (0 : ℝ) 1, Gfun (s * u) = (2 / 5) * (A0C - t0C / 6) / u := by
    have hsub : ∫ v in Set.Ioo (0 : ℝ) u, Gfun v = ∫ v in Set.Ioo (0 : ℝ) 1, Gfun v := by
      have hcongr : ∀ v ∈ Set.Ioo (0 : ℝ) u,
          Gfun v = (Set.Ioo (0 : ℝ) 1).indicator Gfun v := fun v hv => by
        by_cases hv1 : v < 1
        · rw [Set.indicator_of_mem (show v ∈ Set.Ioo (0 : ℝ) 1 from ⟨hv.1, hv1⟩)]
        · rw [Set.indicator_of_notMem (show v ∉ Set.Ioo (0 : ℝ) 1 from fun h => hv1 h.2),
            Gfun_eq_zero_of_ge_one (le_of_not_gt hv1)]
      rw [setIntegral_congr_fun measurableSet_Ioo hcongr,
        setIntegral_indicator measurableSet_Ioo,
        Set.inter_eq_self_of_subset_right (Set.Ioo_subset_Ioo_right hu_ge)]
    have hcomp := intervalIntegral.integral_comp_mul_right Gfun (show u ≠ 0 by linarith) (a := (0 : ℝ)) (b := 1)
    simp only [zero_mul, one_mul, smul_eq_mul] at hcomp
    rw [intervalIntegral.integral_of_le zero_le_one, ← setIntegral_congr_set Ioo_ae_eq_Ioc,
      intervalIntegral.integral_of_le (by linarith : (0 : ℝ) ≤ u),
      ← setIntegral_congr_set Ioo_ae_eq_Ioc, hsub, integral_Gfun_Ioo] at hcomp
    rw [hcomp]; ring
  have hW_eq : Wfun u = A0C - 2 * (1 - b0C) * Gfun y - 2 * b0C * ((2 / 5) * (A0C - t0C / 6) / u) := by
    unfold Wfun Top Esigma; dsimp only
    rw [Gfun_eq_zero_of_ge_one hu_ge, hG_avg]
    rw [show (1 / 2 : ℝ) * u = y by simp only [y]; ring]
    ring
  have hcancel : kappaC * (4 / 3) - A0C - gammaC = 0 := by unfold A0C; ring
  set D2 : ℝ := 4 * a0C ^ 2 * ((4 * b0C * a0C / 5) * (A0C - t0C / 6) - 2 * betaC * (3 * Real.pi / 16))
  set D0 : ℝ := 8 * betaC * (TstarC - 3 * Real.pi / 16)
  have hpi1 := pi_gt_31415
  have hpi2 := pi_lt_31416
  have hD2_gt : (0.82 : ℝ) < D2 := by
    simp only [D2, a0C, b0C, A0C, kappaC, gammaC, betaC]; rw [t0C_eq]; linarith
  have hD0_lt : D0 < (0.71 : ℝ) := by
    simp only [D0, betaC, TstarC]; linarith
  have hbound_r3 : D2 * y ^ 2 + 2 * (1 - b0C) * r ^ 3 * Gfun y - D0 ≤
      r ^ 3 * (Fint r - Wfun u - gammaC) := by
    have h1 : Fint r - Wfun u - gammaC =
        2 * (1 - b0C) * Gfun y + 2 * b0C * ((2 / 5) * (A0C - t0C / 6) / u) - betaC * Tint r := by
      unfold Fint; rw [hV', hU, hW_eq]; linarith [hcancel]
    have hbeta_nn : 0 ≤ betaC := by unfold betaC; norm_num
    have hmul : betaC * Tint r ≤
        betaC * ((3 * Real.pi / 16) * (r / 2)⁻¹ + (TstarC - 3 * Real.pi / 16) * (r / 2)⁻¹ ^ 3) :=
      mul_le_mul_of_nonneg_left ht_out hbeta_nn
    rw [h1]
    have hmul_r3 : r ^ 3 * (betaC * Tint r) ≤
        r ^ 3 * (betaC * ((3 * Real.pi / 16) * (r / 2)⁻¹ +
          (TstarC - 3 * Real.pi / 16) * (r / 2)⁻¹ ^ 3)) :=
      mul_le_mul_of_nonneg_left hmul (pow_nonneg hr_pos.le 3)
    have hstep : r ^ 3 * (2 * b0C * ((2 / 5) * (A0C - t0C / 6) / u) -
        betaC * ((3 * Real.pi / 16) * (r / 2)⁻¹ + (TstarC - 3 * Real.pi / 16) * (r / 2)⁻¹ ^ 3)) =
        D2 * y ^ 2 - D0 := by
      simp only [D2, D0, u, y]
      have hr_ne : r ≠ 0 := hr_pos.ne'
      have ha0_ne : a0C ≠ 0 := by rw [ha0]; norm_num
      field_simp [hr_ne, ha0_ne]; ring
    linarith [hmul_r3, hstep]
  set v := max (1 - y) 0
  have hv_nn : 0 ≤ v := le_max_right _ _
  have hmid : 1.5 * (1 - y) - 0.1 ≤ 2 * (1 - b0C) * r ^ 3 * Gfun y := by
    have hG_lb : x0C * phiFun y ≤ Gfun y := by
      unfold Gfun
      have : 0 ≤ t0C * ∫ v in Set.Ioo (0 : ℝ) 1, v * phiFun (y / v) := by
        refine mul_nonneg (by rw [t0C_eq]; norm_num) ?_
        exact setIntegral_nonneg measurableSet_Ioo fun s hs =>
          mul_nonneg hs.1.le (phiFun_nonneg _ (div_nonneg hy_pos.le hs.1.le))
      linarith
    have hcoeff_lb : 25 * v ^ 3 ≤ 2 * (1 - b0C) * r ^ 3 * (x0C * phiFun y) := by
      rw [hr_eq]; unfold phiFun
      have h1 : (25 : ℝ) ≤ 2 * (1 - b0C) * (2 * a0C * y) ^ 3 * (1.05 : ℝ) * (1 + 3 * y) := by
        have hy3 : (11 / 18 : ℝ) ^ 3 ≤ y ^ 3 := pow_le_pow_left₀ (by norm_num) hy_ge 3
        have h13 : (1 + 3 * (11 / 18 : ℝ)) ≤ 1 + 3 * y := by linarith
        have ha : (0 : ℝ) ≤ 2 * (1 - b0C) * (2 * a0C) ^ 3 * 1.05 := by
          unfold b0C a0C; norm_num
        have hcalc : (25 : ℝ) ≤ 2 * (1 - b0C) * (2 * a0C) ^ 3 * 1.05 *
            ((11 / 18 : ℝ) ^ 3 * (1 + 3 * (11 / 18 : ℝ))) := by
          unfold b0C a0C; norm_num
        have hprod := mul_le_mul hy3 h13 (by norm_num) (by positivity)
        have hmul_a := mul_le_mul_of_nonneg_left hprod ha
        linarith [hcalc, hmul_a]
      have h2 : 2 * (1 - b0C) * (2 * a0C * y) ^ 3 * 1.05 * (1 + 3 * y) ≤
          2 * (1 - b0C) * (2 * a0C * y) ^ 3 * x0C * (1 + 3 * y) := by
        have hpos_f : 0 ≤ 2 * (1 - b0C) * (2 * a0C * y) ^ 3 * (1 + 3 * y) := by
          unfold b0C a0C; positivity
        calc 2 * (1 - b0C) * (2 * a0C * y) ^ 3 * 1.05 * (1 + 3 * y)
            = 2 * (1 - b0C) * (2 * a0C * y) ^ 3 * (1 + 3 * y) * 1.05 := by ring
          _ ≤ 2 * (1 - b0C) * (2 * a0C * y) ^ 3 * (1 + 3 * y) * x0C :=
              mul_le_mul_of_nonneg_left x0C_gt.le hpos_f
          _ = _ := by ring
      calc 25 * v ^ 3
          ≤ (2 * (1 - b0C) * (2 * a0C * y) ^ 3 * x0C * (1 + 3 * y)) * v ^ 3 :=
            mul_le_mul_of_nonneg_right (h1.trans h2) (by positivity)
        _ = 2 * (1 - b0C) * (2 * a0C * y) ^ 3 * (x0C * (max (1 - y) 0 ^ 3 * (1 + 3 * y))) := by
            simp only [v]; ring
    have hG_term : 25 * v ^ 3 ≤ 2 * (1 - b0C) * r ^ 3 * Gfun y :=
      hcoeff_lb.trans (mul_le_mul_of_nonneg_left hG_lb (by unfold b0C; positivity))
    by_cases hy34 : y ≤ 3 / 4
    · have hv_ge : 1 / 4 ≤ v := le_trans (by linarith) (le_max_left _ _)
      have : 1.5 * v ≤ 25 * v ^ 3 := by
        have hsq : (1 / 16 : ℝ) ≤ v ^ 2 := by nlinarith
        have h1 : 1.5 ≤ 25 * v ^ 2 := by linarith
        nlinarith [mul_le_mul_of_nonneg_right h1 hv_nn]
      have hvy : 1 - y ≤ v := le_max_left _ _
      linarith
    · push Not at hy34
      have h50 : 50 * v ^ 3 ≤ 2 * (1 - b0C) * r ^ 3 * Gfun y := by
        have h1 : (50 : ℝ) ≤ 2 * (1 - b0C) * (2 * a0C * y) ^ 3 * (1.05 : ℝ) * (1 + 3 * y) := by
          have hy3 : (3 / 4 : ℝ) ^ 3 ≤ y ^ 3 := pow_le_pow_left₀ (by norm_num) hy34.le 3
          have h13 : (1 + 3 * (3 / 4 : ℝ)) ≤ 1 + 3 * y := by linarith
          have ha : (0 : ℝ) ≤ 2 * (1 - b0C) * (2 * a0C) ^ 3 * 1.05 := by
            unfold b0C a0C; norm_num
          have hcalc : (50 : ℝ) ≤ 2 * (1 - b0C) * (2 * a0C) ^ 3 * 1.05 *
              ((3 / 4 : ℝ) ^ 3 * (1 + 3 * (3 / 4 : ℝ))) := by
            unfold b0C a0C; norm_num
          have hprod := mul_le_mul hy3 h13 (by norm_num) (by positivity)
          have hmul_a := mul_le_mul_of_nonneg_left hprod ha
          linarith [hcalc, hmul_a]
        have h2 : 2 * (1 - b0C) * (2 * a0C * y) ^ 3 * 1.05 * (1 + 3 * y) ≤
            2 * (1 - b0C) * (2 * a0C * y) ^ 3 * x0C * (1 + 3 * y) := by
          have hpos_f : 0 ≤ 2 * (1 - b0C) * (2 * a0C * y) ^ 3 * (1 + 3 * y) := by
            unfold b0C a0C; positivity
          calc 2 * (1 - b0C) * (2 * a0C * y) ^ 3 * 1.05 * (1 + 3 * y)
              = 2 * (1 - b0C) * (2 * a0C * y) ^ 3 * (1 + 3 * y) * 1.05 := by ring
            _ ≤ 2 * (1 - b0C) * (2 * a0C * y) ^ 3 * (1 + 3 * y) * x0C :=
                mul_le_mul_of_nonneg_left x0C_gt.le hpos_f
            _ = _ := by ring
        have hc : 50 * v ^ 3 ≤ 2 * (1 - b0C) * r ^ 3 * (x0C * phiFun y) := by
          rw [hr_eq]; unfold phiFun
          calc 50 * v ^ 3
              ≤ (2 * (1 - b0C) * (2 * a0C * y) ^ 3 * x0C * (1 + 3 * y)) * v ^ 3 :=
                mul_le_mul_of_nonneg_right (h1.trans h2) (by positivity)
            _ = 2 * (1 - b0C) * (2 * a0C * y) ^ 3 * (x0C * (max (1 - y) 0 ^ 3 * (1 + 3 * y))) := by
              simp only [v]; ring
        exact hc.trans (mul_le_mul_of_nonneg_left hG_lb (by unfold b0C; positivity))
      have hfac : 50 * v ^ 3 - 1.5 * v + 0.1 = 50 * (v - 0.1) ^ 2 * (v + 0.2) := by ring
      have hnn : 0 ≤ 50 * (v - 0.1) ^ 2 * (v + 0.2) := by positivity
      have hvy : 1 - y ≤ v := le_max_left _ _
      linarith
  have hquad : 0 < 0.82 * y ^ 2 - 1.5 * y + 0.69 := by
    nlinarith [sq_nonneg (0.82 * y - 0.75)]
  have hpos_r3 : 0 < r ^ 3 * (Fint r - Wfun u - gammaC) := by
    have : 0.82 * y ^ 2 - 1.5 * y + 0.69 ≤ D2 * y ^ 2 + 2 * (1 - b0C) * r ^ 3 * Gfun y - D0 := by
      nlinarith [sq_nonneg y]
    linarith
  have hr3_pos : 0 < r ^ 3 := by positivity
  have : 0 < Fint r - Wfun u - gammaC := (mul_pos_iff_of_pos_left hr3_pos).mp hpos_r3
  linarith

end DirichletHalfOrder
