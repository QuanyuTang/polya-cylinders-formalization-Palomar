module

public import DirichletHalfOrder.IntervalH10
public import DirichletHalfOrder.Approx
public import DirichletHalfOrder.Compact
public import DirichletHalfOrder.Path
public import DirichletHalfOrder.SectionMidpoint

/-!
# Proof of Theorem `thm:riesz` (`strict_dirichlet_half_order_riesz`)

Combines:
* `d = 1`: `IntervalH10.dirichlet_riesz_dim_one`.
* `d = m + 1 ≥ 2`, `L = 1`: `Approx.riesz_one_le_of_admissible` + `Path.path_riesz_bound` +
  `SectionMidpoint.sectionRem_pos` (via Fubini, since `|Ω| > 0` implies `|{t : |sectionSlice Ω t| > 0}| > 0`).
* General `L > 0`: scaling via `Compact.dirichletEigenvalue_smul` and
  `Spectrum.dirichletRieszMean_scale_of_eig`.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Real BigOperators Topology Pointwise

namespace DirichletHalfOrder

/-- `d = m + 1 ≥ 2`, `L = 1` strict half-order Dirichlet Riesz bound. -/
theorem strict_dirichlet_half_order_riesz_one {m : ℕ} (hm : 1 ≤ m)
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hne : Ω.Nonempty)
    (hopen : IsOpen Ω) (hfin : volume Ω < ⊤) :
    dirichletRieszMean Ω 1 <
      ENNReal.ofReal (rieszConstant (m + 1) * (volume Ω).toReal) := by
  let rem : ℝ := ((2 * Real.pi) ^ m)⁻¹ * (gammaC / 4) * ∫ t : ℝ, sectionRem m (sectionSlice Ω t)
  have hrem_int : Integrable (fun t : ℝ => sectionRem m (sectionSlice Ω t)) volume :=
    sectionRem_slice_integrable hm hopen.measurableSet hfin
  have hrem_pos : 0 < rem := by
    refine mul_pos (by unfold gammaC; positivity [Real.pi_pos]) ?_
    have hnn : ∀ t : ℝ, 0 ≤ sectionRem m (sectionSlice Ω t) := fun t => sectionRem_nonneg m _
    have hΩ_pos : 0 < volume Ω := hopen.measure_pos volume hne
    have hvol_eq : volume Ω = ∫⁻ t : ℝ, volume (sectionSlice Ω t) :=
      volume_eq_lintegral_sectionSlice hopen.measurableSet
    have hex_t : ∃ t0 : ℝ, 0 < volume (sectionSlice Ω t0) := by
      by_contra hall; push Not at hall
      have h0 : ∀ t : ℝ, volume (sectionSlice Ω t) = 0 := fun t => le_antisymm (hall t) bot_le
      simp_rw [h0, lintegral_zero] at hvol_eq
      exact hΩ_pos.ne' hvol_eq
    obtain ⟨t0, ht0_pos⟩ := hex_t
    have hpos_set : 0 < volume {t : ℝ | 0 < volume (sectionSlice Ω t)} := by
      by_contra h0; push Not at h0
      have hnull : volume {t : ℝ | 0 < volume (sectionSlice Ω t)} = 0 := le_antisymm h0 bot_le
      have hae : ∀ᵐ t ∂volume, volume (sectionSlice Ω t) = 0 := by
        rw [ae_iff]; simpa only [pos_iff_ne_zero, not_not] using hnull
      rw [lintegral_congr_ae hae, lintegral_zero] at hvol_eq
      exact hΩ_pos.ne' hvol_eq
    have hfin_ae : ∀ᵐ t ∂volume, volume (sectionSlice Ω t) < ⊤ := by
      have hlt : ∫⁻ t : ℝ, volume (sectionSlice Ω t) < ⊤ := hvol_eq ▸ hfin
      exact ae_lt_top (measurable_volume_sectionSlice hopen.measurableSet) hlt.ne
    have hpos_sub : 0 < volume {t : ℝ | 0 < sectionRem m (sectionSlice Ω t)} := by
      refine lt_of_lt_of_le hpos_set (measure_mono_ae ?_)
      filter_upwards [hfin_ae] with t ht_fin ht_pos
      exact sectionRem_pos hm (measurableSet_sectionSlice hopen.measurableSet t) ht_pos ht_fin
    exact (integral_pos_iff_support_of_nonneg hnn hrem_int).mpr
      (lt_of_lt_of_le hpos_sub (measure_mono fun _ ht => ne_of_gt ht))
  obtain ⟨B⟩ := exists_dirichletEigenbasis (by omega : 1 ≤ m + 1) hne hopen hfin
  let BΩ : ℝ := 4 * (rieszConstant (m + 1) * (volume Ω).toReal - rem)
  have hBΩ_nn : 0 ≤ BΩ := by
    have hrem_le := sectionRem_le_riesz hm hopen.measurableSet hfin
    dsimp only [BΩ, rem]; linarith
  have hle_adm : ∀ sys : AdmissibleSystem (m + 1) Ω,
      4 * (∑ i : Fin sys.N, sys.ℓ i) ≤ BΩ := by
    intro sys
    have hb := path_riesz_bound hm hopen hfin sys
    dsimp only [BΩ, rem]; linarith
  have h4R_le : ENNReal.ofReal 4 * dirichletRieszMean Ω 1 ≤ ENNReal.ofReal BΩ :=
    riesz_one_le_of_admissible hopen B hBΩ_nn hle_adm
  have hC_pos : 0 < rieszConstant (m + 1) * (volume Ω).toReal := by
    have h1 : 0 < (volume Ω).toReal :=
      ENNReal.toReal_pos (hopen.measure_pos volume hne).ne' hfin.ne
    have h2 : 0 < rieszConstant (m + 1) := by
      unfold rieszConstant weylConstant unitBallVolume
      have hb : 0 < volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (m + 1 + 1))) 1) :=
        Metric.isOpen_ball.measure_pos volume ⟨0, Metric.mem_ball_self zero_lt_one⟩
      have hf : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (m + 1 + 1))) 1) < ⊤ :=
        measure_ball_lt_top
      have hvp := ENNReal.toReal_pos hb.ne' hf.ne
      positivity [Real.pi_pos]
    exact mul_pos h2 h1
  have hBΩ_lt : BΩ < 4 * (rieszConstant (m + 1) * (volume Ω).toReal) := by
    dsimp only [BΩ]; linarith
  have h4R_lt : ENNReal.ofReal 4 * dirichletRieszMean Ω 1 <
      ENNReal.ofReal 4 * ENNReal.ofReal (rieszConstant (m + 1) * (volume Ω).toReal) := by
    refine lt_of_le_of_lt h4R_le ?_
    rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hBΩ_lt
  exact (ENNReal.mul_lt_mul_iff_right (by norm_num) ENNReal.ofReal_ne_top).mp h4R_lt

/-- **Theorem `thm:riesz` (strict half-order Dirichlet Riesz inequality):**
for every `d ≥ 1`, nonempty open `Ω ⊂ ℝ^d` of finite measure, and `L > 0`,
`R_Ω(L) < C_d |Ω| L^{(d+1)/2}`. -/
theorem strict_dirichlet_half_order_riesz_main (d : ℕ) (hd : 1 ≤ d)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (hne : Ω.Nonempty)
    (hopen : IsOpen Ω) (hfin : volume Ω < ⊤) (L : ℝ) (hL : 0 < L) :
    dirichletRieszMean Ω L <
      ENNReal.ofReal (rieszConstant d * (volume Ω).toReal * L ^ (((d : ℝ) + 1) / 2)) := by
  by_cases hd1 : d = 1
  · subst hd1; simpa using dirichlet_riesz_dim_one hne hopen hfin hL
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
    have hm : 1 ≤ m := by omega
    let s : ℝ := Real.sqrt L
    have hs : 0 < s := Real.sqrt_pos.mpr hL
    let sΩ : Set (EuclideanSpace ℝ (Fin (m + 1))) := (s • ·) '' Ω
    have hsΩ_ne : sΩ.Nonempty := hne.image _
    have hsΩ_open : IsOpen sΩ := (Homeomorph.smulOfNeZero s hs.ne').isOpenMap Ω hopen
    have hsΩ_vol : volume sΩ = ENNReal.ofReal (s ^ (m + 1)) * volume Ω := by
      change volume (s • Ω) = ENNReal.ofReal (s ^ (m + 1)) * volume Ω
      rw [MeasureTheory.Measure.addHaar_smul volume s Ω]
      simp [abs_of_pos hs, Module.finrank_fin_fun]
    have hsΩ_fin : volume sΩ < ⊤ := by
      rw [hsΩ_vol]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin
    have hscale_eig : ∀ k : ℕ, 1 ≤ k →
        dirichletEigenvalue sΩ k = ENNReal.ofReal (L⁻¹) * dirichletEigenvalue Ω k := fun k _ => by
      have h := dirichletEigenvalue_smul (O := Ω) hs k
      have hpow : s ^ (-2 : ℝ) = L⁻¹ := by
        dsimp only [s]; rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hL.le]
        norm_num [Real.rpow_neg_one]
      rwa [hpow] at h
    have hscale_R := dirichletRieszMean_scale_of_eig hL hscale_eig
    have h1 := strict_dirichlet_half_order_riesz_one hm hsΩ_ne hsΩ_open hsΩ_fin
    have hvol_real : (volume sΩ).toReal = L ^ (((m + 1 : ℕ) : ℝ) / 2) * (volume Ω).toReal := by
      rw [hsΩ_vol, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hs.le _)]
      congr 1; dsimp only [s]
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast _ (m + 1), ← Real.rpow_mul hL.le]
      congr 1; ring
    have hR_eq : ENNReal.ofReal (s) * ENNReal.ofReal (rieszConstant (m + 1) * (volume sΩ).toReal) =
        ENNReal.ofReal (rieszConstant (m + 1) * (volume Ω).toReal *
          L ^ ((((m + 1 : ℕ) : ℝ) + 1) / 2)) := by
      rw [← ENNReal.ofReal_mul hs.le, hvol_real]
      congr 1
      have hpow : s * L ^ (((m + 1 : ℕ) : ℝ) / 2) = L ^ ((((m + 1 : ℕ) : ℝ) + 1) / 2) := by
        dsimp only [s]; rw [Real.sqrt_eq_rpow, ← Real.rpow_add hL]
        congr 1; ring
      rw [← hpow]; ring
    rw [hscale_R, ← hR_eq]
    exact (ENNReal.mul_lt_mul_iff_right (ENNReal.ofReal_pos.mpr hs).ne' ENNReal.ofReal_ne_top).mpr h1

end DirichletHalfOrder
