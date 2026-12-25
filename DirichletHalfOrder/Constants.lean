module

public import Mathlib
public import DirichletHalfOrder.Defs

/-!
# Constants, ball volume formulas, and rational bounds

This module proves:
* `unitBallVolume_eq`: `ω_n = π^{n/2} / Γ(1 + n/2)` (`lem:const`).
* `unitBallVolume_pos`, `weylConstant_pos`, `rieszConstant_pos`.
* `rieszConstant_eq_div`: `C_d = ω_{d+1} / (2 (2π)^d)`.
* `rieszConstant_eq_gamma`: `C_d = Γ(3/2) / ((4π)^{d/2} Γ((d+3)/2))`.
* `rieszConstant_one`: `C_1 = 1/4` (`lem:const`).
* `integral_posPart_sub_sq`: `∫_{ℝ^m} (1 - |ξ|²)_+ d̄ξ = 4 C_{m+1}` (`lem:const`).
* `pi_gt_31415`, `pi_lt_31416`, `log_two_gt`, `log_two_lt`, `log_11_9_pos`, `log_11_9_lt`,
  `four_omega_div_pi_sub_one_pos`, `four_omega_div_pi_sub_one_lt` (`lem:rat`).
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Real

namespace DirichletHalfOrder

/-- Explicit formula for the volume of the open unit ball in `ℝⁿ`:
`ω_n = π^{n/2} / Γ(1 + n/2)`. -/
theorem unitBallVolume_eq (n : ℕ) :
    unitBallVolume n = Real.pi ^ ((n : ℝ) / 2) / Real.Gamma (1 + (n : ℝ) / 2) := by
  by_cases hn : n = 0
  · subst hn
    have : Metric.ball (0 : EuclideanSpace ℝ (Fin 0)) 1 = Set.univ := by
      ext x; simp [Subsingleton.elim x 0]
    unfold unitBallVolume
    rw [this]
    have huniv : (volume (Set.univ : Set (EuclideanSpace ℝ (Fin 0)))) = 1 := by
      have h := (PiLp.volume_preserving_toLp (ι := Fin 0)).measure_preimage
        (s := Set.univ) MeasurableSet.univ.nullMeasurableSet
      rw [Set.preimage_univ] at h
      rw [← h, show (Set.univ : Set (Fin 0 → ℝ)) =
          Set.pi Set.univ fun _ : Fin 0 => (Set.univ : Set ℝ) by simp]
      change Measure.pi (fun _ : Fin 0 => (volume : Measure ℝ))
        (Set.pi Set.univ fun _ : Fin 0 => (Set.univ : Set ℝ)) = 1
      rw [Measure.pi_pi]; simp
    simp [huniv, Real.Gamma_one]
  · have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
    unfold unitBallVolume
    rw [EuclideanSpace.volume_ball]
    have hG_pos : 0 < Real.Gamma (↑n / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
    have hsq : Real.sqrt Real.pi ^ n = Real.pi ^ ((n : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le]
      congr 1; ring
    simp only [Fintype.card_fin, ENNReal.ofReal_one, one_pow, one_mul,
      ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.sqrt Real.pi ^ n / Real.Gamma (↑n / 2 + 1))]
    rw [hsq, show (n : ℝ) / 2 + 1 = 1 + (n : ℝ) / 2 by ring]

theorem unitBallVolume_pos (n : ℕ) : 0 < unitBallVolume n := by
  rw [unitBallVolume_eq]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hg : 0 < Real.Gamma (1 + (n : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
  positivity

theorem weylConstant_pos (n : ℕ) : 0 < weylConstant n := by
  unfold weylConstant
  have h1 := unitBallVolume_pos n
  have h2 := Real.pi_pos
  positivity

theorem rieszConstant_pos (d : ℕ) : 0 < rieszConstant d :=
  mul_pos Real.pi_pos (weylConstant_pos (d + 1))

theorem rieszConstant_eq_div (d : ℕ) :
    rieszConstant d = unitBallVolume (d + 1) / (2 * (2 * Real.pi) ^ d) := by
  unfold rieszConstant weylConstant
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  rw [pow_succ]
  field_simp [hpi]

theorem rieszConstant_eq_gamma (d : ℕ) :
    rieszConstant d =
      Real.Gamma (3 / 2) / ((4 * Real.pi) ^ ((d : ℝ) / 2) * Real.Gamma (((d : ℝ) + 3) / 2)) := by
  rw [rieszConstant_eq_div, unitBallVolume_eq]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hG32 : Real.Gamma (3 / 2 : ℝ) = Real.sqrt Real.pi / 2 := by
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num,
      Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
    ring
  rw [hG32]
  have harg : 1 + ((d + 1 : ℕ) : ℝ) / 2 = ((d : ℝ) + 3) / 2 := by push_cast; ring
  rw [harg]
  have hG : Real.Gamma (((d : ℝ) + 3) / 2) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hnum : Real.pi ^ (((d + 1 : ℕ) : ℝ) / 2) =
      Real.pi ^ ((d : ℝ) / 2) * Real.sqrt Real.pi := by
    rw [show ((d + 1 : ℕ) : ℝ) / 2 = (d : ℝ) / 2 + 1 / 2 by push_cast; ring,
      Real.rpow_add hpi, ← Real.sqrt_eq_rpow]
  have h4pi : (4 * Real.pi) ^ ((d : ℝ) / 2) = (2 : ℝ) ^ d * Real.pi ^ ((d : ℝ) / 2) := by
    rw [Real.mul_rpow (by positivity) hpi.le]
    congr 1
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by positivity)]
    have : (2 : ℝ) * ((d : ℝ) / 2) = (d : ℝ) := by ring
    rw [this, Real.rpow_natCast]
  have hden : (2 * Real.pi) ^ d =
      (2 : ℝ) ^ d * (Real.pi ^ ((d : ℝ) / 2) * Real.pi ^ ((d : ℝ) / 2)) := by
    rw [mul_pow, ← Real.rpow_add hpi, show (d : ℝ) / 2 + (d : ℝ) / 2 = (d : ℝ) by ring,
      Real.rpow_natCast]
  rw [hnum, h4pi, hden]
  have hpi_pow : Real.pi ^ ((d : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hpi _).ne'
  have h2_pow : (2 : ℝ) ^ d ≠ 0 := by positivity
  field_simp [hG, hpi_pow, h2_pow]

/-- `C_1 = 1 / 4`. -/
theorem rieszConstant_one : rieszConstant 1 = 1 / 4 := by
  rw [rieszConstant_eq_div]
  have hvol : unitBallVolume 2 = Real.pi := by
    rw [unitBallVolume_eq]
    norm_num [Real.Gamma_add_one, Real.Gamma_one]
  rw [hvol]
  field_simp [Real.pi_pos.ne']
  ring

/-- Isometric identification `WithLp 2 (ℝ^m × ℝ^2) ≃ₗᵢ[ℝ] ℝ^{m+2}`. -/
def prodTwoEquiv (m : ℕ) :
    WithLp 2 (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin 2)) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin (m + 2)) :=
  { toFun := fun pz => WithLp.toLp 2 (fun k : Fin (m + 2) =>
      match finSumFinEquiv.symm k with
      | Sum.inl i => pz.fst i
      | Sum.inr j => pz.snd j)
    invFun := fun x => WithLp.toLp 2
      (WithLp.toLp 2 (fun i : Fin m => x (finSumFinEquiv (Sum.inl i))),
       WithLp.toLp 2 (fun j : Fin 2 => x (finSumFinEquiv (Sum.inr j))))
    left_inv := fun pz => by
      apply (WithLp.equiv 2 (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin 2))).injective
      ext k <;> simp
    right_inv := fun x => by
      ext k
      cases h : finSumFinEquiv.symm k with
      | inl i =>
        have : finSumFinEquiv (Sum.inl i) = k := by
          simpa [h] using finSumFinEquiv.apply_symm_apply k
        dsimp only; rw [h]; exact congrArg (fun t => x.ofLp t) this
      | inr j =>
        have : finSumFinEquiv (Sum.inr j) = k := by
          simpa [h] using finSumFinEquiv.apply_symm_apply k
        dsimp only; rw [h]; exact congrArg (fun t => x.ofLp t) this
    map_add' := fun a b => by
      ext k; simp only [PiLp.add_apply]; cases finSumFinEquiv.symm k <;> rfl
    map_smul' := fun c a => by
      ext k; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
      cases finSumFinEquiv.symm k <;> rfl
    norm_map' := fun pz => by
      have hsq : ‖WithLp.toLp 2 (fun k : Fin (m + 2) =>
          match finSumFinEquiv.symm k with
          | Sum.inl i => pz.fst i
          | Sum.inr j => pz.snd j)‖ ^ 2 = ‖pz‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, ← finSumFinEquiv.sum_comp, Fintype.sum_sum_type,
          WithLp.prod_norm_sq_eq_of_L2, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        simp
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq }

/-- `∫_{ℝ^m} (1 - |ξ|²)_+ d̄ξ = 4 C_{m+1}` (Lemma `lem:const`). -/
theorem integral_posPart_sub_sq (m : ℕ) :
    ((2 * Real.pi) ^ m)⁻¹ * ∫ ξ : EuclideanSpace ℝ (Fin m), max (1 - ‖ξ‖ ^ 2) 0 =
      4 * rieszConstant (m + 1) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have : Nonempty (Fin (m + 2)) := ⟨⟨0, by omega⟩⟩
  set S : Set (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin 2)) :=
    {pz | ‖pz.1‖ ^ 2 + ‖pz.2‖ ^ 2 < 1}
  have hS_meas : MeasurableSet S :=
    (isOpen_lt ((continuous_fst.norm.pow 2).add (continuous_snd.norm.pow 2))
      continuous_const).measurableSet
  have hS_slice : ∀ p : EuclideanSpace ℝ (Fin m),
      (volume (Prod.mk p ⁻¹' S)).toReal = Real.pi * max (1 - ‖p‖ ^ 2) 0 := by
    intro p
    by_cases hp : ‖p‖ ^ 2 < 1
    · have hsub : 0 < 1 - ‖p‖ ^ 2 := sub_pos.mpr hp
      have heq : Prod.mk p ⁻¹' S =
          Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt (1 - ‖p‖ ^ 2)) := by
        ext z
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, S, Metric.mem_ball, dist_zero_right]
        exact ⟨fun hz => (Real.lt_sqrt (norm_nonneg z)).mpr (by linarith),
          fun hz => by linarith [(Real.lt_sqrt (norm_nonneg z)).mp hz]⟩
      rw [heq, EuclideanSpace.volume_ball]
      have hG2 : Real.Gamma ((2 : ℕ) / 2 + 1 : ℝ) = 1 := by
        norm_num [Real.Gamma_add_one, Real.Gamma_one]
      have hsq2 : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt hpi.le
      simp only [Fintype.card_fin, hG2, div_one, hsq2,
        ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt hsub.le,
        ← ENNReal.ofReal_mul hsub.le,
        ENNReal.toReal_ofReal (mul_nonneg hsub.le hpi.le)]
      rw [max_eq_left hsub.le]; ring
    · have hge : 1 ≤ ‖p‖ ^ 2 := le_of_not_gt hp
      have heq : Prod.mk p ⁻¹' S = ∅ := by
        ext z
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, S, Set.mem_empty_iff_false, iff_false, not_lt]
        nlinarith [sq_nonneg ‖z‖]
      rw [heq, measure_empty, ENNReal.toReal_zero, max_eq_right (by linarith), mul_zero]
  have hS_vol : (volume S).toReal = unitBallVolume (m + 2) := by
    let e : (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin 2)) ≃ᵐ
        EuclideanSpace ℝ (Fin (m + 2)) :=
      (MeasurableEquiv.toLp 2 (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin 2))).trans
        (prodTwoEquiv m).toHomeomorph.toMeasurableEquiv
    have hmp : MeasurePreserving e volume volume :=
      (WithLp.volume_preserving_symm_measurableEquiv_toLp_prod
        (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin 2))).symm.trans
        (prodTwoEquiv m).measurePreserving
    have hpre : e ⁻¹' Metric.ball (0 : EuclideanSpace ℝ (Fin (m + 2))) 1 = S := by
      ext ⟨p, z⟩
      simp only [Set.mem_preimage, Metric.mem_ball, dist_zero_right, e, S, Set.mem_ofPred_eq]
      change ‖prodTwoEquiv m (WithLp.toLp 2 (p, z))‖ < 1 ↔ ‖p‖ ^ 2 + ‖z‖ ^ 2 < 1
      rw [(prodTwoEquiv m).norm_map]
      have hsq : ‖WithLp.toLp 2 (p, z)‖ ^ 2 = ‖p‖ ^ 2 + ‖z‖ ^ 2 := WithLp.prod_norm_sq_eq_of_L2 _
      constructor
      · intro h; nlinarith [norm_nonneg (WithLp.toLp 2 (p, z))]
      · intro h; nlinarith [norm_nonneg (WithLp.toLp 2 (p, z))]
    rw [← hpre, hmp.measure_preimage_equiv]; rfl
  have htonelli : volume S = ∫⁻ p : EuclideanSpace ℝ (Fin m),
      ENNReal.ofReal (Real.pi * max (1 - ‖p‖ ^ 2) 0) := by
    rw [show (volume : Measure (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin 2))) =
      volume.prod volume from rfl]
    rw [Measure.prod_apply hS_meas]
    congr 1; funext p
    rw [← hS_slice p, ENNReal.ofReal_toReal]
    by_cases hp : ‖p‖ ^ 2 < 1
    · have : Prod.mk p ⁻¹' S =
          Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt (1 - ‖p‖ ^ 2)) := by
        ext z
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, S, Metric.mem_ball, dist_zero_right]
        exact ⟨fun hz => (Real.lt_sqrt (norm_nonneg z)).mpr (by linarith),
          fun hz => by linarith [(Real.lt_sqrt (norm_nonneg z)).mp hz]⟩
      rw [this]; exact measure_ball_lt_top.ne
    · have hge : 1 ≤ ‖p‖ ^ 2 := le_of_not_gt hp
      have : Prod.mk p ⁻¹' S = ∅ := by
        ext z; simp only [Set.mem_preimage, Set.mem_ofPred_eq, S, Set.mem_empty_iff_false, iff_false, not_lt]
        nlinarith [sq_nonneg ‖z‖]
      rw [this, measure_empty]; exact ENNReal.zero_ne_top
  have hint_pos : Integrable (fun p : EuclideanSpace ℝ (Fin m) => max (1 - ‖p‖ ^ 2) 0) volume := by
    refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · exact (continuous_const.sub (continuous_norm.pow 2)).max continuous_const
    · refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 1) ?_
      intro p hp
      simp only [Function.mem_support, ne_eq, max_eq_right_iff, not_le] at hp
      simp only [Metric.mem_closedBall, dist_zero_right]
      nlinarith [norm_nonneg p]
  have hpi_int : Real.pi * ∫ p : EuclideanSpace ℝ (Fin m), max (1 - ‖p‖ ^ 2) 0 =
      unitBallVolume (m + 2) := by
    rw [← integral_const_mul,
      integral_eq_lintegral_of_nonneg_ae
        (Eventually.of_forall fun p => mul_nonneg hpi.le (le_max_right _ _))
        (hint_pos.const_mul Real.pi).aestronglyMeasurable,
      ← htonelli, hS_vol]
  rw [rieszConstant_eq_div, show m + 1 + 1 = m + 2 from rfl, pow_succ]
  have h2pi : (2 * Real.pi) ^ m ≠ 0 := by positivity
  field_simp [hpi.ne', h2pi]
  linarith [hpi_int]

/-! ### Rational bounds (`lem:rat`) -/

theorem pi_gt_31415 : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4

theorem pi_lt_31416 : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4

private lemma log_one_add_div_one_sub_bounds {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    2 * ∑ j ∈ Finset.range 6, x ^ (2 * j + 1) / (2 * j + 1 : ℝ) <
      Real.log ((1 + x) / (1 - x)) ∧
    Real.log ((1 + x) / (1 - x)) <
      2 * ∑ j ∈ Finset.range 6, x ^ (2 * j + 1) / (2 * j + 1 : ℝ) +
        2 * x ^ 13 / (13 * (1 - x ^ 2)) := by
  let g : ℝ → ℝ := fun t => Real.log ((1 + t) / (1 - t))
  let B : ℝ → ℝ := fun t => 2 * ∑ j ∈ Finset.range 6, t ^ (2 * j + 1) / (2 * j + 1 : ℝ)
  have hg_deriv : ∀ t ∈ Set.Icc (0 : ℝ) x, HasDerivAt g (2 / (1 - t ^ 2)) t := by
    intro t ht
    have h1 : 0 < 1 + t := by linarith [ht.1]
    have h2 : 0 < 1 - t := by linarith [ht.2, hx1]
    have hd : HasDerivAt (fun s => (1 + s) / (1 - s))
        ((1 * (1 - t) - (1 + t) * (-1)) / (1 - t) ^ 2) t :=
      ((hasDerivAt_id t).const_add 1).div ((hasDerivAt_id t).const_sub 1) h2.ne'
    have hcomp := hd.log (div_pos h1 h2).ne'
    convert hcomp using 1
    have hden : 1 - t ^ 2 ≠ 0 := by nlinarith [ht.1, ht.2, hx1]
    field_simp [h1.ne', h2.ne', hden]
    ring
  have hB_deriv : ∀ t : ℝ, HasDerivAt B (2 * ∑ j ∈ Finset.range 6, t ^ (2 * j)) t := by
    intro t
    have hs : HasDerivAt (fun s => ∑ j ∈ Finset.range 6, s ^ (2 * j + 1) / (2 * j + 1 : ℝ))
        (∑ j ∈ Finset.range 6, t ^ (2 * j)) t := by
      have := HasDerivAt.fun_sum (u := Finset.range 6) (x := t)
        (A := fun j s => s ^ (2 * j + 1) / (2 * j + 1 : ℝ))
        (A' := fun j => t ^ (2 * j)) (fun j _ => by
          have hd := ((hasDerivAt_pow (2 * j + 1) t).div_const (2 * j + 1 : ℝ))
          convert hd using 1
          have hne : ((2 * j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          field_simp [hne]
          push_cast; ring)
      convert this using 1
    exact hs.const_mul 2
  have hrem_eq : ∀ t : ℝ, 1 - t ^ 2 ≠ 0 →
      2 / (1 - t ^ 2) - 2 * ∑ j ∈ Finset.range 6, t ^ (2 * j) =
        2 * t ^ 12 / (1 - t ^ 2) := by
    intro t ht
    have hgeom : (1 - t ^ 2) * ∑ j ∈ Finset.range 6, (t ^ 2) ^ j = 1 - (t ^ 2) ^ 6 := by
      have := geom_sum_mul (t ^ 2) 6
      linarith
    have hpow : ∀ j, (t ^ 2) ^ j = t ^ (2 * j) := fun j => by rw [← pow_mul]
    simp_rw [hpow] at hgeom
    have h12 : t ^ (2 * 6) = t ^ 12 := by norm_num
    rw [h12] at hgeom
    field_simp [ht]
    nlinarith [hgeom]
  have hd_diff : ∀ t ∈ Set.Icc (0 : ℝ) x,
      HasDerivAt (fun s => g s - B s) (2 * t ^ 12 / (1 - t ^ 2)) t := fun t ht => by
    have hne : 1 - t ^ 2 ≠ 0 := by nlinarith [ht.1, ht.2, hx1]
    convert (hg_deriv t ht).sub (hB_deriv t) using 1
    exact (hrem_eq t hne).symm
  have hcont_rem : ContinuousOn (fun t : ℝ => 2 * t ^ 12 / (1 - t ^ 2)) (Set.Icc 0 x) :=
    (continuous_const.mul (continuous_pow 12)).continuousOn.div
      (continuous_const.sub (continuous_pow 2)).continuousOn
      (fun t ht => by nlinarith [ht.1, ht.2, hx1])
  have hftc : ∫ t in (0 : ℝ)..x, 2 * t ^ 12 / (1 - t ^ 2) = g x - B x := by
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht => hd_diff t (by rwa [Set.uIcc_of_le hx0.le] at ht))
      (hcont_rem.intervalIntegrable_of_Icc hx0.le)
    simp only [g, B, add_zero, sub_zero, div_one, Real.log_one] at this
    have hB0 : ∑ j ∈ Finset.range 6, (0 : ℝ) ^ (2 * j + 1) / (2 * j + 1 : ℝ) = 0 :=
      Finset.sum_eq_zero fun j _ => by simp [zero_pow (Nat.succ_ne_zero _)]
    rw [hB0, mul_zero, sub_zero, sub_zero] at this
    exact this
  constructor
  · have hpos : 0 < ∫ t in (0 : ℝ)..x, 2 * t ^ 12 / (1 - t ^ 2) := by
      refine intervalIntegral.integral_pos hx0 hcont_rem (fun t ht => ?_) ⟨x, ⟨hx0.le, le_rfl⟩, ?_⟩
      · have hden : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2, hx1]
        positivity
      · have hden : 0 < 1 - x ^ 2 := by nlinarith [hx0, hx1]
        positivity
    linarith
  · have hle : ∫ t in (0 : ℝ)..x, 2 * t ^ 12 / (1 - t ^ 2) <
        ∫ t in (0 : ℝ)..x, 2 * t ^ 12 / (1 - x ^ 2) := by
      refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hx0 hcont_rem
        ((continuous_const.mul (continuous_pow 12)).continuousOn.div_const _)
        (fun t ht => ?_) ⟨x / 2, ⟨by linarith, by linarith⟩, ?_⟩
      · have hd1 : 0 < 1 - x ^ 2 := by nlinarith [hx0, hx1]
        have hd2 : 1 - x ^ 2 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
        exact div_le_div_of_nonneg_left (by positivity) hd1 hd2
      · have hd1 : 0 < 1 - x ^ 2 := by nlinarith [hx0, hx1]
        have hd2 : 1 - x ^ 2 < 1 - (x / 2) ^ 2 := by nlinarith [hx0]
        exact div_lt_div_of_pos_left (by positivity) hd1 hd2
    have hval : ∫ t in (0 : ℝ)..x, 2 * t ^ 12 / (1 - x ^ 2) =
        2 * x ^ 13 / (13 * (1 - x ^ 2)) := by
      have hderiv : ∀ t : ℝ, HasDerivAt (fun s => 2 * s ^ 13 / (13 * (1 - x ^ 2)))
          (2 * t ^ 12 / (1 - x ^ 2)) t := fun t => by
        have := ((hasDerivAt_pow 13 t).const_mul 2).div_const (13 * (1 - x ^ 2))
        convert this using 1
        have hden : 1 - x ^ 2 ≠ 0 := by nlinarith [hx0, hx1]
        field_simp [hden]; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t)
        (((continuous_const.mul (continuous_pow 12)).div_const _).intervalIntegrable _ _)]
      norm_num
    linarith

theorem log_two_gt : (0.6931 : ℝ) < Real.log 2 := by
  have h := (log_one_add_div_one_sub_bounds (x := 1 / 3) (by norm_num) (by norm_num)).1
  rw [show ((1 : ℝ) + 1 / 3) / (1 - 1 / 3) = 2 by norm_num] at h
  have hval : (0.6931 : ℝ) < 2 * ∑ j ∈ Finset.range 6, (1 / 3 : ℝ) ^ (2 * j + 1) / (2 * j + 1 : ℝ) := by
    norm_num [Finset.sum_range_succ]
  linarith

theorem log_two_lt : Real.log 2 < (0.6932 : ℝ) := by
  have h := (log_one_add_div_one_sub_bounds (x := 1 / 3) (by norm_num) (by norm_num)).2
  rw [show ((1 : ℝ) + 1 / 3) / (1 - 1 / 3) = 2 by norm_num] at h
  have hval : 2 * ∑ j ∈ Finset.range 6, (1 / 3 : ℝ) ^ (2 * j + 1) / (2 * j + 1 : ℝ) +
      2 * (1 / 3 : ℝ) ^ 13 / (13 * (1 - (1 / 3 : ℝ) ^ 2)) < (0.6932 : ℝ) := by
    norm_num [Finset.sum_range_succ]
  linarith

theorem log_11_9_pos : (0 : ℝ) < Real.log (11 / 9) :=
  Real.log_pos (by norm_num)

theorem log_11_9_lt : Real.log (11 / 9) < (0.2007 : ℝ) := by
  have h := (log_one_add_div_one_sub_bounds (x := 1 / 10) (by norm_num) (by norm_num)).2
  rw [show ((1 : ℝ) + 1 / 10) / (1 - 1 / 10) = 11 / 9 by norm_num] at h
  have hval : 2 * ∑ j ∈ Finset.range 6, (1 / 10 : ℝ) ^ (2 * j + 1) / (2 * j + 1 : ℝ) +
      2 * (1 / 10 : ℝ) ^ 13 / (13 * (1 - (1 / 10 : ℝ) ^ 2)) < (0.2007 : ℝ) := by
    norm_num [Finset.sum_range_succ]
  linarith

theorem four_omega_div_pi_sub_one_pos : (0 : ℝ) < 4 * (17 / 16 : ℝ) / Real.pi - 1 := by
  have hpi := pi_lt_31416
  have hpos : 0 < Real.pi := Real.pi_pos
  have : 1 < 4 * (17 / 16 : ℝ) / Real.pi := (one_lt_div hpos).mpr (by linarith)
  linarith

theorem four_omega_div_pi_sub_one_lt : 4 * (17 / 16 : ℝ) / Real.pi - 1 < 2 * (3 / 17 : ℝ) := by
  have hpi := pi_gt_31415
  have hpos : 0 < Real.pi := Real.pi_pos
  have : 4 * (17 / 16 : ℝ) / Real.pi < 1 + 2 * (3 / 17 : ℝ) :=
    (div_lt_iff₀ hpos).mpr (by linarith)
  linarith

end DirichletHalfOrder
