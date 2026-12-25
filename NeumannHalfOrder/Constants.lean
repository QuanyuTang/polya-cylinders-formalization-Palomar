module

public import Mathlib
public import NeumannHalfOrder.Defs

/-!
# Semiclassical constants, ball sections, and strict 1D Riesz sum

This module proves (completely sorry-free):
* `unitBallVolume_eq`: `ω_s = π^{s/2} / Γ(1 + s/2)`.
* `semiclassicalConstant_zero`: `L^{cl}_{0, s} = ω_s / (2π)^s` (Lemma `lem:constants`).
* `semiclassicalConstant_half`: `L^{cl}_{1/2, d} = π L^{cl}_{0, d+1}` (Lemma `lem:constants`).
* `semiclassicalConstant_half_one`: `L^{cl}_{1/2, 1} = 1/4` (Lemma `lem:constants`).
* `quarter_semiclassicalConstant_one`: `(1/4) L^{cl}_{1, n} = L^{cl}_{1/2, n+1}` (Lemma `lem:constants`).
* `integral_posPart_sub_sq`: `(1 / (4 (2π)^n)) ∫_{ℝ^n} (L - |p|²)_+ dp = L^{cl}_{1/2, n+1} L^{1 + n/2}`
  for `n ≥ 0` and `L > 0` (equation `eq:ball`).
* `interval_riesz_gt`: `∑_{r ∈ ℕ} √((L - (π r / ℓ)²)_+) > ℓ L / 4` for `ℓ, L > 0` (Lemma `lem:left`).
* `card_nat_lt_eq_ceil`: `#{r ∈ ℕ : r < x} = ⌈x⌉₊` for `x > 0` (Lemma `lem:ceil`).
* `unitBallVolume_pos` and `semiclassicalConstant_pos`: positivity helpers.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Real

namespace NeumannHalfOrder

/-- Explicit formula for the volume of the open unit ball in `ℝ^s`:
`ω_s = π^{s/2} / Γ(1 + s/2)`. -/
theorem unitBallVolume_eq (s : ℕ) :
    unitBallVolume s = Real.pi ^ ((s : ℝ) / 2) / Real.Gamma (1 + (s : ℝ) / 2) := by
  by_cases hs : s = 0
  · subst hs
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
  · have : Nonempty (Fin s) := ⟨⟨0, Nat.pos_of_ne_zero hs⟩⟩
    unfold unitBallVolume
    rw [EuclideanSpace.volume_ball]
    have hG_pos : 0 < Real.Gamma (↑s / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
    have hsq : Real.sqrt Real.pi ^ s = Real.pi ^ ((s : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le]
      congr 1; ring
    simp only [Fintype.card_fin, ENNReal.ofReal_one, one_pow, one_mul,
      ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.sqrt Real.pi ^ s / Real.Gamma (↑s / 2 + 1))]
    rw [hsq, show (s : ℝ) / 2 + 1 = 1 + (s : ℝ) / 2 by ring]

theorem unitBallVolume_pos (s : ℕ) : 0 < unitBallVolume s := by
  rw [unitBallVolume_eq]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hg : 0 < Real.Gamma (1 + (s : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
  positivity

theorem semiclassicalConstant_pos {γ : ℝ} (hγ : 0 ≤ γ) (s : ℕ) :
    0 < semiclassicalConstant γ s := by
  unfold semiclassicalConstant
  have h1 : 0 < Real.Gamma (1 + γ) := Real.Gamma_pos_of_pos (by linarith)
  have h2 : 0 < Real.Gamma (1 + γ + (s : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
  have h3 : 0 < (4 * Real.pi) ^ ((s : ℝ) / 2) := Real.rpow_pos_of_pos (by positivity) _
  positivity

/-- `L^{cl}_{0, s} = ω_s / (2π)^s`. -/
theorem semiclassicalConstant_zero (s : ℕ) :
    semiclassicalConstant 0 s = unitBallVolume s / (2 * Real.pi) ^ s := by
  rw [semiclassicalConstant, unitBallVolume_eq]
  simp only [add_zero, Real.Gamma_one]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hg : Real.Gamma (1 + (s : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have h4pi : (4 * Real.pi) ^ ((s : ℝ) / 2) = (2 : ℝ) ^ s * Real.pi ^ ((s : ℝ) / 2) := by
    rw [Real.mul_rpow (by positivity) hpi.le]
    congr 1
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by positivity)]
    have : (2 : ℝ) * ((s : ℝ) / 2) = (s : ℝ) := by ring
    rw [this, Real.rpow_natCast]
  rw [h4pi, mul_pow, show (2 : ℝ) ^ s * Real.pi ^ s =
      (2 : ℝ) ^ s * (Real.pi ^ ((s : ℝ) / 2) * Real.pi ^ ((s : ℝ) / 2)) by
    congr 1
    rw [← Real.rpow_add hpi, show (s : ℝ) / 2 + (s : ℝ) / 2 = (s : ℝ) by ring, Real.rpow_natCast]]
  field_simp [hg, (Real.rpow_pos_of_pos hpi ((s : ℝ) / 2)).ne']

/-- `L^{cl}_{1/2, d} = π L^{cl}_{0, d+1}`. -/
theorem semiclassicalConstant_half (d : ℕ) :
    semiclassicalConstant (1 / 2) d = Real.pi * semiclassicalConstant 0 (d + 1) := by
  unfold semiclassicalConstant
  have hpi : 0 < Real.pi := Real.pi_pos
  have hG32 : Real.Gamma (1 + 1 / 2 : ℝ) = Real.sqrt Real.pi / 2 := by
    rw [show (1 : ℝ) + 1 / 2 = 1 / 2 + 1 by norm_num,
      Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
    ring
  rw [hG32, show (1 : ℝ) + 0 = 1 by norm_num, Real.Gamma_one]
  have harg : (1 : ℝ) + 1 / 2 + (d : ℝ) / 2 = 1 + ((d + 1 : ℕ) : ℝ) / 2 := by
    push_cast; ring
  rw [harg]
  have hg : Real.Gamma (1 + ((d + 1 : ℕ) : ℝ) / 2) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hpow : (4 * Real.pi) ^ (((d + 1 : ℕ) : ℝ) / 2) =
      (4 * Real.pi) ^ ((d : ℝ) / 2) * (2 * Real.sqrt Real.pi) := by
    rw [show ((d + 1 : ℕ) : ℝ) / 2 = (d : ℝ) / 2 + 1 / 2 by push_cast; ring,
      Real.rpow_add (by positivity)]
    congr 1
    rw [← Real.sqrt_eq_rpow, Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by norm_num]
  rw [hpow]
  have hsqrt : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr hpi).ne'
  have hpow_ne : (4 * Real.pi) ^ ((d : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
  have hsq : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt hpi.le
  field_simp [hg, hsqrt, hpow_ne]
  rw [hsq]

/-- `L^{cl}_{1/2, 1} = 1 / 4`. -/
theorem semiclassicalConstant_half_one :
    semiclassicalConstant (1 / 2) 1 = 1 / 4 := by
  rw [semiclassicalConstant_half, semiclassicalConstant_zero]
  have hvol : unitBallVolume 2 = Real.pi := by
    rw [unitBallVolume_eq]
    norm_num [Real.Gamma_add_one, Real.Gamma_one]
  rw [hvol]
  field_simp [Real.pi_pos.ne']
  ring

/-- `(1 / 4) L^{cl}_{1, n} = L^{cl}_{1/2, n+1}`. -/
theorem quarter_semiclassicalConstant_one (n : ℕ) :
    (1 / 4 : ℝ) * semiclassicalConstant 1 n = semiclassicalConstant (1 / 2) (n + 1) := by
  rw [semiclassicalConstant_half]
  unfold semiclassicalConstant
  have hG2 : Real.Gamma (1 + 1 : ℝ) = 1 := by
    rw [Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one]
  rw [hG2, show (1 : ℝ) + 0 = 1 by norm_num, Real.Gamma_one]
  have harg : (1 : ℝ) + 1 + (n : ℝ) / 2 = 1 + ((n + 1 + 1 : ℕ) : ℝ) / 2 := by
    push_cast; ring
  rw [harg]
  have hg : Real.Gamma (1 + ((n + 1 + 1 : ℕ) : ℝ) / 2) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hpow : (4 * Real.pi) ^ (((n + 1 + 1 : ℕ) : ℝ) / 2) =
      (4 * Real.pi) ^ ((n : ℝ) / 2) * (4 * Real.pi) := by
    rw [show ((n + 1 + 1 : ℕ) : ℝ) / 2 = (n : ℝ) / 2 + 1 by push_cast; ring,
      Real.rpow_add (by positivity), Real.rpow_one]
  rw [hpow]
  have hpow_ne : (4 * Real.pi) ^ ((n : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
  field_simp [hg, Real.pi_pos.ne', hpow_ne]

/-- Isometric identification `WithLp 2 (ℝ^n × ℝ^2) ≃ₗᵢ[ℝ] ℝ^{n+2}`. -/
def prodTwoEquiv (n : ℕ) :
    WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 2)) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin (n + 2)) :=
  { toFun := fun pz => WithLp.toLp 2 (fun k : Fin (n + 2) =>
      match finSumFinEquiv.symm k with
      | Sum.inl i => pz.fst i
      | Sum.inr j => pz.snd j)
    invFun := fun x => WithLp.toLp 2
      (WithLp.toLp 2 (fun i : Fin n => x (finSumFinEquiv (Sum.inl i))),
       WithLp.toLp 2 (fun j : Fin 2 => x (finSumFinEquiv (Sum.inr j))))
    left_inv := fun pz => by
      apply (WithLp.equiv 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 2))).injective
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
      ext k
      simp only [PiLp.add_apply]
      cases finSumFinEquiv.symm k <;> rfl
    map_smul' := fun c a => by
      ext k
      simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
      cases finSumFinEquiv.symm k <;> rfl
    norm_map' := fun pz => by
      have hsq : ‖WithLp.toLp 2 (fun k : Fin (n + 2) =>
          match finSumFinEquiv.symm k with
          | Sum.inl i => pz.fst i
          | Sum.inr j => pz.snd j)‖ ^ 2 = ‖pz‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, ← finSumFinEquiv.sum_comp, Fintype.sum_sum_type,
          WithLp.prod_norm_sq_eq_of_L2, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        simp
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq }

/-- The ball section formula (equation `eq:ball`):
`(1 / (4 (2π)^n)) ∫_{ℝ^n} (L - ‖p‖²)_+ dp = L^{cl}_{1/2, n+1} L^{1 + n/2}`. -/
theorem integral_posPart_sub_sq (n : ℕ) (L : ℝ) (hL : 0 < L) :
    (1 / (4 * (2 * Real.pi) ^ n)) *
      ∫ p : EuclideanSpace ℝ (Fin n), max (L - ‖p‖ ^ 2) 0 =
      semiclassicalConstant (1 / 2) (n + 1) * L ^ (1 + (n : ℝ) / 2) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have : Nonempty (Fin (n + 2)) := ⟨⟨0, by omega⟩⟩
  set S : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 2)) :=
    {pz | ‖pz.1‖ ^ 2 + ‖pz.2‖ ^ 2 < L}
  have hS_meas : MeasurableSet S :=
    (isOpen_lt ((continuous_fst.norm.pow 2).add (continuous_snd.norm.pow 2))
      continuous_const).measurableSet
  have hS_slice : ∀ p : EuclideanSpace ℝ (Fin n),
      (volume (Prod.mk p ⁻¹' S)).toReal = Real.pi * max (L - ‖p‖ ^ 2) 0 := by
    intro p
    by_cases hp : ‖p‖ ^ 2 < L
    · have hsub : 0 < L - ‖p‖ ^ 2 := sub_pos.mpr hp
      have heq : Prod.mk p ⁻¹' S =
          Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt (L - ‖p‖ ^ 2)) := by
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
    · have hge : L ≤ ‖p‖ ^ 2 := le_of_not_gt hp
      have heq : Prod.mk p ⁻¹' S = ∅ := by
        ext z
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, S, Set.mem_empty_iff_false, iff_false, not_lt]
        nlinarith [sq_nonneg ‖z‖]
      rw [heq, measure_empty, ENNReal.toReal_zero, max_eq_right (by linarith), mul_zero]
  have hS_vol : (volume S).toReal = unitBallVolume (n + 2) * L ^ (1 + (n : ℝ) / 2) := by
    let e : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 2)) ≃ᵐ
        EuclideanSpace ℝ (Fin (n + 2)) :=
      (MeasurableEquiv.toLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 2))).trans
        (prodTwoEquiv n).toHomeomorph.toMeasurableEquiv
    have hmp : MeasurePreserving e volume volume :=
      (WithLp.volume_preserving_symm_measurableEquiv_toLp_prod
        (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin 2))).symm.trans
        (prodTwoEquiv n).measurePreserving
    have hpre : e ⁻¹' Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 2))) (Real.sqrt L) = S := by
      ext ⟨p, z⟩
      simp only [Set.mem_preimage, Metric.mem_ball, dist_zero_right, e, S, Set.mem_ofPred_eq]
      change ‖prodTwoEquiv n (WithLp.toLp 2 (p, z))‖ < Real.sqrt L ↔ ‖p‖ ^ 2 + ‖z‖ ^ 2 < L
      rw [(prodTwoEquiv n).norm_map, Real.lt_sqrt (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]
      rfl
    rw [← hpre, hmp.measure_preimage_equiv, EuclideanSpace.volume_ball, unitBallVolume_eq]
    have hpow : Real.sqrt L ^ (n + 2) = L ^ (1 + (n : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hL.le]
      congr 1; push_cast; ring
    have hsq : Real.sqrt Real.pi ^ (n + 2) = Real.pi ^ (((n + 2 : ℕ) : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hpi.le]
      congr 1; ring
    have hG_pos : 0 < Real.Gamma (((n + 2 : ℕ) : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
    simp only [Fintype.card_fin, ← ENNReal.ofReal_pow (Real.sqrt_nonneg L), hpow, hsq,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hL.le _),
      ENNReal.toReal_ofReal (mul_nonneg (Real.rpow_nonneg hL.le _) (div_nonneg (Real.rpow_nonneg hpi.le _) hG_pos.le))]
    rw [show ((n + 2 : ℕ) : ℝ) / 2 + 1 = 1 + ((n + 2 : ℕ) : ℝ) / 2 by ring]
    ring
  have htonelli : volume S = ∫⁻ p : EuclideanSpace ℝ (Fin n),
      ENNReal.ofReal (Real.pi * max (L - ‖p‖ ^ 2) 0) := by
    rw [show (volume : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 2))) =
      volume.prod volume from rfl]
    rw [Measure.prod_apply hS_meas]
    congr 1; funext p
    rw [← hS_slice p, ENNReal.ofReal_toReal]
    by_cases hp : ‖p‖ ^ 2 < L
    · have : Prod.mk p ⁻¹' S =
          Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt (L - ‖p‖ ^ 2)) := by
        ext z
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, S, Metric.mem_ball, dist_zero_right]
        exact ⟨fun hz => (Real.lt_sqrt (norm_nonneg z)).mpr (by linarith),
          fun hz => by linarith [(Real.lt_sqrt (norm_nonneg z)).mp hz]⟩
      rw [this]; exact measure_ball_lt_top.ne
    · have hge : L ≤ ‖p‖ ^ 2 := le_of_not_gt hp
      have : Prod.mk p ⁻¹' S = ∅ := by
        ext z; simp only [Set.mem_preimage, Set.mem_ofPred_eq, S, Set.mem_empty_iff_false, iff_false, not_lt]
        nlinarith [sq_nonneg ‖z‖]
      rw [this, measure_empty]; exact ENNReal.zero_ne_top
  have hint_pos : Integrable (fun p : EuclideanSpace ℝ (Fin n) => max (L - ‖p‖ ^ 2) 0) volume := by
    refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · exact (continuous_const.sub (continuous_norm.pow 2)).max continuous_const
    · refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (Real.sqrt L)) ?_
      intro p hp
      simp only [Function.mem_support, ne_eq, max_eq_right_iff, not_le] at hp
      simp only [Metric.mem_closedBall, dist_zero_right]
      exact (Real.le_sqrt (norm_nonneg p) hL.le).mpr (by linarith)
  have hpi_int : Real.pi * ∫ p : EuclideanSpace ℝ (Fin n), max (L - ‖p‖ ^ 2) 0 =
      (volume S).toReal := by
    rw [← integral_const_mul,
      integral_eq_lintegral_of_nonneg_ae
        (Eventually.of_forall fun p => mul_nonneg hpi.le (le_max_right _ _))
        (hint_pos.const_mul Real.pi).aestronglyMeasurable,
      ← htonelli]
  rw [hS_vol] at hpi_int
  have hconst : unitBallVolume (n + 2) / (4 * Real.pi * (2 * Real.pi) ^ n) =
      semiclassicalConstant (1 / 2) (n + 1) := by
    rw [semiclassicalConstant_half, semiclassicalConstant_zero]
    field_simp [hpi.ne']
    ring
  calc (1 / (4 * (2 * Real.pi) ^ n)) *
        ∫ p : EuclideanSpace ℝ (Fin n), max (L - ‖p‖ ^ 2) 0
      = (1 / (4 * Real.pi * (2 * Real.pi) ^ n)) *
          (Real.pi * ∫ p : EuclideanSpace ℝ (Fin n), max (L - ‖p‖ ^ 2) 0) := by
        field_simp [hpi.ne']
    _ = (1 / (4 * Real.pi * (2 * Real.pi) ^ n)) *
          (unitBallVolume (n + 2) * L ^ (1 + (n : ℝ) / 2)) := by rw [hpi_int]
    _ = (unitBallVolume (n + 2) / (4 * Real.pi * (2 * Real.pi) ^ n)) * L ^ (1 + (n : ℝ) / 2) := by ring
    _ = semiclassicalConstant (1 / 2) (n + 1) * L ^ (1 + (n : ℝ) / 2) := by rw [hconst]

/-- Lemma `lem:ceil`: for `x > 0`, `#{r ∈ ℕ : r < x} = ⌈x⌉₊`. -/
theorem card_nat_lt_eq_ceil {x : ℝ} (_hx : 0 < x) :
    {r : ℕ | (r : ℝ) < x}.encard = (Nat.ceil x : ℕ∞) := by
  have heq : {r : ℕ | (r : ℝ) < x} = (Finset.range (Nat.ceil x) : Set ℕ) := by
    ext r
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_range, Nat.lt_ceil]
  rw [heq, Set.encard_coe_eq_coe_finsetCard, Finset.card_range]

/-- Lemma `lem:left`: for `ℓ, L > 0`, `∑_{r ∈ ℕ} √((L - (π r / ℓ)²)_+) > ℓ L / 4`. -/
theorem interval_riesz_gt {ℓ L : ℝ} (hℓ : 0 < ℓ) (hL : 0 < L) :
    ℓ * L / 4 <
      ∑' r : ℕ, Real.sqrt (max (L - (Real.pi * (r : ℝ) / ℓ) ^ 2) 0) := by
  set g : ℝ → ℝ := fun t => Real.sqrt (max (L - (Real.pi * t / ℓ) ^ 2) 0)
  have hg_cont : Continuous g :=
    Real.continuous_sqrt.comp
      ((continuous_const.sub (((continuous_const.mul continuous_id).div_const ℓ).pow 2)).max continuous_const)
  have hg_anti : AntitoneOn g (Set.Ici 0) := by
    intro a ha b hb hab
    refine Real.sqrt_le_sqrt (max_le_max_right 0 ?_)
    have h1 : 0 ≤ Real.pi * a / ℓ := div_nonneg (mul_nonneg Real.pi_pos.le ha) hℓ.le
    have h2 : Real.pi * a / ℓ ≤ Real.pi * b / ℓ :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hab Real.pi_pos.le) hℓ.le
    nlinarith
  set N : ℕ := Nat.ceil (ℓ * Real.sqrt L / Real.pi)
  have hzero : ∀ r : ℕ, N ≤ r → g (r : ℝ) = 0 := by
    intro r hr
    have h1 : ℓ * Real.sqrt L / Real.pi ≤ (r : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hr)
    have h2 : Real.sqrt L ≤ Real.pi * (r : ℝ) / ℓ := by
      have := mul_le_mul_of_nonneg_left h1 Real.pi_pos.le
      rw [mul_div_cancel₀ _ Real.pi_pos.ne'] at this
      exact (le_div_iff₀ hℓ).mpr (by linarith)
    have h3 : L ≤ (Real.pi * (r : ℝ) / ℓ) ^ 2 := by
      have := pow_le_pow_left₀ (Real.sqrt_nonneg L) h2 2
      rwa [Real.sq_sqrt hL.le] at this
    simp [g, max_eq_right (sub_nonpos.mpr h3)]
  have htsum : ∑' r : ℕ, g (r : ℝ) = ∑ r ∈ Finset.range N, g (r : ℝ) :=
    tsum_eq_sum (fun r hr => hzero r (by simpa [Finset.mem_range] using hr))
  rw [htsum]
  have hN_pos : 0 < N := Nat.ceil_pos.mpr (by positivity)
  have hstep : ∀ r : ℕ, ∫ t in (r : ℝ)..((r : ℝ) + 1), g t ≤ g (r : ℝ) := by
    intro r
    calc ∫ t in (r : ℝ)..((r : ℝ) + 1), g t
        ≤ ∫ _t in (r : ℝ)..((r : ℝ) + 1), g (r : ℝ) := by
          refine intervalIntegral.integral_mono_on (by linarith)
            (hg_cont.intervalIntegrable _ _) intervalIntegrable_const ?_
          intro t ht
          exact hg_anti (Nat.cast_nonneg r) (le_trans (Nat.cast_nonneg r) ht.1) ht.1
      _ = g (r : ℝ) := by simp
  have hstep_zero : ∫ t in (0 : ℝ)..1, g t < g 0 := by
    have hmid_lt : g (1 / 2) < g 0 := by
      simp only [g, mul_zero, zero_div, zero_pow two_ne_zero, sub_zero, max_eq_left hL.le]
      refine Real.sqrt_lt_sqrt (le_max_right _ _) ?_
      rw [max_lt_iff]
      refine ⟨?_, hL⟩
      have : 0 < (Real.pi * (1 / 2 : ℝ) / ℓ) ^ 2 := by positivity
      linarith
    have hsub : ∫ t in (0 : ℝ)..1, g t =
        (∫ t in (0 : ℝ)..(1 / 2), g t) + ∫ t in (1 / 2 : ℝ)..1, g t :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hg_cont.intervalIntegrable _ _) (hg_cont.intervalIntegrable _ _)).symm
    rw [hsub]
    have h1 : ∫ t in (0 : ℝ)..(1 / 2), g t ≤ (1 / 2) * g 0 := by
      calc ∫ t in (0 : ℝ)..(1 / 2), g t
          ≤ ∫ _t in (0 : ℝ)..(1 / 2), g 0 :=
            intervalIntegral.integral_mono_on (by norm_num)
              (hg_cont.intervalIntegrable _ _) intervalIntegrable_const
              (fun t ht => hg_anti (le_refl 0) ht.1 ht.1)
        _ = (1 / 2) * g 0 := by simp
    have h2 : ∫ t in (1 / 2 : ℝ)..1, g t ≤ (1 / 2) * g (1 / 2) := by
      calc ∫ t in (1 / 2 : ℝ)..1, g t
          ≤ ∫ _t in (1 / 2 : ℝ)..1, g (1 / 2) :=
            intervalIntegral.integral_mono_on (by norm_num)
              (hg_cont.intervalIntegrable _ _) intervalIntegrable_const
              (fun t ht => hg_anti (by norm_num) (le_trans (by norm_num) ht.1) ht.1)
        _ = (1 / 2) * g (1 / 2) := by simp; norm_num
    linarith
  have hsum_lt : ∫ t in (0 : ℝ)..(N : ℝ), g t < ∑ r ∈ Finset.range N, g (r : ℝ) := by
    have hadd : ∫ t in (0 : ℝ)..(N : ℝ), g t =
        ∑ r ∈ Finset.range N, ∫ t in (r : ℝ)..((r : ℝ) + 1), g t := by
      induction N with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, Nat.cast_succ,
          ← intervalIntegral.integral_add_adjacent_intervals
            (hg_cont.intervalIntegrable (0 : ℝ) (k : ℝ))
            (hg_cont.intervalIntegrable (k : ℝ) ((k : ℝ) + 1)), ih]
    rw [hadd]
    exact Finset.sum_lt_sum (fun r _ => hstep r) ⟨0, Finset.mem_range.mpr hN_pos, by simpa using hstep_zero⟩
  have hint_eq : ∫ t in (0 : ℝ)..(N : ℝ), g t = ℓ * L / 4 := by
    set T : ℝ := ℓ * Real.sqrt L / Real.pi
    have hT_nn : 0 ≤ T := by positivity
    have hTN : T ≤ (N : ℝ) := Nat.le_ceil T
    have htail : ∫ t in T..(N : ℝ), g t = 0 := by
      have : ∀ t ∈ Set.Icc T (N : ℝ), g t = 0 := by
        intro t ht
        have h2 : Real.sqrt L ≤ Real.pi * t / ℓ := by
          have := mul_le_mul_of_nonneg_left ht.1 Real.pi_pos.le
          rw [mul_div_cancel₀ _ Real.pi_pos.ne'] at this
          exact (le_div_iff₀ hℓ).mpr (by linarith)
        have h3 : L ≤ (Real.pi * t / ℓ) ^ 2 := by
          have := pow_le_pow_left₀ (Real.sqrt_nonneg L) h2 2
          rwa [Real.sq_sqrt hL.le] at this
        simp [g, max_eq_right (sub_nonpos.mpr h3)]
      have hcongr : ∫ t in T..(N : ℝ), g t = ∫ _t in T..(N : ℝ), (0 : ℝ) :=
        intervalIntegral.integral_congr (fun t ht => by
          rw [Set.uIcc_of_le hTN] at ht; exact this t ht)
      rw [hcongr, intervalIntegral.integral_zero]
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable 0 T) (hg_cont.intervalIntegrable T (N : ℝ)), htail, add_zero]
    have hcongr : ∫ t in (0 : ℝ)..T, g t = ∫ t in (0 : ℝ)..T, Real.sqrt (L - (Real.pi / ℓ * t) ^ 2) := by
      refine intervalIntegral.integral_congr (fun t ht => ?_)
      rw [Set.uIcc_of_le hT_nn] at ht
      have h1 : Real.pi * t / ℓ ≤ Real.sqrt L := by
        have := mul_le_mul_of_nonneg_left ht.2 Real.pi_pos.le
        rw [mul_div_cancel₀ _ Real.pi_pos.ne'] at this
        exact (div_le_iff₀ hℓ).mpr (by linarith)
      have h2 : (Real.pi * t / ℓ) ^ 2 ≤ L := by
        have := pow_le_pow_left₀ (div_nonneg (mul_nonneg Real.pi_pos.le ht.1) hℓ.le) h1 2
        rwa [Real.sq_sqrt hL.le] at this
      simp only [g, max_eq_left (sub_nonneg.mpr h2)]
      congr 2; ring
    rw [hcongr]
    set c : ℝ := Real.pi / ℓ
    have hc : 0 < c := by positivity
    rw [show ∫ t in (0 : ℝ)..T, Real.sqrt (L - (c * t) ^ 2) =
        c⁻¹ * ∫ u in (c * 0)..(c * T), Real.sqrt (L - u ^ 2) by
      have := intervalIntegral.integral_comp_mul_left (fun u => Real.sqrt (L - u ^ 2)) (a := 0) (b := T) hc.ne'
      rw [smul_eq_mul] at this; exact this]
    have hcT : c * T = Real.sqrt L := by
      simp only [c, T]; field_simp [Real.pi_pos.ne', hℓ.ne']
    rw [mul_zero, hcT]
    set r : ℝ := Real.sqrt L
    have hr : 0 < r := Real.sqrt_pos.mpr hL
    have hq : ∫ u in (0 : ℝ)..r, Real.sqrt (L - u ^ 2) = Real.pi * L / 4 := by
      have hsubst : ∫ θ in (0 : ℝ)..(Real.pi / 2),
          Real.sqrt (L - (r * Real.sin θ) ^ 2) * (r * Real.cos θ) =
          ∫ u in (r * Real.sin 0)..(r * Real.sin (Real.pi / 2)), Real.sqrt (L - u ^ 2) := by
        refine intervalIntegral.integral_comp_mul_deriv
          (fun θ _ => (Real.hasDerivAt_sin θ).const_mul r)
          (Real.continuous_cos.const_mul r).continuousOn
          (Real.continuous_sqrt.comp (continuous_const.sub (continuous_pow 2)))
      rw [Real.sin_zero, mul_zero, Real.sin_pi_div_two, mul_one] at hsubst
      rw [← hsubst]
      have hsimp : ∫ θ in (0 : ℝ)..(Real.pi / 2),
          Real.sqrt (L - (r * Real.sin θ) ^ 2) * (r * Real.cos θ) =
          L * ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ ^ 2 := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr (fun θ hθ => ?_)
        rw [Set.uIcc_of_le (by positivity)] at hθ
        have hcos_nn : 0 ≤ Real.cos θ :=
          Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
        have hr2 : r ^ 2 = L := Real.sq_sqrt hL.le
        have h1 : L - (r * Real.sin θ) ^ 2 = (r * Real.cos θ) ^ 2 := by
          have := Real.sin_sq_add_cos_sq θ
          nlinarith
        rw [h1, Real.sqrt_sq (mul_nonneg hr.le hcos_nn)]
        nlinarith
      rw [hsimp]
      have hcos2 : ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ ^ 2 = Real.pi / 4 := by
        have htrig : ∀ θ : ℝ, Real.cos θ ^ 2 = (1 + Real.cos (2 * θ)) / 2 := fun θ => by
          rw [Real.cos_two_mul]; ring
        simp_rw [htrig]
        have hd : ∀ θ : ℝ, HasDerivAt (fun x => x / 2 + Real.sin (2 * x) / 4)
            ((1 + Real.cos (2 * θ)) / 2) θ := by
          intro θ
          have h1 : HasDerivAt (fun x => x / 2) (1 / 2) θ := (hasDerivAt_id θ).div_const 2
          have h2 : HasDerivAt (fun x => Real.sin (2 * x) / 4) (Real.cos (2 * θ) / 2) θ := by
            have hlin : HasDerivAt (fun x : ℝ => 2 * x) 2 θ := by
              simpa using (hasDerivAt_id θ).const_mul (2 : ℝ)
            have hs : HasDerivAt (fun x => Real.sin (2 * x)) (Real.cos (2 * θ) * 2) θ :=
              (Real.hasDerivAt_sin (2 * θ)).comp θ hlin
            convert hs.div_const 4 using 1
            ring
          convert h1.add h2 using 1
          ring
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hd θ)
          (((continuous_const.add (Real.continuous_cos.comp
            (continuous_const.mul continuous_id))).div_const 2).intervalIntegrable _ _)]
        simp [mul_div_cancel₀ _ (two_ne_zero' ℝ), Real.sin_pi, Real.sin_zero]
        ring
      rw [hcos2]; ring
    rw [hq]
    simp only [c]
    field_simp [Real.pi_pos.ne', hℓ.ne']
  linarith

end NeumannHalfOrder
