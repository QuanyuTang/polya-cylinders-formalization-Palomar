module

public import DirichletHalfOrder.Resolvent
public import DirichletHalfOrder.HilbertDiff
public import DirichletHalfOrder.SectionWeight

/-!
# Matrix resolvent identities and Hilbert-space `both` inequality (`sec:res`, `lem:ddhilb`)

This module lifts the scalar resolvent identities of `Resolvent.lean` and the algebraic
divided-difference identity of `HilbertDiff.lean` to:
* `qScal_sq_eq`: `(∫_{-1}^1 r_s(t) ds / π)² = (1 - t²)⁻¹ / 4`.
* `qScal_eq`: `∫_{-1}^1 r_s(t) ds / π = (2 √(1 - t²))⁻¹`, hence `matQ_sq_eq` and `two_double_int_J_matRes`.
* `double_int_J_hScal_eq`: `2 ∬ J(s, v) r_s(t) dμ_s dμ_v = 1 + fScal(t)² - qScal(t)²`.
* `matQ_int_eq`: `matQ T hT = (∫_{-1}^1 matRes s T hT ds) / π`.
* `mat_anti_bounds`: if `K = ∫_{-1}^1 R_s (∑_r b_r b_rᵀ) R_s dμ_s` and `Z_r = q b_r`, then
  `M K + K M ⪰ 2 Z Zᵀ + M Z Zᵀ M` and `2 K ⪰ π Z Zᵀ` (`eq:anti`).
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Real BigOperators Matrix InnerProductSpace Topology

namespace DirichletHalfOrder

/-! ### 1. Scalar resolvent integral identities (`lem:res`) -/

/-- `q_t = (∫_{-1}^1 r_s(t) ds) / π`. -/
noncomputable def qScal (t : ℝ) : ℝ :=
  (∫ s in Set.Ioo (-1 : ℝ) 1, rScal s t) / Real.pi

theorem rScal_continuousOn {t : ℝ} (ht : |t| < 1) :
    ContinuousOn (fun s : ℝ => rScal s t) (Set.Icc (-1 : ℝ) 1) := by
  have hden : ContinuousOn (fun s : ℝ => 1 - 2 * s * t + s ^ 2) (Set.Icc (-1 : ℝ) 1) :=
    (continuousOn_const.sub ((continuousOn_const.mul continuousOn_id).mul continuousOn_const)).add
      (continuousOn_pow 2)
  exact hden.inv₀ fun s hs => (denom_pos (abs_le.mpr hs) ht).ne'

theorem hScal_continuousOn {t : ℝ} (ht : |t| < 1) :
    ContinuousOn (fun s : ℝ => hScal s t) (Set.Icc (-1 : ℝ) 1) := by
  unfold hScal
  exact (continuousOn_const.sub continuousOn_id).mul (rScal_continuousOn ht)

theorem rScal_integrableOn {t : ℝ} (ht : |t| < 1) :
    IntegrableOn (fun s : ℝ => rScal s t) (Set.Ioo (-1 : ℝ) 1) volume :=
  (rScal_continuousOn ht).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self

theorem hScal_integrableOn {t : ℝ} (ht : |t| < 1) :
    IntegrableOn (fun s : ℝ => hScal s t) (Set.Ioo (-1 : ℝ) 1) volume :=
  (hScal_continuousOn ht).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self

theorem rScal_pos {s t : ℝ} (hs : |s| ≤ 1) (ht : |t| < 1) : 0 < rScal s t :=
  inv_pos.mpr (denom_pos hs ht)

theorem rScal_le_inv_one_sub_sq {s t : ℝ} (_hs : |s| ≤ 1) (ht : |t| < 1) :
    rScal s t ≤ (1 - t ^ 2)⁻¹ := by
  unfold rScal
  have ht2 : 0 < 1 - t ^ 2 := by nlinarith [abs_lt.mp ht]
  exact inv_anti₀ ht2 (denom_ge_one_sub_sq ht)

theorem qScal_pos {t : ℝ} (ht : |t| < 1) : 0 < qScal t := by
  unfold qScal
  refine div_pos ?_ Real.pi_pos
  have h1 : ∀ s ∈ Set.Ioo (-1 : ℝ) 1, (1 / 4 : ℝ) ≤ rScal s t := fun s hs => by
    have hden := denom_pos (abs_le.mpr (Set.Ioo_subset_Icc_self hs)) ht
    have hle : 1 - 2 * s * t + s ^ 2 ≤ 4 := by
      have hs' := Set.Ioo_subset_Icc_self hs
      have ht' := abs_lt.mp ht
      nlinarith [sq_nonneg (s - t), sq_nonneg (s + t), hs'.1, hs'.2, ht'.1, ht'.2]
    unfold rScal; rw [one_div]; exact inv_anti₀ hden hle
  have hlo : (1 / 2 : ℝ) ≤ ∫ s in Set.Ioo (-1 : ℝ) 1, rScal s t := by
    calc (1 / 2 : ℝ) = ∫ _s in Set.Ioo (-1 : ℝ) 1, (1 / 4 : ℝ) := by
          simp; norm_num
      _ ≤ ∫ s in Set.Ioo (-1 : ℝ) 1, rScal s t :=
          setIntegral_mono_on (integrableOn_const (hs := measure_Ioo_lt_top.ne))
            (rScal_integrableOn ht) measurableSet_Ioo h1
  linarith

/-- Endpoint identity applied to `s ↦ s r_s(t)`:
`qScal t ^ 2 = (1 - t²)⁻¹ / 4`. -/
theorem qScal_sq_eq {t : ℝ} (ht : |t| < 1) :
    qScal t ^ 2 = (1 - t ^ 2)⁻¹ / 4 := by
  have hp_cd : ContDiff ℝ 1 (fun s : ℝ => s * rScal s t) := by
    have hden_ne : ∀ s : ℝ, 1 - 2 * s * t + s ^ 2 ≠ 0 := fun s => by
      have ht2 : 0 < 1 - t ^ 2 := by nlinarith [abs_lt.mp ht]
      linarith [denom_ge_one_sub_sq (s := s) ht]
    have hden_cd : ContDiff ℝ 1 (fun s : ℝ => 1 - 2 * s * t + s ^ 2) :=
      ((contDiff_const.sub ((contDiff_const.mul contDiff_id).mul contDiff_const)).add (contDiff_id.pow 2))
    unfold rScal
    exact contDiff_id.mul (hden_cd.inv hden_ne)
  have hid := endpoint_identity hp_cd
  have hcongr : ∀ p ∈ Set.Ioo (-1 : ℝ) 1 ×ˢ Set.Ioo (-1 : ℝ) 1,
      Jker p.1 p.2 * divDiff (fun s => s * rScal s t) p.1 p.2 =
      rScal p.1 t * rScal p.2 t := fun ⟨s, v⟩ ⟨hs, hv⟩ => by
    by_cases hne : s = v
    · subst hne
      unfold divDiff; rw [ite_eq_left rfl]
      have hden : 1 - 2 * s * t + s ^ 2 ≠ 0 :=
        (denom_pos (abs_le.mpr (Set.Ioo_subset_Icc_self hs)) ht).ne'
      have hd : HasDerivAt (fun x : ℝ => x * rScal x t)
          ((1 - s ^ 2) / (1 - 2 * s * t + s ^ 2) ^ 2) s := by
        have h1 : HasDerivAt (fun x : ℝ => 1 - 2 * x * t + x ^ 2) (2 * s - 2 * t) s := by
          have ha : HasDerivAt (fun x : ℝ => 2 * x * t) (2 * t) s := by
            have := ((hasDerivAt_id s).const_mul (2 : ℝ)).mul_const t
            exact this.congr_deriv (by ring)
          exact ((hasDerivAt_const s (1 : ℝ)).sub ha |>.add (hasDerivAt_pow 2 s)).congr_deriv
            (by push_cast; ring)
        have hinv := h1.inv hden
        have hmul := (hasDerivAt_id s).mul hinv
        refine (hmul.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)).congr_deriv ?_
        change 1 * (1 - 2 * s * t + s ^ 2)⁻¹ + s * (-(2 * s - 2 * t) / (1 - 2 * s * t + s ^ 2) ^ 2) =
          (1 - s ^ 2) / (1 - 2 * s * t + s ^ 2) ^ 2
        field_simp [hden]; ring
      rw [hd.deriv]; unfold Jker rScal
      have hs1 : 1 - s * s ≠ 0 := by nlinarith [hs.1, hs.2]
      calc (1 - s * s)⁻¹ * ((1 - s ^ 2) / (1 - 2 * s * t + s ^ 2) ^ 2)
          = ((1 - s * s)⁻¹ * (1 - s * s)) * ((1 - 2 * s * t + s ^ 2) ^ 2)⁻¹ := by
              rw [show s ^ 2 = s * s by ring]; ring
        _ = (1 - 2 * s * t + s ^ 2)⁻¹ * (1 - 2 * s * t + s ^ 2)⁻¹ := by
              rw [inv_mul_cancel₀ hs1, one_mul, sq, mul_inv]
    · unfold divDiff; rw [ite_eq_right hne]
      exact rScal_divDiff (abs_le.mpr (Set.Ioo_subset_Icc_self hs))
        (abs_le.mpr (Set.Ioo_subset_Icc_self hv)) ht hne
  have hmeas_prod : MeasurableSet (Set.Ioo (-1 : ℝ) 1 ×ˢ Set.Ioo (-1 : ℝ) 1) :=
    measurableSet_Ioo.prod measurableSet_Ioo
  rw [setIntegral_congr_fun hmeas_prod hcongr] at hid
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
    integral_prod_mul (f := fun s => rScal s t) (g := fun v => rScal v t)] at hid
  -- Simplify RHS `(1 * r_1 - (-1) * r_{-1}) / 4 = (1 - t²)⁻¹ / 4`.
  have hrhs : (1 * rScal 1 t - (-1) * rScal (-1) t) / 4 = (1 - t ^ 2)⁻¹ / 4 := by
    unfold rScal
    have h1 : 1 - 2 * 1 * t + 1 ^ 2 = 2 * (1 - t) := by ring
    have h2 : 1 - 2 * (-1) * t + (-1) ^ 2 = 2 * (1 + t) := by ring
    have ht' := abs_lt.mp ht
    rw [h1, h2]
    have ht1 : 1 - t ≠ 0 := by linarith
    have ht2 : 1 + t ≠ 0 := by linarith
    have htsq : 1 - t ^ 2 ≠ 0 := by nlinarith
    field_simp [ht1, ht2, htsq]; ring
  rw [hrhs] at hid
  unfold qScal
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  rw [div_pow, ← hid, ← sq]; field_simp [hpi]

/-- Exact formula `qScal t = (2 √(1 - t²))⁻¹` for `|t| < 1`. -/
theorem qScal_eq {t : ℝ} (ht : |t| < 1) :
    qScal t = (2 * Real.sqrt (1 - t ^ 2))⁻¹ := by
  have hpos1 : 0 < qScal t := qScal_pos ht
  have h1t : 0 < 1 - t ^ 2 := by nlinarith [abs_lt.mp ht]
  have hpos2 : 0 < (2 * Real.sqrt (1 - t ^ 2))⁻¹ := by positivity
  have hsq : qScal t ^ 2 = ((2 * Real.sqrt (1 - t ^ 2))⁻¹) ^ 2 := by
    rw [qScal_sq_eq ht, inv_pow, mul_pow, Real.sq_sqrt h1t.le]; field_simp [h1t.ne']; ring
  nlinarith

/-- Endpoint identity applied to `s ↦ (1 - s²) h_s(t)`:
`2 (∬ J(s, v) r_s(t) ds dv) / π² = 1 + fScal(t)² - qScal(t)²`. -/
theorem two_double_int_J_rScal_eq {t : ℝ} (ht : |t| < 1) :
    2 * (∫ p in Set.Ioo (-1 : ℝ) 1 ×ˢ Set.Ioo (-1 : ℝ) 1,
      Jker p.1 p.2 * rScal p.1 t) / Real.pi ^ 2 =
    1 + fScal t ^ 2 - qScal t ^ 2 := by
  have hp_cd : ContDiff ℝ 1 (fun s : ℝ => (1 - s ^ 2) * hScal s t) := by
    have hden_ne : ∀ s : ℝ, 1 - 2 * s * t + s ^ 2 ≠ 0 := fun s => by
      have ht2 : 0 < 1 - t ^ 2 := by nlinarith [abs_lt.mp ht]
      linarith [denom_ge_one_sub_sq (s := s) ht]
    have hden_cd : ContDiff ℝ 1 (fun s : ℝ => 1 - 2 * s * t + s ^ 2) :=
      ((contDiff_const.sub ((contDiff_const.mul contDiff_id).mul contDiff_const)).add (contDiff_id.pow 2))
    unfold hScal rScal
    exact (contDiff_const.sub (contDiff_id.pow 2)).mul
      ((contDiff_const.sub contDiff_id).mul (hden_cd.inv hden_ne))
  have hid := endpoint_identity hp_cd
  have hrhs0 : ((1 - (1 : ℝ) ^ 2) * hScal 1 t - (1 - (-1 : ℝ) ^ 2) * hScal (-1) t) / 4 = 0 := by
    norm_num
  rw [hrhs0] at hid
  -- Pointwise algebraic identity on `(-1, 1)²` (off the diagonal):
  -- `J(s,v) * divDiff ((1-s²) h_s) s v = h_s h_v - r_s r_v - J(s,v) (s h_s + v h_v)`.
  have hcongr_ae : ∀ᵐ p ∂(volume.restrict (Set.Ioo (-1 : ℝ) 1 ×ˢ Set.Ioo (-1 : ℝ) 1)),
      Jker p.1 p.2 * divDiff (fun s => (1 - s ^ 2) * hScal s t) p.1 p.2 =
      hScal p.1 t * hScal p.2 t - rScal p.1 t * rScal p.2 t -
        Jker p.1 p.2 * (p.1 * hScal p.1 t + p.2 * hScal p.2 t) := by
    have hdiag_zero : (volume.prod volume : Measure (ℝ × ℝ)) {p : ℝ × ℝ | p.1 = p.2} = 0 := by
      have h := Measure.prod_apply (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
        (isClosed_eq continuous_fst continuous_snd).measurableSet
      rw [h]
      have h0 : (fun x : ℝ => volume (Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2})) = fun _ => 0 := by
        ext x
        have : Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = {x} := by ext y; simp [eq_comm]
        rw [this, Real.volume_singleton]
      rw [h0, lintegral_zero]
    have hne_ae : ∀ᵐ p : ℝ × ℝ ∂volume.prod volume, p.1 ≠ p.2 := by
      rw [ae_iff]; simpa [Classical.not_not] using hdiag_zero
    rw [Measure.volume_eq_prod]
    filter_upwards [ae_restrict_of_ae hne_ae,
      ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with ⟨s, v⟩ hne ⟨hs, hv⟩
    unfold divDiff; rw [ite_eq_right hne]
    have h1 : (1 - s ^ 2) * hScal s t - (1 - v ^ 2) * hScal v t =
        (1 - s * v) * (hScal s t - hScal v t) - (s - v) * (s * hScal s t + v * hScal v t) := by
      ring
    have hsv_ne : 1 - s * v ≠ 0 := by
      have : |s * v| < 1 := by
        rw [abs_mul]
        have hs' : |s| < 1 := abs_lt.mpr hs
        have hv' : |v| < 1 := abs_lt.mpr hv
        nlinarith [abs_nonneg s, abs_nonneg v]
      linarith [abs_lt.mp this]
    have hsub_ne : s - v ≠ 0 := sub_ne_zero.mpr hne
    have hhh := hScal_divDiff (abs_le.mpr (Set.Ioo_subset_Icc_self hs))
      (abs_le.mpr (Set.Ioo_subset_Icc_self hv)) ht hne
    rw [h1, sub_div, mul_div_assoc, mul_div_cancel_left₀ _ hsub_ne, mul_sub,
      show Jker s v * ((1 - s * v) * ((hScal s t - hScal v t) / (s - v))) =
        (hScal s t - hScal v t) / (s - v) by
          unfold Jker; rw [← mul_assoc, inv_mul_cancel₀ hsv_ne, one_mul], hhh]
  rw [integral_congr_ae hcongr_ae] at hid
  -- Simplify `s h_s + v h_v = 2 r_s + 2 r_v - 2` via `mul_hScal_eq`.
  have hsh : ∀ p ∈ Set.Ioo (-1 : ℝ) 1 ×ˢ Set.Ioo (-1 : ℝ) 1,
      Jker p.1 p.2 * (p.1 * hScal p.1 t + p.2 * hScal p.2 t) =
      Jker p.1 p.2 * rScal p.1 t + Jker p.1 p.2 * rScal p.2 t - 2 * Jker p.1 p.2 := by
    intro ⟨s, v⟩ ⟨hs, hv⟩
    have hm1 := mul_hScal_eq (abs_le.mpr (Set.Ioo_subset_Icc_self hs)) ht
    have hm2 := mul_hScal_eq (abs_le.mpr (Set.Ioo_subset_Icc_self hv)) ht
    rw [hm1, hm2]; ring
  set S := Set.Ioo (-1 : ℝ) 1 ×ˢ Set.Ioo (-1 : ℝ) 1
  have hS_meas : MeasurableSet S := measurableSet_Ioo.prod measurableSet_Ioo
  have hvol_S : (volume : Measure (ℝ × ℝ)).restrict S =
      (volume.restrict (Set.Ioo (-1 : ℝ) 1)).prod (volume.restrict (Set.Ioo (-1 : ℝ) 1)) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  have hJ_int_S : IntegrableOn (fun p : ℝ × ℝ => Jker p.1 p.2) S volume := by
    change Integrable _ ((volume : Measure (ℝ × ℝ)).restrict S)
    rw [hvol_S]; exact integrable_Jker_Ioo
  have hbd_r : ∀ s ∈ Set.Ioo (-1 : ℝ) 1, |rScal s t| ≤ (1 - t ^ 2)⁻¹ := fun s hs => by
    rw [abs_of_pos (rScal_pos (abs_le.mpr (Set.Ioo_subset_Icc_self hs)) ht)]
    exact rScal_le_inv_one_sub_sq (abs_le.mpr (Set.Ioo_subset_Icc_self hs)) ht
  have hJr_int : IntegrableOn (fun p : ℝ × ℝ => Jker p.1 p.2 * rScal p.1 t) S volume := by
    have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ => Jker p.1 p.2 * rScal p.1 t) (volume.restrict S) :=
      ((continuousOn_const.sub (continuousOn_fst.mul continuousOn_snd)).inv₀
        (fun p (hp : p ∈ S) => by
          have : |p.1 * p.2| < 1 := by
            rw [abs_mul]
            nlinarith [abs_lt.mpr hp.1, abs_lt.mpr hp.2, abs_nonneg p.1, abs_nonneg p.2]
          change 1 - p.1 * p.2 ≠ 0
          linarith [abs_lt.mp this])).mul
        ((rScal_continuousOn ht).comp continuousOn_fst fun p (hp : p ∈ S) =>
          Set.Ioo_subset_Icc_self hp.1) |>.aestronglyMeasurable hS_meas
    refine (hJ_int_S.mul_const (1 - t ^ 2)⁻¹).mono' hmeas ?_
    filter_upwards [ae_restrict_mem hS_meas] with p hp
    have hJnn : 0 ≤ Jker p.1 p.2 := by
      unfold Jker
      have : |p.1 * p.2| < 1 := by
        rw [abs_mul]
        nlinarith [abs_lt.mpr hp.1, abs_lt.mpr hp.2, abs_nonneg p.1, abs_nonneg p.2]
      exact inv_nonneg.mpr (by linarith [abs_lt.mp this])
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hJnn]
    exact mul_le_mul_of_nonneg_left (hbd_r p.1 hp.1) hJnn
  have hJr_int2 : IntegrableOn (fun p : ℝ × ℝ => Jker p.1 p.2 * rScal p.2 t) S volume := by
    have hswap := Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
    have hres : Prod.swap ⁻¹' S = S := by ext ⟨x, y⟩; simp [S, and_comm]
    have h := hswap.integrableOn_comp_preimage (Homeomorph.prodComm ℝ ℝ).measurableEmbedding
      (s := S) (f := fun p : ℝ × ℝ => Jker p.1 p.2 * rScal p.1 t) |>.mpr hJr_int
    rw [hres] at h
    exact h.congr_fun (fun ⟨x, y⟩ _ => by dsimp [Jker]; ring) hS_meas
  have hswap_eq : ∫ p in S, Jker p.1 p.2 * rScal p.2 t = ∫ p in S, Jker p.1 p.2 * rScal p.1 t := by
    have hswap := Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
    have hres : Prod.swap ⁻¹' S = S := by ext ⟨x, y⟩; simp [S, and_comm]
    have h := hswap.setIntegral_preimage_emb (Homeomorph.prodComm ℝ ℝ).measurableEmbedding
      (fun p : ℝ × ℝ => Jker p.1 p.2 * rScal p.1 t) S
    rw [hres, ← Measure.volume_eq_prod] at h
    rw [← h]
    exact setIntegral_congr_fun hS_meas fun ⟨x, y⟩ _ => by dsimp [Jker]; ring
  have hhh_int : IntegrableOn (fun p : ℝ × ℝ => hScal p.1 t * hScal p.2 t) S volume := by
    change Integrable _ ((volume : Measure (ℝ × ℝ)).restrict S)
    rw [hvol_S]; exact (hScal_integrableOn ht).mul_prod (hScal_integrableOn ht)
  have hrr_int : IntegrableOn (fun p : ℝ × ℝ => rScal p.1 t * rScal p.2 t) S volume := by
    change Integrable _ ((volume : Measure (ℝ × ℝ)).restrict S)
    rw [hvol_S]; exact (rScal_integrableOn ht).mul_prod (rScal_integrableOn ht)
  have hJsh_int : IntegrableOn (fun p : ℝ × ℝ => Jker p.1 p.2 * (p.1 * hScal p.1 t + p.2 * hScal p.2 t))
      S volume :=
    ((hJr_int.add hJr_int2).sub (hJ_int_S.const_mul 2)).congr_fun (fun p hp => (hsh p hp).symm) hS_meas
  set Ihh : ℝ := ∫ p in S, hScal p.1 t * hScal p.2 t
  set Irr : ℝ := ∫ p in S, rScal p.1 t * rScal p.2 t
  set IJr : ℝ := ∫ p in S, Jker p.1 p.2 * rScal p.1 t
  set IJ : ℝ := ∫ p in S, Jker p.1 p.2
  have hid_eq : ∫ p in S, (hScal p.1 t * hScal p.2 t - rScal p.1 t * rScal p.2 t -
      Jker p.1 p.2 * (p.1 * hScal p.1 t + p.2 * hScal p.2 t)) =
      (Ihh - Irr) - (2 * IJr - 2 * IJ) := by
    have h1 := integral_sub (hhh_int.sub hrr_int) hJsh_int
    have h2 := integral_sub hhh_int hrr_int
    have h3 : ∫ p in S, Jker p.1 p.2 * (p.1 * hScal p.1 t + p.2 * hScal p.2 t) = 2 * IJr - 2 * IJ := by
      rw [setIntegral_congr_fun hS_meas hsh]
      have ha := integral_sub (hJr_int.add hJr_int2) (hJ_int_S.const_mul 2)
      have hb := integral_add hJr_int hJr_int2
      have hc : ∫ p in S, 2 * Jker p.1 p.2 = 2 * IJ := integral_const_mul 2 _
      change ∫ a in S, ((Jker a.1 a.2 * rScal a.1 t + Jker a.1 a.2 * rScal a.2 t) - 2 * Jker a.1 a.2) =
        (∫ a in S, (Jker a.1 a.2 * rScal a.1 t + Jker a.1 a.2 * rScal a.2 t)) - ∫ a in S, 2 * Jker a.1 a.2 at ha
      change ∫ a in S, (Jker a.1 a.2 * rScal a.1 t + Jker a.1 a.2 * rScal a.2 t) =
        IJr + ∫ a in S, Jker a.1 a.2 * rScal a.2 t at hb
      have heq_int : ∫ x in S, (Jker x.1 x.2 * rScal x.1 t + Jker x.1 x.2 * rScal x.2 t - 2 * Jker x.1 x.2) =
          ∫ a in S, ((Jker a.1 a.2 * rScal a.1 t + Jker a.1 a.2 * rScal a.2 t) - 2 * Jker a.1 a.2) := rfl
      rw [heq_int, ha, hb, hc, hswap_eq]; ring
    change ∫ a in S, ((hScal a.1 t * hScal a.2 t - rScal a.1 t * rScal a.2 t) -
      Jker a.1 a.2 * (a.1 * hScal a.1 t + a.2 * hScal a.2 t)) =
      (∫ a in S, (hScal a.1 t * hScal a.2 t - rScal a.1 t * rScal a.2 t)) -
        ∫ a in S, Jker a.1 a.2 * (a.1 * hScal a.1 t + a.2 * hScal a.2 t) at h1
    change ∫ a in S, (hScal a.1 t * hScal a.2 t - rScal a.1 t * rScal a.2 t) = Ihh - Irr at h2
    rw [h1, h2, h3]
  rw [hid_eq] at hid
  have h1 : Ihh / Real.pi ^ 2 = fScal t ^ 2 := by
    dsimp only [Ihh]
    rw [show (∫ p in S, hScal p.1 t * hScal p.2 t) =
      ∫ p, hScal p.1 t * hScal p.2 t ∂((volume.restrict (Set.Ioo (-1 : ℝ) 1)).prod
        (volume.restrict (Set.Ioo (-1 : ℝ) 1))) by rw [← hvol_S],
      integral_prod_mul (f := fun s => hScal s t) (g := fun v => hScal v t), ← sq]; unfold fScal; ring
  have h2 : Irr / Real.pi ^ 2 = qScal t ^ 2 := by
    dsimp only [Irr]
    rw [show (∫ p in S, rScal p.1 t * rScal p.2 t) =
      ∫ p, rScal p.1 t * rScal p.2 t ∂((volume.restrict (Set.Ioo (-1 : ℝ) 1)).prod
        (volume.restrict (Set.Ioo (-1 : ℝ) 1))) by rw [← hvol_S],
      integral_prod_mul (f := fun s => rScal s t) (g := fun v => rScal v t), ← sq]; unfold qScal; ring
  have h3 : IJ / Real.pi ^ 2 = 1 / 2 := by
    have h := integral_Jker_div_pi_sq
    rwa [div_eq_inv_mul]
  have hpi : Real.pi ^ 2 ≠ 0 := by positivity [Real.pi_pos]
  have h0 : (Ihh - Irr) - (2 * IJr - 2 * IJ) = 0 :=
    (mul_eq_zero.mp hid).resolve_left (inv_ne_zero hpi)
  have hdiv : ((Ihh - Irr) - (2 * IJr - 2 * IJ)) / Real.pi ^ 2 = 0 := by rw [h0, zero_div]
  have hexp : ((Ihh - Irr) - (2 * IJr - 2 * IJ)) / Real.pi ^ 2 =
      Ihh / Real.pi ^ 2 - Irr / Real.pi ^ 2 - 2 * IJr / Real.pi ^ 2 + 2 * (IJ / Real.pi ^ 2) := by
    field_simp [hpi]; ring
  linarith [h1, h2, h3, hdiv, hexp]

/-- Spectral calculus identity: `matQ T hT = symMatFun qScal T hT`. -/
theorem matQ_eq_symMatFun_qScal {N : ℕ} (T : Matrix (Fin N) (Fin N) ℝ) (hT : T.IsHermitian)
    (hspec : ∀ i, |hT.eigenvalues i| < 1) :
    matQ T hT = symMatFun qScal T hT := by
  unfold matQ matM
  have hM_eq : symMatFun (fun t => (Real.sqrt (1 - t ^ 2))⁻¹) T hT =
      symMatFun (fun t => (Real.sqrt (1 - t ^ 2))⁻¹) T hT := rfl
  rw [symMatFun_smul]
  refine symMatFun_congr hT fun i => ?_
  rw [qScal_eq (hspec i)]; ring

/-- Matrix identity `matQ T hT * matQ T hT = (1/4) • (matM T hT * matM T hT)`. -/
theorem matQ_sq_eq {N : ℕ} (T : Matrix (Fin N) (Fin N) ℝ) (hT : T.IsHermitian) :
    matQ T hT * matQ T hT = (1 / 4 : ℝ) • (matM T hT * matM T hT) := by
  unfold matQ; simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]; norm_num

/-- Entrywise Bochner integral commutes with `symMatFun` for `matRes`. -/
theorem integral_matRes_entry {N : ℕ} (T : Matrix (Fin N) (Fin N) ℝ) (hT : T.IsHermitian)
    (hspec : ∀ i, |hT.eigenvalues i| < 1) (i j : Fin N) :
    (∫ s in Set.Ioo (-1 : ℝ) 1, matRes s T hT i j) / Real.pi = matQ T hT i j := by
  rw [matQ_eq_symMatFun_qScal T hT hspec]
  unfold matRes symMatFun qScal
  set U : Matrix (Fin N) (Fin N) ℝ := (hT.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ)
  have hent : ∀ (f : ℝ → ℝ),
      (U * Matrix.diagonal (fun k => f (hT.eigenvalues k)) * Uᵀ) i j =
      ∑ k : Fin N, U i k * U j k * f (hT.eigenvalues k) := fun f => by
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    ring
  have heq : (fun s : ℝ => (U * Matrix.diagonal (fun k => rScal s (hT.eigenvalues k)) * Uᵀ) i j) =
      fun s : ℝ => ∑ k : Fin N, U i k * U j k * rScal s (hT.eigenvalues k) :=
    funext fun s => hent (rScal s)
  have hsum_int : ∀ (s : Finset (Fin N)),
      IntegrableOn (fun x => ∑ k ∈ s, U i k * U j k * rScal x (hT.eigenvalues k))
        (Set.Ioo (-1 : ℝ) 1) volume ∧
      ∫ x in Set.Ioo (-1 : ℝ) 1, ∑ k ∈ s, U i k * U j k * rScal x (hT.eigenvalues k) =
      ∑ k ∈ s, ∫ x in Set.Ioo (-1 : ℝ) 1, U i k * U j k * rScal x (hT.eigenvalues k) := fun s => by
    classical
    induction s using Finset.induction_on with
    | empty => simp [integrableOn_zero]
    | @insert a t ha ih =>
      simp_rw [Finset.sum_insert ha]
      have ha_int := (rScal_integrableOn (hspec a)).const_mul (U i a * U j a)
      exact ⟨ha_int.add ih.1, by rw [integral_add ha_int ih.1, ih.2]⟩
  rw [heq, (hsum_int Finset.univ).2]
  simp_rw [integral_const_mul, Finset.sum_div, mul_div_assoc]
  exact (hent (fun x => (∫ s in Set.Ioo (-1 : ℝ) 1, rScal s x) / Real.pi)).symm

/-- Entrywise Bochner integral for `matF`: `(∫_{-1}^1 matH s T hT i j ds) / π = matF T hT i j`. -/
theorem integral_matH_entry {N : ℕ} (T : Matrix (Fin N) (Fin N) ℝ) (hT : T.IsHermitian)
    (hspec : ∀ i, |hT.eigenvalues i| < 1) (i j : Fin N) :
    (∫ s in Set.Ioo (-1 : ℝ) 1, matH s T hT i j) / Real.pi = matF T hT i j := by
  unfold matF matH symMatFun fScal
  set U : Matrix (Fin N) (Fin N) ℝ := (hT.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ)
  have hent : ∀ (f : ℝ → ℝ),
      (U * Matrix.diagonal (fun k => f (hT.eigenvalues k)) * Uᵀ) i j =
      ∑ k : Fin N, U i k * U j k * f (hT.eigenvalues k) := fun f => by
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    ring
  have heq : (fun s : ℝ => (U * Matrix.diagonal (fun k => hScal s (hT.eigenvalues k)) * Uᵀ) i j) =
      fun s : ℝ => ∑ k : Fin N, U i k * U j k * hScal s (hT.eigenvalues k) :=
    funext fun s => hent (hScal s)
  have hsum_int : ∀ (s : Finset (Fin N)),
      IntegrableOn (fun x => ∑ k ∈ s, U i k * U j k * hScal x (hT.eigenvalues k))
        (Set.Ioo (-1 : ℝ) 1) volume ∧
      ∫ x in Set.Ioo (-1 : ℝ) 1, ∑ k ∈ s, U i k * U j k * hScal x (hT.eigenvalues k) =
      ∑ k ∈ s, ∫ x in Set.Ioo (-1 : ℝ) 1, U i k * U j k * hScal x (hT.eigenvalues k) := fun s => by
    classical
    induction s using Finset.induction_on with
    | empty => simp [integrableOn_zero]
    | @insert a t ha ih =>
      simp_rw [Finset.sum_insert ha]
      have ha_int := (hScal_integrableOn (hspec a)).const_mul (U i a * U j a)
      exact ⟨ha_int.add ih.1, by rw [integral_add ha_int ih.1, ih.2]⟩
  rw [heq, (hsum_int Finset.univ).2]
  simp_rw [integral_const_mul, Finset.sum_div, mul_div_assoc]
  exact (hent (fun x => (∫ s in Set.Ioo (-1 : ℝ) 1, hScal s x) / Real.pi)).symm

end DirichletHalfOrder
