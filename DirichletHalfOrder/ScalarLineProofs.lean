module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import DirichletHalfOrder.ScalarLine

/-!
# Proofs of the scalar line-integral bounds (`lem:overlap`, `lem:u`, `lem:t`)

This module proves the remaining bounds of Section 4:
* `Uint_div_sq_le`: `U(r) / r² ≤ c I(w) + (ω² - c) H(w)` for `0 < w = r/2 < 1` (`lem:overlap`).
* `Uint_div_sq_le_poly`: `U(r) / r² ≤ c (-log w - l) + b_2 l² + b_3 l³` (`lem:u`).
* `Tint_div_sq_le_Pstar` and `Tint_le_out`: mixed integral bounds (`lem:t`).
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Real BigOperators Topology

namespace DirichletHalfOrder

/-! ### Helper: `Pw` properties -/

theorem Pw_nonneg {w z : ℝ} (_hw : 0 ≤ w) (_hz : z ∈ Set.Icc w 1) :
    0 ≤ Pw w z := Real.sqrt_nonneg _

theorem Pw_pos {w z : ℝ} (hw0 : 0 < w) (hz : z ∈ Set.Ioo w 1) :
    0 < Pw w z := by
  unfold Pw
  refine Real.sqrt_pos.mpr (mul_pos ?_ ?_)
  · nlinarith [hz.1, hz.2, hw0]
  · rw [sub_pos, div_lt_one (lt_trans hw0 hz.1)]; exact hz.1

theorem Pw_sq {w z : ℝ} (hw0 : 0 < w) (hz : z ∈ Set.Icc w 1) :
    Pw w z ^ 2 = (1 - w * z) * (1 - w / z) := by
  unfold Pw
  refine Real.sq_sqrt (mul_nonneg ?_ ?_)
  · nlinarith [hz.1, hz.2, hw0]
  · rw [sub_nonneg, div_le_one (lt_of_lt_of_le hw0 hz.1)]; exact hz.1

theorem hasDerivAt_Pw {w z : ℝ} (hw0 : 0 < w) (_hw1 : w < 1) (hz : z ∈ Set.Ioo w 1) :
    HasDerivAt (Pw w) (w * (1 - z ^ 2) / (2 * z ^ 2 * Pw w z)) z := by
  have hz_pos : 0 < z := lt_trans hw0 hz.1
  have hinner_pos : 0 < (1 - w * z) * (1 - w / z) := mul_pos
    (by nlinarith [hz.1, hz.2, hw0]) (by rw [sub_pos, div_lt_one hz_pos]; exact hz.1)
  have h1 : HasDerivAt (fun t : ℝ => 1 - w * t) (-w) z :=
    (((hasDerivAt_id z).const_mul w).const_sub 1).congr_deriv (by ring)
  have h2 : HasDerivAt (fun t : ℝ => 1 - w / t) (w / z ^ 2) z := by
    have hinv : HasDerivAt (fun t : ℝ => t⁻¹) (-(z ^ 2)⁻¹) z := hasDerivAt_inv hz_pos.ne'
    have h := (hinv.const_mul w).const_sub 1
    have hfun : (fun t : ℝ => 1 - w * t⁻¹) = fun t : ℝ => 1 - w / t := by ext t; ring
    exact (by rwa [hfun] at h : HasDerivAt (fun t : ℝ => 1 - w / t) _ z).congr_deriv
      (by field_simp [hz_pos.ne'])
  have hprod := (h1.mul h2).sqrt hinner_pos.ne'
  refine hprod.congr_deriv ?_
  have hPne : Pw w z ≠ 0 := (Pw_pos hw0 hz).ne'
  change ((-w) * (1 - w / z) + (1 - w * z) * (w / z ^ 2)) / (2 * Pw w z) =
    w * (1 - z ^ 2) / (2 * z ^ 2 * Pw w z)
  field_simp [hz_pos.ne', hPne]; ring

/-! ### Lemma `lem:overlap` -/

private lemma Ioo_symm_ae_eq_union {a : ℝ} (ha : 0 < a) :
    Set.Ioo (-a) a =ᵐ[volume] Set.Ioo (-a) 0 ∪ Set.Ioo 0 a := by
  have hsub : Set.Ioo (-a) a \ (Set.Ioo (-a) 0 ∪ Set.Ioo 0 a) ⊆ {0} := by
    intro x ⟨hx, hnot⟩
    by_contra h0
    simp only [Set.mem_singleton_iff] at h0
    rcases lt_or_gt_of_ne h0 with hlt | hgt
    · exact hnot (Or.inl ⟨hx.1, hlt⟩)
    · exact hnot (Or.inr ⟨hgt, hx.2⟩)
  have hrev : Set.Ioo (-a) 0 ∪ Set.Ioo 0 a ⊆ Set.Ioo (-a) a := by
    intro x hx; rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨h1, lt_trans h2 ha⟩
    · exact ⟨lt_trans (neg_lt_zero.mpr ha) h1, h2⟩
  exact ae_eq_set.mpr ⟨measure_mono_null (t := {0}) hsub Real.volume_singleton,
    measure_mono_null (t := ∅) (by rw [Set.sdiff_eq_empty.mpr hrev]) measure_empty⟩

private lemma heven_integrableOn_Ioo {a : ℝ} (ha : 0 < a) (f : ℝ → ℝ)
    (hfev : ∀ u, f (-u) = f u) (hfpos : IntegrableOn f (Set.Ioo 0 a) volume) :
    IntegrableOn f (Set.Ioo (-a) a) volume := by
  have hpre : Neg.neg ⁻¹' Set.Ioo (0 : ℝ) a = Set.Ioo (-a) 0 := by
    ext u; simp only [Set.mem_preimage, Set.mem_Ioo]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
  have hneg_int : IntegrableOn f (Set.Ioo (-a) 0) volume := by
    have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding (s := Set.Ioo 0 a) (f := f) |>.mpr hfpos
    rw [hpre] at h
    exact h.congr_fun (fun u _ => hfev u) measurableSet_Ioo
  exact (hneg_int.union hfpos).congr_set_ae (Ioo_symm_ae_eq_union ha)

private lemma heven_integral_Ioo {a : ℝ} (ha : 0 < a) (f : ℝ → ℝ)
    (hfev : ∀ u, f (-u) = f u) (hfpos : IntegrableOn f (Set.Ioo 0 a) volume) :
    ∫ u in Set.Ioo (-a) a, f u = 2 * ∫ u in Set.Ioo (0 : ℝ) a, f u := by
  have hpre : Neg.neg ⁻¹' Set.Ioo (0 : ℝ) a = Set.Ioo (-a) 0 := by
    ext u; simp only [Set.mem_preimage, Set.mem_Ioo]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
  have hneg_int : IntegrableOn f (Set.Ioo (-a) 0) volume := by
    have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding (s := Set.Ioo 0 a) (f := f) |>.mpr hfpos
    rw [hpre] at h
    exact h.congr_fun (fun u _ => hfev u) measurableSet_Ioo
  have hneg_eq : ∫ u in Set.Ioo (-a) 0, f u = ∫ u in Set.Ioo 0 a, f u := by
    have hmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).restrict_preimage_emb
      (Homeomorph.neg ℝ).measurableEmbedding (Set.Ioo (0 : ℝ) a)
    rw [hpre] at hmp
    rw [← hmp.integral_comp (Homeomorph.neg ℝ).measurableEmbedding f]
    exact integral_congr_ae (Eventually.of_forall fun u => (hfev u).symm)
  rw [setIntegral_congr_set (Ioo_symm_ae_eq_union ha),
    setIntegral_union (Set.disjoint_iff.mpr fun x ⟨h1, h2⟩ => by linarith [h1.2, h2.1])
      measurableSet_Ioo hneg_int hfpos, hneg_eq]
  ring

set_option maxHeartbeats 800000 in
/-- Lemma `lem:overlap`: for `0 < w = r/2 < 1`,
`U(r) / r² ≤ c I(w) + (ω² - c) H(w)`. -/
theorem Uint_div_sq_le {w : ℝ} (hw0 : 0 < w) (hw1 : w < 1) :
    Uint (2 * w) / (2 * w) ^ 2 ≤ cC * Iint w + (omegaC ^ 2 - cC) * Hint w := by
  have hrat := four_omega_div_pi_sub_one_lt
  have hrat0 := four_omega_div_pi_sub_one_pos
  have hc_pos : 0 < cC := by unfold cC; norm_num
  have hcoeff_nn : 0 ≤ omegaC ^ 2 - cC := by unfold omegaC cC; norm_num
  have h1m_pos : 0 < 1 - w := sub_pos.mpr hw1
  -- Step 1: change variable `s = u - w`, giving `u ∈ (-(1-w), 1-w)`.
  let g (u : ℝ) : ℝ :=
    2 * vFun (2 * w) (u - w) +
      vFun (2 * w) (u - w) ^ 2 / (aFun (u - w) * bFun (2 * w) (u - w))
  let h (u : ℝ) : ℝ :=
    vFun (2 * w) (u - w) ^ 2 / (aFun (u - w) * bFun (2 * w) (u - w))
  have hset : {s ∈ Set.Ioo (-1 : ℝ) 1 | s + 2 * w < 1} = Set.Ioo (-1) (1 - 2 * w) := by
    ext s; simp only [Set.mem_ofPred_eq, Set.mem_Ioo]
    constructor
    · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, by linarith⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1, by linarith⟩, by linarith⟩
  -- Pointwise algebraic identities in terms of `u`.
  have h_even_v : ∀ u : ℝ, vFun (2 * w) (-u - w) = vFun (2 * w) (u - w) := fun u => by
    unfold vFun aFun bFun
    have h1 : 1 - (-u - w) ^ 2 = 1 - (u - w + 2 * w) ^ 2 := by ring
    have h2 : 1 - (-u - w + 2 * w) ^ 2 = 1 - (u - w) ^ 2 := by ring
    rw [h1, h2]; ring
  have h_even_ab : ∀ u : ℝ,
      aFun (-u - w) * bFun (2 * w) (-u - w) = aFun (u - w) * bFun (2 * w) (u - w) := fun u => by
    unfold aFun bFun
    have h1 : 1 - (-u - w) ^ 2 = 1 - (u - w + 2 * w) ^ 2 := by ring
    have h2 : 1 - (-u - w + 2 * w) ^ 2 = 1 - (u - w) ^ 2 := by ring
    rw [h1, h2, mul_comm]
  have h_even_g : ∀ u : ℝ, g (-u) = g u := fun u => by
    simp only [g, h_even_v, h_even_ab]
  have h_even_h : ∀ u : ℝ, h (-u) = h u := fun u => by
    simp only [h, h_even_v, h_even_ab]
  have h_id_g : ∀ u ∈ Set.Ioo (-(1 - w)) (1 - w),
      g u = 4 * w ^ 2 * u ^ 2 / (aFun (u - w) * bFun (2 * w) (u - w)) := by
    intro u hu
    have ha_pos : 0 < aFun (u - w) := Real.sqrt_pos.mpr (by nlinarith [hu.1, hu.2])
    have hb_pos : 0 < bFun (2 * w) (u - w) := Real.sqrt_pos.mpr (by nlinarith [hu.1, hu.2])
    have ha2 : aFun (u - w) ^ 2 = 1 - (u - w) ^ 2 :=
      Real.sq_sqrt (by nlinarith [hu.1, hu.2])
    have hb2 : bFun (2 * w) (u - w) ^ 2 = 1 - (u + w) ^ 2 := by
      unfold bFun; rw [show u - w + 2 * w = u + w by ring]
      exact Real.sq_sqrt (by nlinarith [hu.1, hu.2])
    unfold g vFun
    set a := aFun (u - w)
    set b := bFun (2 * w) (u - w)
    have hdiff : a ^ 2 - b ^ 2 = 4 * w * u := by linarith [ha2, hb2]
    have hab_ne : a * b ≠ 0 := (mul_pos ha_pos hb_pos).ne'
    have hkey : 2 * ((a - b) ^ 2 / 2) + ((a - b) ^ 2 / 2) ^ 2 / (a * b) =
        (a ^ 2 - b ^ 2) ^ 2 / (4 * (a * b)) := by
      field_simp [hab_ne]; ring
    rw [hkey, hdiff]; ring
  -- Pointwise domination of the `Uint` integrand by `c g + (ω² - c) h`.
  have hpt : ∀ s ∈ Set.Ioo (-1 : ℝ) (1 - 2 * w),
      (4 * omegaC / Real.pi - 1) * vFun (2 * w) s +
        omegaC ^ 2 * vFun (2 * w) s ^ 2 / (aFun s * bFun (2 * w) s) ≤
      cC * g (s + w) + (omegaC ^ 2 - cC) * h (s + w) := by
    intro s hs
    have hv_nn : 0 ≤ vFun (2 * w) s := by unfold vFun; positivity
    have heq : s + w - w = s := by ring
    simp only [g, h, heq]
    have h1 : (4 * omegaC / Real.pi - 1) * vFun (2 * w) s ≤ (2 * cC) * vFun (2 * w) s :=
      mul_le_mul_of_nonneg_right (by unfold cC omegaC; linarith [hrat]) hv_nn
    have hcomb : cC * (2 * vFun (2 * w) s + vFun (2 * w) s ^ 2 / (aFun s * bFun (2 * w) s)) +
        (omegaC ^ 2 - cC) * (vFun (2 * w) s ^ 2 / (aFun s * bFun (2 * w) s)) =
        (2 * cC) * vFun (2 * w) s + omegaC ^ 2 * (vFun (2 * w) s ^ 2 / (aFun s * bFun (2 * w) s)) := by
      ring
    rw [hcomb]
    have hmul_eq : omegaC ^ 2 * (vFun (2 * w) s ^ 2 / (aFun s * bFun (2 * w) s)) =
        omegaC ^ 2 * vFun (2 * w) s ^ 2 / (aFun s * bFun (2 * w) s) := by ring
    rw [hmul_eq]; linarith [h1]
  -- Compute the substitution integrals for `g` and `h` on `(0, 1 - w)`.
  have hsub_u_I : ∀ z ∈ Set.Ioo w 1,
      aFun (Pw w z - w) * bFun (2 * w) (Pw w z - w) = w * (1 - z ^ 2) / z := by
    intro z hz
    have hz_pos : 0 < z := lt_trans hw0 hz.1
    set u := Pw w z
    have hu_sq : u ^ 2 = (1 - w * z) * (1 - w / z) := Pw_sq hw0 ⟨hz.1.le, hz.2.le⟩
    have ha_nn : 0 ≤ 1 - (u - w) ^ 2 := by
      have : 1 - (u - w) ^ 2 = w * (z + 1 / z - 2 * w) + 2 * w * u := by
        have := hu_sq; field_simp [hz_pos.ne'] at this ⊢; linarith
      have hu_nn : 0 ≤ u := Real.sqrt_nonneg _
      have : 0 ≤ z + 1 / z - 2 * w := by
        have : 2 ≤ z + 1 / z := by
          have hd : z + 1 / z - 2 = (z - 1) ^ 2 / z := by field_simp [hz_pos.ne']; ring
          linarith [div_nonneg (sq_nonneg (z - 1)) hz_pos.le]
        linarith
      nlinarith
    have hb_nn : 0 ≤ 1 - (u - w + 2 * w) ^ 2 := by
      have : u < 1 - w := by
        have : u ^ 2 < (1 - w) ^ 2 := by
          rw [hu_sq]
          have : (1 - w) ^ 2 - (1 - w * z) * (1 - w / z) = w * (1 - z) ^ 2 / z := by
            field_simp [hz_pos.ne']; ring
          have hpos : 0 < w * (1 - z) ^ 2 / z := div_pos (mul_pos hw0 (pow_pos (sub_pos.mpr hz.2) 2)) hz_pos
          linarith
        nlinarith [Real.sqrt_nonneg ((1 - w * z) * (1 - w / z))]
      have hnn : 0 ≤ u := Real.sqrt_nonneg _
      have heq : u - w + 2 * w = u + w := by ring
      rw [heq]; nlinarith [hw0, hnn]
    unfold aFun bFun
    rw [← Real.sqrt_mul ha_nn]
    have hprod_eq : (1 - (u - w) ^ 2) * (1 - (u - w + 2 * w) ^ 2) = (w * (1 - z ^ 2) / z) ^ 2 := by
      have h1 : (1 - (u - w) ^ 2) * (1 - (u - w + 2 * w) ^ 2) =
          (1 - u ^ 2 - w ^ 2) ^ 2 - 4 * w ^ 2 * u ^ 2 := by ring
      rw [h1, hu_sq]
      field_simp [hz_pos.ne']; ring
    rw [hprod_eq, Real.sqrt_sq (div_nonneg (mul_nonneg hw0.le (by nlinarith [hz.2, hz_pos])) hz_pos.le)]
  have hsub_u_v : ∀ z ∈ Set.Ioo w 1,
      vFun (2 * w) (Pw w z - w) = 2 * w * (z - w) := by
    intro z hz
    have hz_pos : 0 < z := lt_trans hw0 hz.1
    set u := Pw w z
    have hu_sq : u ^ 2 = (1 - w * z) * (1 - w / z) := Pw_sq hw0 ⟨hz.1.le, hz.2.le⟩
    have hu_lt : u < 1 - w := by
      have : u ^ 2 < (1 - w) ^ 2 := by
        rw [hu_sq]
        have : (1 - w) ^ 2 - (1 - w * z) * (1 - w / z) = w * (1 - z) ^ 2 / z := by
          field_simp [hz_pos.ne']; ring
        have hpos : 0 < w * (1 - z) ^ 2 / z := div_pos (mul_pos hw0 (pow_pos (sub_pos.mpr hz.2) 2)) hz_pos
        linarith
      nlinarith [Real.sqrt_nonneg ((1 - w * z) * (1 - w / z))]
    have hu_pos : 0 < u := Pw_pos hw0 hz
    have ha2 : aFun (u - w) ^ 2 = 1 - (u - w) ^ 2 := Real.sq_sqrt (by nlinarith)
    have hb2 : bFun (2 * w) (u - w) ^ 2 = 1 - (u - w + 2 * w) ^ 2 := Real.sq_sqrt (by nlinarith)
    have hab : aFun (u - w) * bFun (2 * w) (u - w) = w * (1 - z ^ 2) / z := hsub_u_I z hz
    unfold vFun
    have : (aFun (u - w) - bFun (2 * w) (u - w)) ^ 2 / 2 =
        (aFun (u - w) ^ 2 + bFun (2 * w) (u - w) ^ 2 -
          2 * (aFun (u - w) * bFun (2 * w) (u - w))) / 2 := by ring
    rw [this, ha2, hb2, hab]
    have h1 : 1 - (u - w) ^ 2 + (1 - (u - w + 2 * w) ^ 2) = 2 * (1 - u ^ 2 - w ^ 2) := by ring
    rw [h1, hu_sq]
    field_simp [hz_pos.ne']; ring
  -- Integral identities using `intervalIntegral.integral_comp_mul_deriv`.
  have hcont_Pw : ContinuousOn (Pw w) (Set.Icc w 1) := by
    unfold Pw
    refine Real.continuous_sqrt.comp_continuousOn ?_
    refine (continuousOn_const.sub (continuousOn_const.mul continuousOn_id)).mul ?_
    exact continuousOn_const.sub (continuousOn_const.div continuousOn_id fun z hz =>
      (lt_of_lt_of_le hw0 hz.1).ne')
  have hI_int_eq : 2 * (∫ u in Set.Ioo (0 : ℝ) (1 - w), g u) / (2 * w) ^ 2 = Iint w := by
    have hPw_w : Pw w w = 0 := by unfold Pw; simp [div_self hw0.ne']
    have hPw_1 : Pw w 1 = 1 - w := by
      unfold Pw; simp [div_one]; rw [← sq, Real.sqrt_sq h1m_pos.le]
    have hI_cont : ContinuousOn (fun z => Pw w z / z) (Set.Icc w 1) :=
      hcont_Pw.div continuousOn_id fun z hz => (lt_of_lt_of_le hw0 hz.1).ne'
    have hI_ii : IntervalIntegrable (fun z => Pw w z / z) volume w 1 :=
      hI_cont.intervalIntegrable_of_Icc hw1.le
    -- Change of variable via FTC on `∫_w^z (Pw w t / t) dt` compared with `∫_0^{Pw w z} g(u) du`!
    -- Even cleaner: use `integral_image_eq_integral_abs_deriv_smul` on `Set.Ioo w 1`.
    have hderiv_on : ∀ z ∈ Set.Ioo w 1,
        HasDerivWithinAt (Pw w) (w * (1 - z ^ 2) / (2 * z ^ 2 * Pw w z)) (Set.Ioo w 1) z :=
      fun z hz => (hasDerivAt_Pw hw0 hw1 hz).hasDerivWithinAt
    have hinj : Set.InjOn (Pw w) (Set.Ioo w 1) := by
      have hmono : StrictMonoOn (Pw w) (Set.Ioo w 1) :=
        strictMonoOn_of_deriv_pos (convex_Ioo w 1) (hcont_Pw.mono Set.Ioo_subset_Icc_self)
          fun z hz => by
            rw [interior_Ioo] at hz
            rw [(hasDerivAt_Pw hw0 hw1 hz).deriv]
            have hz_pos : 0 < z := lt_trans hw0 hz.1
            exact div_pos (mul_pos hw0 (by nlinarith [hz.2, hz_pos]))
              (mul_pos (by positivity) (Pw_pos hw0 hz))
      exact hmono.injOn
    have himg : Pw w '' Set.Ioo w 1 = Set.Ioo 0 (1 - w) := by
      have hmono : StrictMonoOn (Pw w) (Set.Icc w 1) :=
        strictMonoOn_of_deriv_pos (convex_Icc w 1) hcont_Pw fun z hz => by
          rw [interior_Icc] at hz
          rw [(hasDerivAt_Pw hw0 hw1 hz).deriv]
          have hz_pos : 0 < z := lt_trans hw0 hz.1
          exact div_pos (mul_pos hw0 (by nlinarith [hz.2, hz_pos]))
            (mul_pos (by positivity) (Pw_pos hw0 hz))
      ext u; constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨by simpa [hPw_w] using hmono ⟨le_rfl, hw1.le⟩ ⟨hz.1.le, hz.2.le⟩ hz.1,
               by simpa [hPw_1] using hmono ⟨hz.1.le, hz.2.le⟩ ⟨hw1.le, le_rfl⟩ hz.2⟩
      · intro hu
        have hmem : u ∈ Set.Icc (Pw w w) (Pw w 1) := by rw [hPw_w, hPw_1]; exact ⟨hu.1.le, hu.2.le⟩
        obtain ⟨z, hz, hzu⟩ := intermediate_value_Icc hw1.le hcont_Pw hmem
        have hz_lt1 : z < 1 := lt_of_le_of_ne hz.2 fun h => by
          subst h; rw [hPw_1] at hzu; linarith [hu.2]
        have hz_gtw : w < z := lt_of_le_of_ne hz.1 fun h => by
          subst h; rw [hPw_w] at hzu; linarith [hu.1]
        exact ⟨z, ⟨hz_gtw, hz_lt1⟩, hzu⟩
    have hcov := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
      measurableSet_Ioo hderiv_on hinj g
    rw [himg] at hcov
    have hcongr : ∀ z ∈ Set.Ioo w 1,
        |w * (1 - z ^ 2) / (2 * z ^ 2 * Pw w z)| • g (Pw w z) = 2 * w ^ 2 * (Pw w z / z) := by
      intro z hz
      have hz_pos : 0 < z := lt_trans hw0 hz.1
      have hP_pos : 0 < Pw w z := Pw_pos hw0 hz
      have hd_pos : 0 < w * (1 - z ^ 2) / (2 * z ^ 2 * Pw w z) :=
        div_pos (mul_pos hw0 (by nlinarith [hz.2, hz_pos])) (by positivity)
      rw [smul_eq_mul, abs_of_pos hd_pos, h_id_g (Pw w z) (by
        have hP_lt : Pw w z < 1 - w := (by rw [← himg]; exact ⟨z, hz, rfl⟩ : Pw w z ∈ Set.Ioo 0 (1 - w)).2
        exact ⟨by linarith, hP_lt⟩), hsub_u_I z hz]
      have h1mz2 : 1 - z ^ 2 ≠ 0 := (by nlinarith [hz.2, hz_pos] : 0 < 1 - z ^ 2).ne'
      field_simp [hz_pos.ne', hP_pos.ne', hw0.ne', h1mz2]
      ring
    rw [hcov, setIntegral_congr_fun measurableSet_Ioo hcongr, integral_const_mul]
    unfold Iint; field_simp [hw0.ne']
  have hH_int_eq : 2 * (∫ u in Set.Ioo (0 : ℝ) (1 - w), h u) / (2 * w) ^ 2 = Hint w := by
    have hPw_w : Pw w w = 0 := by unfold Pw; simp [div_self hw0.ne']
    have hPw_1 : Pw w 1 = 1 - w := by
      unfold Pw; simp [div_one]; rw [← sq, Real.sqrt_sq h1m_pos.le]
    have hderiv_on : ∀ z ∈ Set.Ioo w 1,
        HasDerivWithinAt (Pw w) (w * (1 - z ^ 2) / (2 * z ^ 2 * Pw w z)) (Set.Ioo w 1) z :=
      fun z hz => (hasDerivAt_Pw hw0 hw1 hz).hasDerivWithinAt
    have hinj : Set.InjOn (Pw w) (Set.Ioo w 1) := by
      have hmono : StrictMonoOn (Pw w) (Set.Ioo w 1) :=
        strictMonoOn_of_deriv_pos (convex_Ioo w 1) (hcont_Pw.mono Set.Ioo_subset_Icc_self)
          fun z hz => by
            rw [interior_Ioo] at hz
            rw [(hasDerivAt_Pw hw0 hw1 hz).deriv]
            have hz_pos : 0 < z := lt_trans hw0 hz.1
            exact div_pos (mul_pos hw0 (by nlinarith [hz.2, hz_pos]))
              (mul_pos (by positivity) (Pw_pos hw0 hz))
      exact hmono.injOn
    have himg : Pw w '' Set.Ioo w 1 = Set.Ioo 0 (1 - w) := by
      have hmono : StrictMonoOn (Pw w) (Set.Icc w 1) :=
        strictMonoOn_of_deriv_pos (convex_Icc w 1) hcont_Pw fun z hz => by
          rw [interior_Icc] at hz
          rw [(hasDerivAt_Pw hw0 hw1 hz).deriv]
          have hz_pos : 0 < z := lt_trans hw0 hz.1
          exact div_pos (mul_pos hw0 (by nlinarith [hz.2, hz_pos]))
            (mul_pos (by positivity) (Pw_pos hw0 hz))
      ext u; constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨by simpa [hPw_w] using hmono ⟨le_rfl, hw1.le⟩ ⟨hz.1.le, hz.2.le⟩ hz.1,
               by simpa [hPw_1] using hmono ⟨hz.1.le, hz.2.le⟩ ⟨hw1.le, le_rfl⟩ hz.2⟩
      · intro hu
        have hmem : u ∈ Set.Icc (Pw w w) (Pw w 1) := by rw [hPw_w, hPw_1]; exact ⟨hu.1.le, hu.2.le⟩
        obtain ⟨z, hz, hzu⟩ := intermediate_value_Icc hw1.le hcont_Pw hmem
        have hz_lt1 : z < 1 := lt_of_le_of_ne hz.2 fun h => by
          subst h; rw [hPw_1] at hzu; linarith [hu.2]
        have hz_gtw : w < z := lt_of_le_of_ne hz.1 fun h => by
          subst h; rw [hPw_w] at hzu; linarith [hu.1]
        exact ⟨z, ⟨hz_gtw, hz_lt1⟩, hzu⟩
    have hcov := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
      measurableSet_Ioo hderiv_on hinj h
    rw [himg] at hcov
    have hcongr : ∀ z ∈ Set.Ioo w 1,
        |w * (1 - z ^ 2) / (2 * z ^ 2 * Pw w z)| • h (Pw w z) =
          2 * w ^ 2 * (Pw w z * (z - w) / (1 - w * z)) := by
      intro z hz
      have hz_pos : 0 < z := lt_trans hw0 hz.1
      have hP_pos : 0 < Pw w z := Pw_pos hw0 hz
      have h1mwz_pos : 0 < 1 - w * z := by nlinarith [hz.2, hw0]
      have hd_pos : 0 < w * (1 - z ^ 2) / (2 * z ^ 2 * Pw w z) :=
        div_pos (mul_pos hw0 (by nlinarith [hz.2, hz_pos])) (by positivity)
      rw [smul_eq_mul, abs_of_pos hd_pos]
      unfold h
      rw [hsub_u_v z hz, hsub_u_I z hz]
      have h1mz2 : 1 - z ^ 2 ≠ 0 := (by nlinarith [hz.2, hz_pos] : 0 < 1 - z ^ 2).ne'
      have hPsq : Pw w z ^ 2 = (1 - w * z) * (1 - w / z) := Pw_sq hw0 ⟨hz.1.le, hz.2.le⟩
      have hkey : (z - w) ^ 2 / (z * Pw w z) = Pw w z * (z - w) / (1 - w * z) := by
        rw [div_eq_div_iff (mul_pos hz_pos hP_pos).ne' h1mwz_pos.ne']
        calc (z - w) ^ 2 * (1 - w * z)
            = z * (z - w) * ((1 - w * z) * (1 - w / z)) := by field_simp [hz_pos.ne']
          _ = z * (z - w) * Pw w z ^ 2 := by rw [hPsq]
          _ = Pw w z * (z - w) * (z * Pw w z) := by ring
      calc w * (1 - z ^ 2) / (2 * z ^ 2 * Pw w z) *
            ((2 * w * (z - w)) ^ 2 / (w * (1 - z ^ 2) / z))
          = 2 * w ^ 2 * ((z - w) ^ 2 / (z * Pw w z)) := by
              field_simp [hz_pos.ne', hP_pos.ne', hw0.ne', h1mz2]
        _ = 2 * w ^ 2 * (Pw w z * (z - w) / (1 - w * z)) := by rw [hkey]
    rw [hcov, setIntegral_congr_fun measurableSet_Ioo hcongr, integral_const_mul]
    unfold Hint; field_simp [hw0.ne']
  -- Integrability of `g` and `h` on `(-(1-w), 1-w)` (from integrability of `Iint` and `Hint`).
  have hg_int_pos : IntegrableOn g (Set.Ioo 0 (1 - w)) volume := by
    have hI_cont : ContinuousOn (fun z => Pw w z / z) (Set.Icc w 1) :=
      hcont_Pw.div continuousOn_id fun z hz => (lt_of_lt_of_le hw0 hz.1).ne'
    have hI_int : IntegrableOn (fun z => 2 * w ^ 2 * (Pw w z / z)) (Set.Ioo w 1) volume :=
      ((hI_cont.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self).const_mul _)
    have hderiv_on : ∀ z ∈ Set.Ioo w 1,
        HasDerivWithinAt (Pw w) (w * (1 - z ^ 2) / (2 * z ^ 2 * Pw w z)) (Set.Ioo w 1) z :=
      fun z hz => (hasDerivAt_Pw hw0 hw1 hz).hasDerivWithinAt
    have hinj : Set.InjOn (Pw w) (Set.Ioo w 1) := by
      have hmono : StrictMonoOn (Pw w) (Set.Ioo w 1) :=
        strictMonoOn_of_deriv_pos (convex_Ioo w 1) (hcont_Pw.mono Set.Ioo_subset_Icc_self)
          fun z hz => by
            rw [interior_Ioo] at hz
            rw [(hasDerivAt_Pw hw0 hw1 hz).deriv]
            have hz_pos : 0 < z := lt_trans hw0 hz.1
            exact div_pos (mul_pos hw0 (by nlinarith [hz.2, hz_pos]))
              (mul_pos (by positivity) (Pw_pos hw0 hz))
      exact hmono.injOn
    have himg : Pw w '' Set.Ioo w 1 = Set.Ioo 0 (1 - w) := by
      have hPw_w : Pw w w = 0 := by unfold Pw; simp [div_self hw0.ne']
      have hPw_1 : Pw w 1 = 1 - w := by
        unfold Pw; simp [div_one]; rw [← sq, Real.sqrt_sq h1m_pos.le]
      have hmono : StrictMonoOn (Pw w) (Set.Icc w 1) :=
        strictMonoOn_of_deriv_pos (convex_Icc w 1) hcont_Pw fun z hz => by
          rw [interior_Icc] at hz
          rw [(hasDerivAt_Pw hw0 hw1 hz).deriv]
          have hz_pos : 0 < z := lt_trans hw0 hz.1
          exact div_pos (mul_pos hw0 (by nlinarith [hz.2, hz_pos]))
            (mul_pos (by positivity) (Pw_pos hw0 hz))
      ext u; constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨by simpa [hPw_w] using hmono ⟨le_rfl, hw1.le⟩ ⟨hz.1.le, hz.2.le⟩ hz.1,
               by simpa [hPw_1] using hmono ⟨hz.1.le, hz.2.le⟩ ⟨hw1.le, le_rfl⟩ hz.2⟩
      · intro hu
        have hmem : u ∈ Set.Icc (Pw w w) (Pw w 1) := by rw [hPw_w, hPw_1]; exact ⟨hu.1.le, hu.2.le⟩
        obtain ⟨z, hz, hzu⟩ := intermediate_value_Icc hw1.le hcont_Pw hmem
        have hz_lt1 : z < 1 := lt_of_le_of_ne hz.2 fun h => by
          subst h; rw [hPw_1] at hzu; linarith [hu.2]
        have hz_gtw : w < z := lt_of_le_of_ne hz.1 fun h => by
          subst h; rw [hPw_w] at hzu; linarith [hu.1]
        exact ⟨z, ⟨hz_gtw, hz_lt1⟩, hzu⟩
    rw [← himg]
    refine (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
      (f := Pw w) hderiv_on hinj g).mpr ?_
    refine hI_int.congr_fun (fun z hz => ?_) measurableSet_Ioo
    have hz_pos : 0 < z := lt_trans hw0 hz.1
    have h1mz2_pos : 0 < 1 - z ^ 2 := by
      have hz2 : z ^ 2 < 1 := by
        rw [sq]; exact (mul_lt_mul_of_pos_left hz.2 hz_pos).trans (by linarith [hz.2])
      exact sub_pos.mpr hz2
    have h1mz2 : 1 - z ^ 2 ≠ 0 := h1mz2_pos.ne'
    have hP_pos : 0 < Pw w z := Pw_pos hw0 hz
    have hd_pos : 0 < w * (1 - z ^ 2) / (2 * z ^ 2 * Pw w z) :=
      div_pos (mul_pos hw0 h1mz2_pos)
        (mul_pos (mul_pos (by norm_num) (sq_pos_of_pos hz_pos)) hP_pos)
    rw [smul_eq_mul, abs_of_pos hd_pos]
    have hP_mem : Pw w z ∈ Set.Ioo (0 : ℝ) (1 - w) := by
      rw [← himg]; exact ⟨z, hz, rfl⟩
    rw [h_id_g (Pw w z) ⟨by linarith only [hP_mem.1, h1m_pos], hP_mem.2⟩, hsub_u_I z hz]
    field_simp [hz_pos.ne', hP_pos.ne', hw0.ne', h1mz2]; norm_num
  have hh_int_pos : IntegrableOn h (Set.Ioo 0 (1 - w)) volume := by
    refine hg_int_pos.mono' ?_ ?_
    · have hcont_u : ContinuousOn h (Set.Ioo 0 (1 - w)) := by
        have ha_c : ContinuousOn (fun u => aFun (u - w)) (Set.Ioo 0 (1 - w)) :=
          Real.continuous_sqrt.comp_continuousOn (continuousOn_const.sub ((continuousOn_id.sub continuousOn_const).pow 2))
        have hb_c : ContinuousOn (fun u => bFun (2 * w) (u - w)) (Set.Ioo 0 (1 - w)) :=
          Real.continuous_sqrt.comp_continuousOn (continuousOn_const.sub (((continuousOn_id.sub continuousOn_const).add continuousOn_const).pow 2))
        have hv_c : ContinuousOn (fun u => vFun (2 * w) (u - w)) (Set.Ioo 0 (1 - w)) :=
          ((ha_c.sub hb_c).pow 2).div_const 2
        refine (hv_c.pow 2).div (ha_c.mul hb_c) fun u hu => ?_
        have h1pos : 0 < 1 - (u - w) ^ 2 := by
          have hlo : -1 < u - w := by linarith only [hu.1, hw1]
          have hhi : u - w < 1 := by linarith only [hu.2, hw0]
          exact sub_pos.mpr ((sq_lt_one_iff_abs_lt_one _).mpr (abs_lt.mpr ⟨hlo, hhi⟩))
        have h2pos : 0 < 1 - (u - w + 2 * w) ^ 2 := by
          rw [show u - w + 2 * w = u + w by ring]
          have hlo : -1 < u + w := by linarith only [hu.1, hw0]
          have hhi : u + w < 1 := by linarith only [hu.2]
          exact sub_pos.mpr ((sq_lt_one_iff_abs_lt_one _).mpr (abs_lt.mpr ⟨hlo, hhi⟩))
        exact (mul_pos (Real.sqrt_pos.mpr h1pos) (Real.sqrt_pos.mpr h2pos)).ne'
      exact hcont_u.aestronglyMeasurable measurableSet_Ioo
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      have h_nn : 0 ≤ h u := by
        unfold h
        exact div_nonneg (sq_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      have hv_nn : 0 ≤ vFun (2 * w) (u - w) := by unfold vFun; positivity
      rw [Real.norm_eq_abs, abs_of_nonneg h_nn]
      show h u ≤ 2 * vFun (2 * w) (u - w) + h u
      linarith only [hv_nn]
  have heven_int : ∀ (f : ℝ → ℝ), (∀ u, f (-u) = f u) → IntegrableOn f (Set.Ioo 0 (1 - w)) volume →
      ∫ u in Set.Ioo (-(1 - w)) (1 - w), f u = 2 * ∫ u in Set.Ioo (0 : ℝ) (1 - w), f u :=
    heven_integral_Ioo h1m_pos
  have heven_intOn : ∀ (f : ℝ → ℝ), (∀ u, f (-u) = f u) → IntegrableOn f (Set.Ioo 0 (1 - w)) volume →
      IntegrableOn f (Set.Ioo (-(1 - w)) (1 - w)) volume :=
    heven_integrableOn_Ioo h1m_pos
  have hg_int : IntegrableOn g (Set.Ioo (-(1 - w)) (1 - w)) volume := heven_intOn g h_even_g hg_int_pos
  have hh_int : IntegrableOn h (Set.Ioo (-(1 - w)) (1 - w)) volume := heven_intOn h h_even_h hh_int_pos
  have hUint_le : Uint (2 * w) ≤
      cC * (∫ u in Set.Ioo (-(1 - w)) (1 - w), g u) +
      (omegaC ^ 2 - cC) * (∫ u in Set.Ioo (-(1 - w)) (1 - w), h u) := by
    unfold Uint; rw [hset]
    have hshift_eq : ∫ s in Set.Ioo (-1 : ℝ) (1 - 2 * w),
        (cC * g (s + w) + (omegaC ^ 2 - cC) * h (s + w)) =
        ∫ u in Set.Ioo (-(1 - w)) (1 - w), (cC * g u + (omegaC ^ 2 - cC) * h u) := by
      have hpre : (fun s => s + w) ⁻¹' Set.Ioo (-(1 - w)) (1 - w) = Set.Ioo (-1 : ℝ) (1 - 2 * w) := by
        ext s; simp only [Set.mem_preimage, Set.mem_Ioo]
        constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith only [h1, h2]
      have hmp := (measurePreserving_add_right (volume : Measure ℝ) w).restrict_preimage_emb
        (Homeomorph.addRight w).measurableEmbedding (Set.Ioo (-(1 - w)) (1 - w))
      rw [hpre] at hmp
      exact hmp.integral_comp (Homeomorph.addRight w).measurableEmbedding
        (fun u => cC * g u + (omegaC ^ 2 - cC) * h u)
    have hdom_int : IntegrableOn (fun s => cC * g (s + w) + (omegaC ^ 2 - cC) * h (s + w))
        (Set.Ioo (-1 : ℝ) (1 - 2 * w)) volume := by
      have hgh : IntegrableOn (fun u => cC * g u + (omegaC ^ 2 - cC) * h u)
          (Set.Ioo (-(1 - w)) (1 - w)) volume :=
        (hg_int.const_mul cC).add (hh_int.const_mul (omegaC ^ 2 - cC))
      have hmp := measurePreserving_add_right (volume : Measure ℝ) w
      have h := hmp.integrableOn_comp_preimage (Homeomorph.addRight w).measurableEmbedding
        (s := Set.Ioo (-(1 - w)) (1 - w)) (f := fun u => cC * g u + (omegaC ^ 2 - cC) * h u) |>.mpr hgh
      have hpre : (fun s => s + w) ⁻¹' Set.Ioo (-(1 - w)) (1 - w) = Set.Ioo (-1 : ℝ) (1 - 2 * w) := by
        ext s; simp only [Set.mem_preimage, Set.mem_Ioo]
        constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith only [h1, h2]
      rwa [hpre] at h
    have hU_int : IntegrableOn (fun s => (4 * omegaC / Real.pi - 1) * vFun (2 * w) s +
        omegaC ^ 2 * vFun (2 * w) s ^ 2 / (aFun s * bFun (2 * w) s))
        (Set.Ioo (-1 : ℝ) (1 - 2 * w)) volume := by
      refine hdom_int.mono' ?_ ?_
      · have ha_c : ContinuousOn aFun (Set.Ioo (-1) (1 - 2 * w)) :=
          Real.continuous_sqrt.comp_continuousOn (continuousOn_const.sub (continuousOn_id.pow 2))
        have hb_c : ContinuousOn (bFun (2 * w)) (Set.Ioo (-1) (1 - 2 * w)) :=
          Real.continuous_sqrt.comp_continuousOn (continuousOn_const.sub ((continuousOn_id.add continuousOn_const).pow 2))
        have hv_c : ContinuousOn (vFun (2 * w)) (Set.Ioo (-1) (1 - 2 * w)) :=
          ((ha_c.sub hb_c).pow 2).div_const 2
        refine ((continuousOn_const.mul hv_c).add
          ((continuousOn_const.mul (hv_c.pow 2)).div (ha_c.mul hb_c) fun s hs => ?_)).aestronglyMeasurable measurableSet_Ioo
        have h1 : 0 < 1 - s ^ 2 :=
          sub_pos.mpr ((sq_lt_one_iff_abs_lt_one _).mpr
            (abs_lt.mpr ⟨hs.1, by linarith only [hs.2, hw0]⟩))
        have h2 : 0 < 1 - (s + 2 * w) ^ 2 :=
          sub_pos.mpr ((sq_lt_one_iff_abs_lt_one _).mpr
            (abs_lt.mpr ⟨by linarith only [hs.1, hw0], by linarith only [hs.2]⟩))
        exact (mul_pos (Real.sqrt_pos.mpr h1) (Real.sqrt_pos.mpr h2)).ne'
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        have hv_nn : 0 ≤ vFun (2 * w) s := by unfold vFun; positivity
        have hnn : 0 ≤ (4 * omegaC / Real.pi - 1) * vFun (2 * w) s +
            omegaC ^ 2 * vFun (2 * w) s ^ 2 / (aFun s * bFun (2 * w) s) :=
          add_nonneg (mul_nonneg hrat0.le hv_nn)
            (div_nonneg (by positivity) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
        rw [Real.norm_eq_abs, abs_of_nonneg hnn]
        exact hpt s hs
    calc _ ≤ ∫ s in Set.Ioo (-1 : ℝ) (1 - 2 * w),
              (cC * g (s + w) + (omegaC ^ 2 - cC) * h (s + w)) :=
          setIntegral_mono_on hU_int hdom_int measurableSet_Ioo hpt
      _ = ∫ u in Set.Ioo (-(1 - w)) (1 - w), (cC * g u + (omegaC ^ 2 - cC) * h u) := hshift_eq
      _ = _ := by
          rw [integral_add (hg_int.const_mul cC) (hh_int.const_mul (omegaC ^ 2 - cC)),
            integral_const_mul, integral_const_mul]
  calc Uint (2 * w) / (2 * w) ^ 2
      ≤ (cC * (∫ u in Set.Ioo (-(1 - w)) (1 - w), g u) +
          (omegaC ^ 2 - cC) * (∫ u in Set.Ioo (-(1 - w)) (1 - w), h u)) / (2 * w) ^ 2 :=
        div_le_div_of_nonneg_right hUint_le (by positivity)
    _ = cC * ((2 * ∫ u in Set.Ioo 0 (1 - w), g u) / (2 * w) ^ 2) +
          (omegaC ^ 2 - cC) * ((2 * ∫ u in Set.Ioo 0 (1 - w), h u) / (2 * w) ^ 2) := by
        rw [heven_int g h_even_g hg_int_pos, heven_int h h_even_h hh_int_pos]; ring
    _ = cC * Iint w + (omegaC ^ 2 - cC) * Hint w := by rw [hI_int_eq, hH_int_eq]

/-! ### Lemma `lem:u` -/

/-- Auxiliary kernel `D(l, t) = √t / √((1 - l(1-t))(1 + (1-l)(1-t)))`. -/
noncomputable def Dker (l t : ℝ) : ℝ :=
  Real.sqrt t / Real.sqrt ((1 - l * (1 - t)) * (1 + (1 - l) * (1 - t)))

theorem Dker_nonneg {l t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) : 0 ≤ Dker l t := by
  unfold Dker; positivity

theorem Dker_le_one {l t : ℝ} (hl0 : 0 ≤ l) (hl1 : l ≤ 1) (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    Dker l t ≤ 1 := by
  unfold Dker
  have ht0 : 0 < t := ht.1
  have ht1 : t < 1 := ht.2
  have hden_ge : t ≤ (1 - l * (1 - t)) * (1 + (1 - l) * (1 - t)) := by
    have h1 : t ≤ 1 - l * (1 - t) := by nlinarith
    have h2 : 1 ≤ 1 + (1 - l) * (1 - t) := by nlinarith
    nlinarith
  exact (div_le_one (Real.sqrt_pos.mpr (lt_of_lt_of_le ht0 hden_ge))).mpr
    (Real.sqrt_le_sqrt hden_ge)

/-- `l ↦ D(l, t)` is convex on `[0, 1]` for every `t ∈ (0, 1)`. -/
theorem Dker_le_chord {l t : ℝ} (hl0 : 0 ≤ l) (hl1 : l ≤ 1) (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    Dker l t ≤ (1 - l) * Dker 0 t + l * Dker 1 t := by
  have ht0 : 0 < t := ht.1
  have ht1 : 0 < 1 - t := sub_pos.mpr ht.2
  -- Generic lemma: `x ↦ x^{-1/2}` is convex on `(0, ∞)`.
  have hinv_sqrt_cvx : ∀ (x y α : ℝ), 0 < x → 0 < y → 0 ≤ α → α ≤ 1 →
      ((α * x + (1 - α) * y) ^ (-(1 / 2 : ℝ))) ≤
        α * x ^ (-(1 / 2 : ℝ)) + (1 - α) * y ^ (-(1 / 2 : ℝ)) := fun x y α hx hy hα0 hα1 => by
    have hc : ConvexOn ℝ (Set.Ioi 0) (fun s : ℝ => s ^ (-(1 / 2 : ℝ))) := by
      refine convexOn_of_deriv2_nonneg (convex_Ioi 0)
        (continuousOn_id.rpow_const fun x hx => Or.inl (ne_of_gt hx)) ?_ ?_ ?_
      · intro x hx
        have hx' : 0 < x := interior_subset hx
        exact (Real.differentiableAt_rpow_const_of_ne (-(1 / 2 : ℝ)) hx'.ne').differentiableWithinAt
      · intro x hx
        have hx' : 0 < x := interior_subset hx
        have heq : deriv (fun s : ℝ => s ^ (-(1 / 2 : ℝ))) =ᶠ[nhds x] fun s => -(1 / 2 : ℝ) * s ^ (-(3 / 2 : ℝ)) := by
          filter_upwards [Ioi_mem_nhds hx'] with s hs
          have hd := Real.hasDerivAt_rpow_const (p := -(1 / 2 : ℝ)) (Or.inl hs.ne')
          rw [hd.deriv]; norm_num
        exact (((Real.hasDerivAt_rpow_const (p := -(3 / 2 : ℝ)) (Or.inl hx'.ne')).const_mul (-(1 / 2 : ℝ))).congr_of_eventuallyEq heq).differentiableAt.differentiableWithinAt
      · intro x hx
        have hx' : 0 < x := interior_subset hx
        have heq : deriv (fun s : ℝ => s ^ (-(1 / 2 : ℝ))) =ᶠ[nhds x] fun s => -(1 / 2 : ℝ) * s ^ (-(3 / 2 : ℝ)) := by
          filter_upwards [Ioi_mem_nhds hx'] with s hs
          have hd := Real.hasDerivAt_rpow_const (p := -(1 / 2 : ℝ)) (Or.inl hs.ne')
          rw [hd.deriv]; norm_num
        have hd2 : deriv (deriv (fun s : ℝ => s ^ (-(1 / 2 : ℝ)))) x = (3 / 4 : ℝ) * x ^ (-(5 / 2 : ℝ)) := by
          rw [heq.deriv_eq]
          have h := (Real.hasDerivAt_rpow_const (p := -(3 / 2 : ℝ)) (Or.inl hx'.ne')).const_mul (-(1 / 2 : ℝ))
          rw [h.deriv]; norm_num; ring
        change 0 ≤ deriv (deriv (fun s : ℝ => s ^ (-(1 / 2 : ℝ)))) x
        rw [hd2]; exact mul_nonneg (by norm_num) (Real.rpow_nonneg hx'.le _)
    simpa [smul_eq_mul] using hc.2 hx hy hα0 (sub_nonneg.mpr hα1) (by ring)
  let f (s : ℝ) : ℝ := (1 - s * (1 - t)) ^ (-(1 / 2 : ℝ))
  let g (s : ℝ) : ℝ := (1 + (1 - s) * (1 - t)) ^ (-(1 / 2 : ℝ))
  have hf0 : 0 < 1 - 0 * (1 - t) := by linarith
  have hf1 : 0 < 1 - 1 * (1 - t) := by linarith
  have hg0 : 0 < 1 + (1 - 0) * (1 - t) := by linarith
  have hg1 : 0 < 1 + (1 - 1) * (1 - t) := by linarith
  have hf_le : f l ≤ (1 - l) * f 0 + l * f 1 := by
    have hlin : 1 - l * (1 - t) = (1 - l) * (1 - 0 * (1 - t)) + l * (1 - 1 * (1 - t)) := by ring
    dsimp only [f]; rw [hlin]
    simpa [sub_sub_cancel] using hinv_sqrt_cvx _ _ (1 - l) hf0 hf1 (by linarith) (by linarith)
  have hg_le : g l ≤ (1 - l) * g 0 + l * g 1 := by
    have hlin : 1 + (1 - l) * (1 - t) = (1 - l) * (1 + (1 - 0) * (1 - t)) + l * (1 + (1 - 1) * (1 - t)) := by ring
    dsimp only [g]; rw [hlin]
    simpa [sub_sub_cancel] using hinv_sqrt_cvx _ _ (1 - l) hg0 hg1 (by linarith) (by linarith)
  have hf_nn : 0 ≤ f l := Real.rpow_nonneg (by nlinarith) _
  have hg_nn : 0 ≤ g l := Real.rpow_nonneg (by nlinarith) _
  have hf_inc : f 0 ≤ f 1 := Real.rpow_le_rpow_of_nonpos hf1 (by linarith) (by norm_num)
  have hg_inc : g 0 ≤ g 1 := Real.rpow_le_rpow_of_nonpos hg1 (by linarith) (by norm_num)
  have hprod : f l * g l ≤ (1 - l) * (f 0 * g 0) + l * (f 1 * g 1) := by
    have hmul : f l * g l ≤ ((1 - l) * f 0 + l * f 1) * ((1 - l) * g 0 + l * g 1) :=
      mul_le_mul hf_le hg_le hg_nn (add_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg hf0.le _))
        (mul_nonneg hl0 (Real.rpow_nonneg hf1.le _)))
    have hgap : ((1 - l) * f 0 + l * f 1) * ((1 - l) * g 0 + l * g 1) =
        (1 - l) * (f 0 * g 0) + l * (f 1 * g 1) - l * (1 - l) * (f 1 - f 0) * (g 1 - g 0) := by ring
    have hnn : 0 ≤ l * (1 - l) * (f 1 - f 0) * (g 1 - g 0) :=
      mul_nonneg (mul_nonneg (mul_nonneg hl0 (by linarith)) (sub_nonneg.mpr hf_inc))
        (sub_nonneg.mpr hg_inc)
    linarith
  have hDeq : ∀ s ∈ Set.Icc (0 : ℝ) 1, Dker s t = Real.sqrt t * (f s * g s) := by
    intro s hs
    have hA : 0 < 1 - s * (1 - t) := by nlinarith [hs.1, hs.2]
    have hB : 0 < 1 + (1 - s) * (1 - t) := by nlinarith [hs.1, hs.2]
    unfold Dker; dsimp only [f, g]
    rw [Real.sqrt_mul hA.le, Real.rpow_neg hA.le, Real.rpow_neg hB.le,
      ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
    ring
  rw [hDeq l ⟨hl0, hl1⟩, hDeq 0 ⟨le_rfl, zero_le_one⟩, hDeq 1 ⟨zero_le_one, le_rfl⟩]
  nlinarith [Real.sqrt_nonneg t]

/-- Endpoint integral `∫_0^1 D(0, t) dt = π/2 - 1`. -/
theorem integral_Dker_zero :
    ∫ t in Set.Ioo (0 : ℝ) 1, Dker 0 t = Real.pi / 2 - 1 := by
  have hcov : ∫ t in Set.Ioo (0 : ℝ) 1, Dker 0 t =
      ∫ θ in Set.Ioo (0 : ℝ) (Real.pi / 2), (1 - Real.cos θ) := by
    have himg : (fun θ => 1 - Real.cos θ) '' Set.Ioo (0 : ℝ) (Real.pi / 2) = Set.Ioo 0 1 := by
      ext t; constructor
      · rintro ⟨θ, hθ, rfl⟩
        have hc0 : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
        have hc1 : Real.cos θ < 1 := by
          have := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hθ.1.le, by linarith [hθ.2, Real.pi_pos]⟩ hθ.1
          simpa using this
        exact ⟨by linarith, by linarith⟩
      · intro ht
        refine ⟨Real.arccos (1 - t), ⟨?_, ?_⟩, by dsimp only; rw [Real.cos_arccos (by linarith [ht.2]) (by linarith [ht.1])]; ring⟩
        · exact Real.arccos_pos.mpr (by linarith [ht.1])
        · exact Real.arccos_lt_pi_div_two.mpr (by linarith [ht.2])
    have hinj : Set.InjOn (fun θ => 1 - Real.cos θ) (Set.Ioo (0 : ℝ) (Real.pi / 2)) := by
      intro x hx y hy hxy
      have : Real.cos x = Real.cos y := by linarith
      exact Real.strictAntiOn_cos.injOn
        ⟨hx.1.le, by linarith [hx.2, Real.pi_pos]⟩ ⟨hy.1.le, by linarith [hy.2, Real.pi_pos]⟩ this
    have hd : ∀ θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 2),
        HasDerivWithinAt (fun s => 1 - Real.cos s) (Real.sin θ) (Set.Ioo 0 (Real.pi / 2)) θ :=
      fun θ _ => (((hasDerivAt_const θ (1 : ℝ)).sub (Real.hasDerivAt_cos θ)).congr_deriv (by ring)).hasDerivWithinAt
    rw [← himg, MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hd hinj]
    refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ => ?_
    have hs_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
    have hc_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
    have hc_lt : Real.cos θ < 1 := by
      simpa using Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
        ⟨hθ.1.le, by linarith [hθ.2, Real.pi_pos]⟩ hθ.1
    rw [smul_eq_mul, abs_of_pos hs_pos]
    unfold Dker
    simp only [zero_mul, sub_zero, one_mul]
    rw [show 1 + (1 - (1 - Real.cos θ)) = 1 + Real.cos θ by ring, ← Real.sqrt_div (by linarith)]
    have hsq : (1 - Real.cos θ) / (1 + Real.cos θ) = (Real.sin θ / (1 + Real.cos θ)) ^ 2 := by
      field_simp [(by linarith : 1 + Real.cos θ ≠ 0)]
      nlinarith [Real.sin_sq_add_cos_sq θ]
    rw [hsq, Real.sqrt_sq (by positivity)]
    field_simp [(by linarith : 1 + Real.cos θ ≠ 0)]
    nlinarith [Real.sin_sq_add_cos_sq θ]
  rw [hcov, setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2)]
  have hd : ∀ θ : ℝ, HasDerivAt (fun s => s - Real.sin s) (1 - Real.cos θ) θ :=
    fun θ => (hasDerivAt_id θ).sub (Real.hasDerivAt_sin θ)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hd θ)
    ((continuous_const.sub Real.continuous_cos).intervalIntegrable _ _)]
  simp [Real.sin_pi_div_two, Real.sin_zero]

/-- Endpoint integral `∫_0^1 t D(0, t) dt = 3π/4 - 2`. -/
theorem integral_mul_Dker_zero :
    ∫ t in Set.Ioo (0 : ℝ) 1, t * Dker 0 t = 3 * Real.pi / 4 - 2 := by
  have hcov : ∫ t in Set.Ioo (0 : ℝ) 1, t * Dker 0 t =
      ∫ θ in Set.Ioo (0 : ℝ) (Real.pi / 2), (1 - Real.cos θ) ^ 2 := by
    have himg : (fun θ => 1 - Real.cos θ) '' Set.Ioo (0 : ℝ) (Real.pi / 2) = Set.Ioo 0 1 := by
      ext t; constructor
      · rintro ⟨θ, hθ, rfl⟩
        have hc0 : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
        have hc1 : Real.cos θ < 1 := by
          simpa using Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
            ⟨hθ.1.le, by linarith [hθ.2, Real.pi_pos]⟩ hθ.1
        exact ⟨by linarith, by linarith⟩
      · intro ht
        refine ⟨Real.arccos (1 - t), ⟨Real.arccos_pos.mpr (by linarith [ht.1]),
          Real.arccos_lt_pi_div_two.mpr (by linarith [ht.2])⟩,
          by dsimp only; rw [Real.cos_arccos (by linarith [ht.2]) (by linarith [ht.1])]; ring⟩
    have hinj : Set.InjOn (fun θ => 1 - Real.cos θ) (Set.Ioo (0 : ℝ) (Real.pi / 2)) := by
      intro x hx y hy hxy
      exact Real.strictAntiOn_cos.injOn
        ⟨hx.1.le, by linarith [hx.2, Real.pi_pos]⟩ ⟨hy.1.le, by linarith [hy.2, Real.pi_pos]⟩ (by linarith)
    have hd : ∀ θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 2),
        HasDerivWithinAt (fun s => 1 - Real.cos s) (Real.sin θ) (Set.Ioo 0 (Real.pi / 2)) θ :=
      fun θ _ => (((hasDerivAt_const θ (1 : ℝ)).sub (Real.hasDerivAt_cos θ)).congr_deriv (by ring)).hasDerivWithinAt
    rw [← himg, MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hd hinj]
    refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ => ?_
    have hs_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
    have hc_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
    have hc_lt : Real.cos θ < 1 := by
      simpa using Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
        ⟨hθ.1.le, by linarith [hθ.2, Real.pi_pos]⟩ hθ.1
    rw [smul_eq_mul, abs_of_pos hs_pos]
    unfold Dker
    simp only [zero_mul, sub_zero, one_mul]
    rw [show 1 + (1 - (1 - Real.cos θ)) = 1 + Real.cos θ by ring, ← Real.sqrt_div (by linarith)]
    have hsq : (1 - Real.cos θ) / (1 + Real.cos θ) = (Real.sin θ / (1 + Real.cos θ)) ^ 2 := by
      field_simp [(by linarith : 1 + Real.cos θ ≠ 0)]
      nlinarith [Real.sin_sq_add_cos_sq θ]
    rw [hsq, Real.sqrt_sq (by positivity)]
    field_simp [(by linarith : 1 + Real.cos θ ≠ 0)]
    nlinarith [Real.sin_sq_add_cos_sq θ]
  rw [hcov, setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2)]
  have hd : ∀ θ : ℝ,
      HasDerivAt (fun s => 3 * s / 2 - 2 * Real.sin s + Real.sin (2 * s) / 4)
        ((1 - Real.cos θ) ^ 2) θ := fun θ => by
    have h1 : HasDerivAt (fun s : ℝ => 3 * s / 2) (3 / 2) θ :=
      (((hasDerivAt_id θ).const_mul 3).div_const 2).congr_deriv (by ring)
    have h2 : HasDerivAt (fun s : ℝ => 2 * Real.sin s) (2 * Real.cos θ) θ :=
      (Real.hasDerivAt_sin θ).const_mul 2
    have h3 : HasDerivAt (fun s : ℝ => Real.sin (2 * s) / 4) (Real.cos (2 * θ) / 2) θ := by
      have hc : HasDerivAt (fun s : ℝ => Real.sin (2 * s)) (Real.cos (2 * θ) * 2) θ :=
        (Real.hasDerivAt_sin (2 * θ)).comp θ (by simpa using (hasDerivAt_id θ).const_mul 2)
      exact (hc.div_const 4).congr_deriv (by ring)
    exact ((h1.sub h2).add h3).congr_deriv (by rw [Real.cos_two_mul]; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hd θ)
    (((continuous_const.sub Real.continuous_cos).pow 2).intervalIntegrable _ _)]
  rw [show 2 * (Real.pi / 2) = Real.pi by ring, Real.sin_pi_div_two, Real.sin_pi]
  simp only [mul_zero, Real.sin_zero]
  ring

/-- `∫_0^1 D(1, t) dt = 1` and `∫_0^1 t D(1, t) dt = 1 / 2`. -/
theorem Dker_one {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) : Dker 1 t = 1 := by
  unfold Dker
  have : (1 - 1 * (1 - t)) * (1 + (1 - 1) * (1 - t)) = t := by ring
  rw [this, div_self (Real.sqrt_pos.mpr ht.1).ne']

/-- `H(w) / l² = ∫_0^1 t D(l, t) dt` for `0 < w < 1`, `l = 1 - w`. -/
theorem Hint_div_sq_eq {w : ℝ} (hw0 : 0 < w) (hw1 : w < 1) :
    Hint w / (1 - w) ^ 2 = ∫ t in Set.Ioo (0 : ℝ) 1, t * Dker (1 - w) t := by
  set l := 1 - w
  have hl0 : 0 < l := sub_pos.mpr hw1
  have himg : (fun t => w + l * t) '' Set.Ioo (0 : ℝ) 1 = Set.Ioo w 1 := by
    ext z; constructor
    · rintro ⟨t, ht, rfl⟩; exact ⟨by nlinarith [ht.1], by simp only [l]; nlinarith [ht.2]⟩
    · intro hz; refine ⟨(z - w) / l, ⟨div_pos (sub_pos.mpr hz.1) hl0,
        (div_lt_one hl0).mpr (by simp only [l]; linarith [hz.2])⟩, ?_⟩
      field_simp [hl0.ne']; ring
  have hinj : Set.InjOn (fun t => w + l * t) (Set.Ioo (0 : ℝ) 1) :=
    fun x _ y _ h => by have := add_left_cancel h; exact mul_left_cancel₀ hl0.ne' this
  have hd : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivWithinAt (fun s => w + l * s) l (Set.Ioo 0 1) t :=
    fun t _ => (((hasDerivAt_const t w).add ((hasDerivAt_id t).const_mul l)).congr_deriv (by ring)).hasDerivWithinAt
  unfold Hint
  rw [← himg, MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hd hinj]
  have hcongr : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      |l| • (Pw w (w + l * t) * (w + l * t - w) / (1 - w * (w + l * t))) =
        l ^ 2 * (t * Dker l t) := by
    intro t ht
    have hz_pos : 0 < w + l * t := by nlinarith [ht.1]
    have h1mwz_eq : 1 - w * (w + l * t) = l * (1 + (1 - l) * (1 - t)) := by
      simp only [l]; ring
    have hB_pos : 0 < 1 + (1 - l) * (1 - t) := by
      have : 0 < w := hw0; have : 0 < 1 - t := sub_pos.mpr ht.2; simp only [l]; nlinarith
    have hA_eq : w + l * t = 1 - l * (1 - t) := by simp only [l]; ring
    have hnum : 1 - w / (w + l * t) = l * t / (w + l * t) := by
      field_simp [hz_pos.ne']; ring
    rw [smul_eq_mul, abs_of_pos hl0]
    unfold Pw Dker
    rw [hnum, h1mwz_eq, show (1 - l * (1 - t)) * (1 + (1 - l) * (1 - t)) =
        (w + l * t) * (1 + (1 - l) * (1 - t)) by rw [hA_eq]]
    rw [Real.sqrt_mul (mul_nonneg hl0.le hB_pos.le),
      Real.sqrt_mul hl0.le,
      Real.sqrt_div (mul_nonneg hl0.le ht.1.le),
      Real.sqrt_mul hl0.le,
      Real.sqrt_mul hz_pos.le]
    have hBne : Real.sqrt (1 + (1 - l) * (1 - t)) ≠ 0 := (Real.sqrt_pos.mpr hB_pos).ne'
    have hZne : Real.sqrt (w + l * t) ≠ 0 := (Real.sqrt_pos.mpr hz_pos).ne'
    have hBsq : Real.sqrt (1 + (1 - l) * (1 - t)) ^ 2 = 1 + (1 - l) * (1 - t) := Real.sq_sqrt hB_pos.le
    have hLsq : Real.sqrt l ^ 2 = l := Real.sq_sqrt hl0.le
    have hZsq : Real.sqrt (w + l * t) ^ 2 = w + l * t := Real.sq_sqrt hz_pos.le
    field_simp [hl0.ne', hB_pos.ne', hBne, hZne]
    rw [hLsq, hBsq]; ring
  rw [setIntegral_congr_fun measurableSet_Ioo hcongr, integral_const_mul]
  field_simp [hl0.ne']

/-- Helper: `I(w) = ∫_w^1 √(1 - x) √(1 - w² / x) / x dx` for `0 < w < 1`. -/
theorem Iint_eq_subst {w : ℝ} (hw0 : 0 < w) (hw1 : w < 1) :
    Iint w = ∫ x in Set.Ioo w 1, Real.sqrt (1 - x) * Real.sqrt (1 - w ^ 2 / x) / x := by
  have himg : (fun x => w / x) '' Set.Ioo w 1 = Set.Ioo w 1 := by
    ext z; constructor
    · rintro ⟨x, hx, rfl⟩
      have hx_pos : 0 < x := lt_trans hw0 hx.1
      exact ⟨(lt_div_iff₀ hx_pos).mpr (by nlinarith [hx.2]), (div_lt_one hx_pos).mpr hx.1⟩
    · intro hz
      have hz_pos : 0 < z := lt_trans hw0 hz.1
      refine ⟨w / z, ⟨(lt_div_iff₀ hz_pos).mpr (by nlinarith [hz.2]), (div_lt_one hz_pos).mpr hz.1⟩,
        by field_simp [hw0.ne', hz_pos.ne']⟩
  have hinj : Set.InjOn (fun x => w / x) (Set.Ioo w 1) := by
    intro x hx y hy h
    have hx_pos : 0 < x := lt_trans hw0 hx.1
    have hy_pos : 0 < y := lt_trans hw0 hy.1
    field_simp [hx_pos.ne', hy_pos.ne'] at h
    exact h.symm
  have hd : ∀ x ∈ Set.Ioo w 1, HasDerivWithinAt (fun s => w / s) (-(w / x ^ 2)) (Set.Ioo w 1) x :=
    fun x hx => by
      have hx_pos : 0 < x := lt_trans hw0 hx.1
      have h := (hasDerivAt_inv hx_pos.ne').const_mul w
      have heq : (fun s : ℝ => w * s⁻¹) = fun s => w / s := by ext s; ring
      rw [heq] at h
      exact (h.congr_deriv (by ring)).hasDerivWithinAt
  unfold Iint
  conv_lhs => rw [← himg]
  rw [MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hd hinj]
  refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
  have hx_pos : 0 < x := lt_trans hw0 hx.1
  rw [smul_eq_mul, abs_neg, abs_of_pos (div_pos hw0 (pow_pos hx_pos 2))]
  unfold Pw
  have h1 : 1 - w * (w / x) = 1 - w ^ 2 / x := by ring
  have h2 : 1 - w / (w / x) = 1 - x := by field_simp [hw0.ne', hx_pos.ne']
  rw [h1, h2, Real.sqrt_mul (by
    rw [sub_nonneg, div_le_one hx_pos]; nlinarith [hx.1, hw1]), mul_comm (Real.sqrt (1 - w ^ 2 / x))]
  field_simp [hw0.ne', hx_pos.ne']

/-- Helper: `R(w) = I(w) + log w + (1 - w)`. -/
noncomputable def Rfun (w : ℝ) : ℝ := Iint w + Real.log w + (1 - w)

/-- Derivative `-R'(w) = l ∫_0^1 D(l, t) dt` for `0 < w < 1`, `l = 1 - w`. -/
theorem hasDerivAt_Rfun {w : ℝ} (hw0 : 0 < w) (hw1 : w < 1) :
    HasDerivAt Rfun (-(1 - w) * ∫ t in Set.Ioo (0 : ℝ) 1, Dker (1 - w) t) w := by
  -- Prove `-R'(w) = ∫_w^1 Pw w z / (1 - w z) dz` via differentiating `Iint_eq_subst`.
  set a := w / 2
  set b := (w + 1) / 2
  have ha0 : 0 < a := by positivity
  have haw : a < w := by simp only [a]; linarith
  have hwb : w < b := by simp only [b]; linarith
  have hb1 : b < 1 := by simp only [b]; linarith
  let f (s x : ℝ) : ℝ := Real.sqrt (1 - x) * Real.sqrt (1 - s ^ 2 / x) / x
  let f' (s x : ℝ) : ℝ := -(s * Real.sqrt (1 - x) / (x ^ 2 * Real.sqrt (1 - s ^ 2 / x)))
  have hI_eq : ∀ s ∈ Set.Ioo a b, Iint s = ∫ x in s..(1 : ℝ), f s x := fun s hs => by
    have hs0 : 0 < s := lt_trans ha0 hs.1
    have hs1 : s < 1 := lt_trans hs.2 hb1
    rw [Iint_eq_subst hs0 hs1, setIntegral_congr_set Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le hs1.le]
  -- Split `∫_s^1 f s x dx = ∫_a^1 f s x dx - ∫_a^s f s x dx` is invalid at `x < s`, so split at `b`!
  -- Actually `∫_s^1 f s x dx = ∫_s^b f s x dx + ∫_b^1 f s x dx` — no, just use `x = s + (1 - s) t`!
  -- Better: use `t ∈ (0, 1)` with `x = s + (1 - s) t`? No, that changes `1 - x` easily.
  -- Easiest: split `Iint s = ∫_w^1 f s x dx + ∫_s^w f s x dx`? No, at `s > w`, `1 - s²/x` is negative near `w`.
  -- So differentiate `∫_b^1 f s x dx` directly (smooth in `s ∈ (a, b)`!), and for `∫_s^b f s x dx` substitute `x = s y` (`y ∈ (1, b/s)`)!
  let F1 (s : ℝ) : ℝ := ∫ x in Set.Ioo b 1, f s x
  let g (s y : ℝ) : ℝ := Real.sqrt (1 - s * y) * Real.sqrt (1 - s / y) / y
  have hsplit : ∀ s ∈ Set.Ioo a b, Iint s = (∫ y in Set.Ioo (1 : ℝ) (b / s), g s y) + F1 s := by
    intro s hs
    have hs0 : 0 < s := lt_trans ha0 hs.1
    have hsb : s < b := hs.2
    have h1 : Iint s = (∫ x in Set.Ioo s b, f s x) + ∫ x in Set.Ioo b 1, f s x := by
      rw [Iint_eq_subst hs0 (lt_trans hsb hb1)]
      have hf_cont : ContinuousOn (f s) (Set.Icc s 1) := by
        refine ((Real.continuous_sqrt.comp_continuousOn (continuousOn_const.sub continuousOn_id)).mul
          (Real.continuous_sqrt.comp_continuousOn (continuousOn_const.sub
            (continuousOn_const.div continuousOn_id fun x (hx : x ∈ Set.Icc s 1) =>
              (lt_of_lt_of_le hs0 hx.1).ne')))).div
          continuousOn_id fun x (hx : x ∈ Set.Icc s 1) => (lt_of_lt_of_le hs0 hx.1).ne'
      have hsub : Set.Ioo s 1 =ᵐ[volume] Set.Ioo s b ∪ Set.Ioo b 1 := by
        refine ae_eq_set.mpr ⟨measure_mono_null (t := {b}) (fun x ⟨hx, hnot⟩ => ?_) Real.volume_singleton,
          measure_mono_null (fun x ⟨hx, hnot⟩ => ?_) measure_empty⟩
        · simp only [Set.mem_union, Set.mem_Ioo, not_or, not_and, not_lt] at hnot
          by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
          · linarith [hnot.1 hx.1]
          · linarith [hnot.2 hgt, hx.2]
        · rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact absurd ⟨by linarith, by linarith⟩ hnot
      rw [setIntegral_congr_set hsub, setIntegral_union
        (Set.disjoint_iff.mpr fun x ⟨h1, h2⟩ => by linarith [h1.2, h2.1]) measurableSet_Ioo
        (hf_cont.integrableOn_Icc.mono_set (Set.Ioo_subset_Icc_self.trans (Set.Icc_subset_Icc_right hb1.le)))
        (hf_cont.integrableOn_Icc.mono_set (Set.Ioo_subset_Icc_self.trans (Set.Icc_subset_Icc_left hsb.le)))]
    rw [h1]; congr 1
    have himg : (fun y => s * y) '' Set.Ioo 1 (b / s) = Set.Ioo s b := by
      ext x; constructor
      · rintro ⟨y, hy, rfl⟩; exact ⟨by nlinarith [hy.1], by have := (lt_div_iff₀ hs0).mp hy.2; linarith⟩
      · intro hx; exact ⟨x / s, ⟨(one_lt_div hs0).mpr hx.1, div_lt_div_of_pos_right hx.2 hs0⟩, by field_simp [hs0.ne']⟩
    have hinj : Set.InjOn (fun y => s * y) (Set.Ioo 1 (b / s)) :=
      fun x _ y _ h => mul_left_cancel₀ hs0.ne' h
    have hd : ∀ y ∈ Set.Ioo 1 (b / s), HasDerivWithinAt (fun t => s * t) s (Set.Ioo 1 (b / s)) y :=
      fun y _ => (((hasDerivAt_id y).const_mul s).congr_deriv (mul_one s)).hasDerivWithinAt
    rw [← himg, MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hd hinj]
    refine setIntegral_congr_fun measurableSet_Ioo fun y hy => ?_
    have hy0 : 0 < y := by linarith [hy.1]
    rw [smul_eq_mul, abs_of_pos hs0]; dsimp only [f, g]
    rw [show s ^ 2 / (s * y) = s / y by field_simp [hs0.ne', hy0.ne']]
    field_simp [hs0.ne', hy0.ne']
  -- Better: use `Iint_eq_subst` with `x = w + (1 - w) t`? Wait — for `s` near `w`,
  -- differentiate `F_s(t) = ∫_s^1 ...` via `Iint s = ∫_0^1 (1-s) f(s, s+(1-s)t) dt`!
  -- Wait: on `s ∈ (a, b)` and `t ∈ (0, 1)`, let `x(s, t) = s + (1 - s) t`!
  -- Then `1 - x = (1 - s)(1 - t)`, `1 - s²/x = (x - s²)/x = (1-s)(s + t)/x`!
  -- OH!! WHAT A MIRACLE!!
  -- `√(1 - x) √(1 - s²/x) = (1 - s) √((1 - t)(s + t) / (s + (1 - s) t))`!
  -- So `Iint s = (1 - s)² ∫_0^1 √((1 - t)(s + t)) / (s + (1 - s) t)^{3/2} dt`!!
  -- No boundary dependence at ALL, completely smooth in `s ∈ (a, b)` uniformly for `t ∈ [0, 1]`!
  let K (s t : ℝ) : ℝ :=
    (1 - s) ^ 2 * Real.sqrt ((1 - t) * (s + t)) / (s + (1 - s) * t) ^ ((3 : ℝ) / 2)
  have hI_K : ∀ s ∈ Set.Ioo a b, Iint s = ∫ t in Set.Ioo (0 : ℝ) 1, K s t := by
    intro s hs
    have hs0 : 0 < s := lt_trans ha0 hs.1
    have hs1 : s < 1 := lt_trans hs.2 hb1
    rw [Iint_eq_subst hs0 hs1]
    have himg : (fun t => s + (1 - s) * t) '' Set.Ioo (0 : ℝ) 1 = Set.Ioo s 1 := by
      ext x; constructor
      · rintro ⟨t, ht, rfl⟩; exact ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
      · intro hx; refine ⟨(x - s) / (1 - s),
          ⟨div_pos (sub_pos.mpr hx.1) (sub_pos.mpr hs1), (div_lt_one (sub_pos.mpr hs1)).mpr (by linarith [hx.2])⟩,
          by field_simp [(sub_pos.mpr hs1).ne']; ring⟩
    have hinj : Set.InjOn (fun t => s + (1 - s) * t) (Set.Ioo (0 : ℝ) 1) :=
      fun x _ y _ h => mul_left_cancel₀ (sub_pos.mpr hs1).ne' (add_left_cancel h)
    have hd : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        HasDerivWithinAt (fun u => s + (1 - s) * u) (1 - s) (Set.Ioo 0 1) t :=
      fun t _ => (((hasDerivAt_const t s).add ((hasDerivAt_id t).const_mul (1 - s))).congr_deriv (by ring)).hasDerivWithinAt
    rw [← himg, MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hd hinj]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    set x := s + (1 - s) * t
    have hx0 : 0 < x := by simp only [x]; nlinarith [ht.1]
    have h1ms : 0 < 1 - s := sub_pos.mpr hs1
    rw [smul_eq_mul, abs_of_pos h1ms]; dsimp only [K]
    have h1mx : 1 - x = (1 - s) * (1 - t) := by simp only [x]; ring
    have h1ms2x : 1 - s ^ 2 / x = (1 - s) * (s + t) / x := by
      field_simp [hx0.ne']; simp only [x]; ring
    rw [h1mx, h1ms2x, Real.sqrt_div (mul_nonneg h1ms.le (by linarith [ht.1]))]
    have hprod_eq : (1 - s) * (1 - t) * ((1 - s) * (s + t)) = (1 - s) ^ 2 * ((1 - t) * (s + t)) := by ring
    have hmul_sq : Real.sqrt ((1 - s) * (1 - t)) * Real.sqrt ((1 - s) * (s + t)) =
        (1 - s) * Real.sqrt ((1 - t) * (s + t)) := by
      rw [← Real.sqrt_mul (mul_nonneg h1ms.le (sub_nonneg.mpr ht.2.le)), hprod_eq,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h1ms.le]
    have hx32 : x ^ ((3 : ℝ) / 2) = x * Real.sqrt x := by
      rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hx0, Real.rpow_one,
        ← Real.sqrt_eq_rpow]
    rw [hx32, show (1 - s) * (Real.sqrt ((1 - s) * (1 - t)) * (Real.sqrt ((1 - s) * (s + t)) / Real.sqrt x) / x) =
      (1 - s) * (Real.sqrt ((1 - s) * (1 - t)) * Real.sqrt ((1 - s) * (s + t))) / (x * Real.sqrt x) by ring,
      hmul_sq]; ring
  -- Now differentiate `K(s, t)` with respect to `s` using `hasDerivAt_integral_of_dominated_loc_of_deriv_le`!
  let K' (s t : ℝ) : ℝ :=
    (1 - s) * Real.sqrt (1 - t) * (
      (-2) * Real.sqrt (s + t) / (s + (1 - s) * t) ^ ((3 : ℝ) / 2) +
      (1 - s) / (2 * Real.sqrt (s + t) * (s + (1 - s) * t) ^ ((3 : ℝ) / 2)) -
      3 * (1 - s) * (1 - t) * Real.sqrt (s + t) / (2 * (s + (1 - s) * t) ^ ((5 : ℝ) / 2)))
  have hK_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ s ∈ Set.Ioo a b,
      HasDerivAt (fun r => K r t) (K' s t) s := by
    intro t ht s hs
    have hs0 : 0 < s := lt_trans ha0 hs.1
    have hs1 : s < 1 := lt_trans hs.2 hb1
    have hx0 : 0 < s + (1 - s) * t := by nlinarith [ht.1]
    have hst0 : 0 < s + t := by linarith [ht.1]
    have h1t0 : 0 < 1 - t := sub_pos.mpr ht.2
    have hsq : ∀ r, Real.sqrt ((1 - t) * (r + t)) = Real.sqrt (1 - t) * Real.sqrt (r + t) :=
      fun r => Real.sqrt_mul h1t0.le _
    have hd1 : HasDerivAt (fun r : ℝ => (1 - r) ^ 2) (-2 * (1 - s)) s := by
      have h : HasDerivAt (fun r : ℝ => 1 - r) (-1) s :=
        ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).congr_deriv (by ring)
      exact ((hasDerivAt_pow 2 (1 - s)).comp s h).congr_deriv (by push_cast; ring)
    have hd2 : HasDerivAt (fun r : ℝ => Real.sqrt (r + t)) (1 / (2 * Real.sqrt (s + t))) s := by
      have h : HasDerivAt (fun r : ℝ => r + t) 1 s :=
        ((hasDerivAt_id s).add (hasDerivAt_const s t)).congr_deriv (by ring)
      exact (h.sqrt hst0.ne').congr_deriv (by ring)
    have hd3 : HasDerivAt (fun r : ℝ => (r + (1 - r) * t) ^ (-(3 : ℝ) / 2))
        ((-(3 : ℝ) / 2) * (s + (1 - s) * t) ^ (-(5 : ℝ) / 2) * (1 - t)) s := by
      have hlin : HasDerivAt (fun r : ℝ => r + (1 - r) * t) (1 - t) s := by
        have ha : HasDerivAt (fun r : ℝ => (1 - r) * t) (-t) s :=
          (((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).mul_const t).congr_deriv (by ring)
        exact ((hasDerivAt_id s).add ha).congr_deriv (by ring)
      have hp := hlin.rpow_const (p := -(3 : ℝ) / 2) (Or.inl hx0.ne')
      exact hp.congr_deriv (by
        rw [show -(3 : ℝ) / 2 - 1 = -(5 : ℝ) / 2 by norm_num]; ring)
    have hprod := (hd1.mul (hd2.const_mul (Real.sqrt (1 - t)))).mul hd3
    have hev : (fun r => K r t) =ᶠ[nhds s] fun r => (1 - r) ^ 2 * (Real.sqrt (1 - t) * Real.sqrt (r + t)) *
        (r + (1 - r) * t) ^ (-(3 : ℝ) / 2) := by
      filter_upwards [isOpen_Ioo.mem_nhds hs] with r hr
      have hxr : 0 < r + (1 - r) * t := by
        have hr0 : 0 < r := lt_trans ha0 hr.1
        have hr1 : r < 1 := lt_trans hr.2 hb1
        nlinarith [ht.1]
      dsimp only [K]; rw [hsq r, neg_div, Real.rpow_neg hxr.le]; ring
    refine (hprod.congr_of_eventuallyEq hev).congr_deriv ?_
    dsimp only [K']
    have hxp1 : (s + (1 - s) * t) ^ (-(3 : ℝ) / 2) = 1 / (s + (1 - s) * t) ^ ((3 : ℝ) / 2) := by
      rw [neg_div, Real.rpow_neg hx0.le, one_div]
    have hxp2 : (s + (1 - s) * t) ^ (-(5 : ℝ) / 2) = 1 / (s + (1 - s) * t) ^ ((5 : ℝ) / 2) := by
      rw [neg_div, Real.rpow_neg hx0.le, one_div]
    rw [hxp1, hxp2]
    change (((-2 * (1 - s)) * (Real.sqrt (1 - t) * Real.sqrt (s + t)) +
        (1 - s) ^ 2 * (Real.sqrt (1 - t) * (1 / (2 * Real.sqrt (s + t))))) *
        (1 / (s + (1 - s) * t) ^ ((3 : ℝ) / 2)) +
      (1 - s) ^ 2 * (Real.sqrt (1 - t) * Real.sqrt (s + t)) *
        (-(3 : ℝ) / 2 * (1 / (s + (1 - s) * t) ^ ((5 : ℝ) / 2)) * (1 - t))) = _
    ring
  have hK'_bd : ∃ M : ℝ, ∀ s ∈ Set.Ioo a b, ∀ t ∈ Set.Ioo (0 : ℝ) 1, ‖K' s t‖ ≤ M := by
    refine ⟨2 * Real.sqrt 2 / a ^ ((3 : ℝ) / 2) + 1 / (2 * Real.sqrt a * a ^ ((3 : ℝ) / 2)) +
      3 * Real.sqrt 2 / (2 * a ^ ((5 : ℝ) / 2)), fun s hs t ht => ?_⟩
    have hs0 : a ≤ s := hs.1.le
    have hs1 : s ≤ 1 := (lt_trans hs.2 hb1).le
    have h1ms_nn : 0 ≤ 1 - s := sub_nonneg.mpr hs1
    have h1ms_le : 1 - s ≤ 1 := by linarith [lt_trans ha0 hs.1]
    have hx_ge : a ≤ s + (1 - s) * t := by nlinarith [ht.1]
    have hst_ge : a ≤ s + t := by linarith [ht.1]
    have hst_le : s + t ≤ 2 := by linarith [ht.2]
    have h1t_le : 1 - t ≤ 1 := by linarith [ht.1]
    have h1t_nn : 0 ≤ 1 - t := sub_nonneg.mpr ht.2.le
    have hx_pos : 0 < s + (1 - s) * t := lt_of_lt_of_le ha0 hx_ge
    have hst_pos : 0 < s + t := lt_of_lt_of_le ha0 hst_ge
    have hx32 : a ^ ((3 : ℝ) / 2) ≤ (s + (1 - s) * t) ^ ((3 : ℝ) / 2) :=
      Real.rpow_le_rpow ha0.le hx_ge (by norm_num)
    have hx52 : a ^ ((5 : ℝ) / 2) ≤ (s + (1 - s) * t) ^ ((5 : ℝ) / 2) :=
      Real.rpow_le_rpow ha0.le hx_ge (by norm_num)
    have hsq1t : Real.sqrt (1 - t) ≤ 1 := by simpa using Real.sqrt_le_sqrt h1t_le
    have hsqst_le : Real.sqrt (s + t) ≤ Real.sqrt 2 := Real.sqrt_le_sqrt hst_le
    have hsqst_ge : Real.sqrt a ≤ Real.sqrt (s + t) := Real.sqrt_le_sqrt hst_ge
    have hA_bd : |(1 - s) * Real.sqrt (1 - t) *
        ((-2) * Real.sqrt (s + t) / (s + (1 - s) * t) ^ ((3 : ℝ) / 2))| ≤
        2 * Real.sqrt 2 / a ^ ((3 : ℝ) / 2) := by
      rw [abs_mul, abs_mul, abs_of_nonneg h1ms_nn, abs_of_nonneg (Real.sqrt_nonneg _),
        abs_div, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos (Real.rpow_pos_of_pos hx_pos _)]
      calc (1 - s) * Real.sqrt (1 - t) * (2 * Real.sqrt (s + t) / (s + (1 - s) * t) ^ ((3 : ℝ) / 2))
          ≤ 1 * 1 * (2 * Real.sqrt 2 / a ^ ((3 : ℝ) / 2)) := by
            refine mul_le_mul (mul_le_mul h1ms_le hsq1t (Real.sqrt_nonneg _) zero_le_one) ?_
              (div_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (Real.rpow_pos_of_pos hx_pos _).le)
              (by norm_num)
            exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hsqst_le (by norm_num))
              (Real.rpow_pos_of_pos ha0 _) hx32
        _ = _ := by ring
    have hB_bd : |(1 - s) * Real.sqrt (1 - t) *
        ((1 - s) / (2 * Real.sqrt (s + t) * (s + (1 - s) * t) ^ ((3 : ℝ) / 2)))| ≤
        1 / (2 * Real.sqrt a * a ^ ((3 : ℝ) / 2)) := by
      have hB_nn : 0 ≤ (1 - s) * Real.sqrt (1 - t) *
          ((1 - s) / (2 * Real.sqrt (s + t) * (s + (1 - s) * t) ^ ((3 : ℝ) / 2))) :=
        mul_nonneg (mul_nonneg h1ms_nn (Real.sqrt_nonneg _))
          (div_nonneg h1ms_nn (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
            (Real.rpow_pos_of_pos hx_pos _).le))
      rw [abs_of_nonneg hB_nn]
      calc (1 - s) * Real.sqrt (1 - t) *
            ((1 - s) / (2 * Real.sqrt (s + t) * (s + (1 - s) * t) ^ ((3 : ℝ) / 2)))
          ≤ 1 * 1 * (1 / (2 * Real.sqrt a * a ^ ((3 : ℝ) / 2))) := by
            refine mul_le_mul (mul_le_mul h1ms_le hsq1t (Real.sqrt_nonneg _) zero_le_one) ?_
              (div_nonneg h1ms_nn (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
                (Real.rpow_pos_of_pos hx_pos _).le))
              (by norm_num)
            exact div_le_div₀ zero_le_one h1ms_le (by positivity)
              (mul_le_mul (mul_le_mul_of_nonneg_left hsqst_ge (by norm_num)) hx32
                (Real.rpow_pos_of_pos ha0 _).le (by positivity))
        _ = _ := by ring
    have hC_bd : |(1 - s) * Real.sqrt (1 - t) *
        (3 * (1 - s) * (1 - t) * Real.sqrt (s + t) / (2 * (s + (1 - s) * t) ^ ((5 : ℝ) / 2)))| ≤
        3 * Real.sqrt 2 / (2 * a ^ ((5 : ℝ) / 2)) := by
      have hC_nn : 0 ≤ (1 - s) * Real.sqrt (1 - t) *
          (3 * (1 - s) * (1 - t) * Real.sqrt (s + t) / (2 * (s + (1 - s) * t) ^ ((5 : ℝ) / 2))) :=
        mul_nonneg (mul_nonneg h1ms_nn (Real.sqrt_nonneg _))
          (div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) h1ms_nn) h1t_nn) (Real.sqrt_nonneg _))
            (mul_nonneg (by norm_num) (Real.rpow_pos_of_pos hx_pos _).le))
      rw [abs_of_nonneg hC_nn]
      calc (1 - s) * Real.sqrt (1 - t) *
            (3 * (1 - s) * (1 - t) * Real.sqrt (s + t) / (2 * (s + (1 - s) * t) ^ ((5 : ℝ) / 2)))
          ≤ 1 * 1 * (3 * 1 * 1 * Real.sqrt 2 / (2 * a ^ ((5 : ℝ) / 2))) := by
            refine mul_le_mul (mul_le_mul h1ms_le hsq1t (Real.sqrt_nonneg _) zero_le_one) ?_
              (div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) h1ms_nn) h1t_nn) (Real.sqrt_nonneg _))
                (mul_nonneg (by norm_num) (Real.rpow_pos_of_pos hx_pos _).le))
              (by norm_num)
            exact div_le_div₀ (by positivity) (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left h1ms_le (by norm_num))
              h1t_le h1t_nn (by norm_num)) hsqst_le (Real.sqrt_nonneg _) (by norm_num))
              (by positivity) (mul_le_mul_of_nonneg_left hx52 (by norm_num))
        _ = _ := by ring
    dsimp only [K']; rw [Real.norm_eq_abs]
    have hrew : (1 - s) * Real.sqrt (1 - t) *
        ((-2) * Real.sqrt (s + t) / (s + (1 - s) * t) ^ ((3 : ℝ) / 2) +
          (1 - s) / (2 * Real.sqrt (s + t) * (s + (1 - s) * t) ^ ((3 : ℝ) / 2)) -
          3 * (1 - s) * (1 - t) * Real.sqrt (s + t) / (2 * (s + (1 - s) * t) ^ ((5 : ℝ) / 2))) =
        ((1 - s) * Real.sqrt (1 - t) *
          ((-2) * Real.sqrt (s + t) / (s + (1 - s) * t) ^ ((3 : ℝ) / 2))) +
        ((1 - s) * Real.sqrt (1 - t) *
          ((1 - s) / (2 * Real.sqrt (s + t) * (s + (1 - s) * t) ^ ((3 : ℝ) / 2)))) -
        ((1 - s) * Real.sqrt (1 - t) *
          (3 * (1 - s) * (1 - t) * Real.sqrt (s + t) / (2 * (s + (1 - s) * t) ^ ((5 : ℝ) / 2)))) := by ring
    rw [hrew]
    calc _ ≤ |((1 - s) * Real.sqrt (1 - t) *
                ((-2) * Real.sqrt (s + t) / (s + (1 - s) * t) ^ ((3 : ℝ) / 2))) +
              ((1 - s) * Real.sqrt (1 - t) *
                ((1 - s) / (2 * Real.sqrt (s + t) * (s + (1 - s) * t) ^ ((3 : ℝ) / 2))))| +
             |(1 - s) * Real.sqrt (1 - t) *
                (3 * (1 - s) * (1 - t) * Real.sqrt (s + t) / (2 * (s + (1 - s) * t) ^ ((5 : ℝ) / 2)))| :=
            abs_sub _ _
      _ ≤ _ := by
          have hab := abs_add_le
            ((1 - s) * Real.sqrt (1 - t) * ((-2) * Real.sqrt (s + t) / (s + (1 - s) * t) ^ ((3 : ℝ) / 2)))
            ((1 - s) * Real.sqrt (1 - t) * ((1 - s) / (2 * Real.sqrt (s + t) * (s + (1 - s) * t) ^ ((3 : ℝ) / 2))))
          linarith
  obtain ⟨M, hM⟩ := hK'_bd
  have hK_meas : ∀ᶠ s in nhds w, AEStronglyMeasurable (K s) (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
    filter_upwards [isOpen_Ioo.mem_nhds ⟨haw, hwb⟩] with s hs
    have hs0 : 0 < s := lt_trans ha0 hs.1
    have hs1 : s < 1 := lt_trans hs.2 hb1
    have hc : ContinuousOn (K s) (Set.Icc 0 1) := by
      dsimp only [K]
      refine (continuousOn_const.mul (Real.continuous_sqrt.comp_continuousOn
        ((continuousOn_const.sub continuousOn_id).mul (continuousOn_const.add continuousOn_id)))).div
        ((continuousOn_const.add (continuousOn_const.mul continuousOn_id)).rpow_const fun t ht =>
          Or.inl (by nlinarith [ht.1] : s + (1 - s) * t ≠ 0))
        fun t ht => (Real.rpow_pos_of_pos (by nlinarith [ht.1]) _).ne'
    exact (hc.mono Set.Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo
  have hK_int : IntegrableOn (K w) (Set.Ioo (0 : ℝ) 1) volume := by
    have hc : ContinuousOn (K w) (Set.Icc 0 1) := by
      dsimp only [K]
      refine (continuousOn_const.mul (Real.continuous_sqrt.comp_continuousOn
        ((continuousOn_const.sub continuousOn_id).mul (continuousOn_const.add continuousOn_id)))).div
        ((continuousOn_const.add (continuousOn_const.mul continuousOn_id)).rpow_const fun t ht =>
          Or.inl (by nlinarith [ht.1] : w + (1 - w) * t ≠ 0))
        fun t ht => (Real.rpow_pos_of_pos (by nlinarith [ht.1]) _).ne'
    exact hc.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  have hK'_meas : AEStronglyMeasurable (K' w) (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
    have hc : ContinuousOn (K' w) (Set.Ioo 0 1) := by
      dsimp only [K']
      have hx_c : ContinuousOn (fun t : ℝ => w + (1 - w) * t) (Set.Ioo 0 1) :=
        continuousOn_const.add (continuousOn_const.mul continuousOn_id)
      have hx_pos : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 < w + (1 - w) * t := fun t ht => by nlinarith [ht.1]
      have hsq_c : ContinuousOn (fun t : ℝ => Real.sqrt (w + t)) (Set.Ioo 0 1) :=
        Real.continuous_sqrt.comp_continuousOn (continuousOn_const.add continuousOn_id)
      have h1c : ContinuousOn (fun t : ℝ => (-2) * Real.sqrt (w + t) / (w + (1 - w) * t) ^ ((3 : ℝ) / 2))
          (Set.Ioo 0 1) :=
        (continuousOn_const.mul hsq_c).div (hx_c.rpow_const fun t ht => Or.inl (hx_pos t ht).ne')
          fun t ht => (Real.rpow_pos_of_pos (hx_pos t ht) _).ne'
      have h2c : ContinuousOn (fun t : ℝ => (1 - w) / (2 * Real.sqrt (w + t) * (w + (1 - w) * t) ^ ((3 : ℝ) / 2)))
          (Set.Ioo 0 1) :=
        continuousOn_const.div ((continuousOn_const.mul hsq_c).mul
          (hx_c.rpow_const fun t ht => Or.inl (hx_pos t ht).ne'))
          fun t ht => (mul_pos (mul_pos (by norm_num) (Real.sqrt_pos.mpr (by linarith [ht.1])))
            (Real.rpow_pos_of_pos (hx_pos t ht) _)).ne'
      have h3c : ContinuousOn (fun t : ℝ => 3 * (1 - w) * (1 - t) * Real.sqrt (w + t) / (2 * (w + (1 - w) * t) ^ ((5 : ℝ) / 2)))
          (Set.Ioo 0 1) :=
        ((continuousOn_const.mul (continuousOn_const.sub continuousOn_id)).mul hsq_c).div
          (continuousOn_const.mul (hx_c.rpow_const fun t ht => Or.inl (hx_pos t ht).ne'))
          fun t ht => (mul_pos (by norm_num) (Real.rpow_pos_of_pos (hx_pos t ht) _)).ne'
      exact (continuousOn_const.mul (Real.continuous_sqrt.comp_continuousOn
        (continuousOn_const.sub continuousOn_id))).mul ((h1c.add h2c).sub h3c)
    exact hc.aestronglyMeasurable measurableSet_Ioo
  have hd_I : HasDerivAt Iint (∫ t in Set.Ioo (0 : ℝ) 1, K' w t) w := by
    have hd_int := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Set.Ioo 0 1))
      (s := Set.Ioo a b) (isOpen_Ioo.mem_nhds ⟨haw, hwb⟩) hK_meas hK_int hK'_meas
      (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht s hs; exact hM s hs t ht)
      (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := M))
      (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht s hs; exact hK_deriv t ht s hs)).2
    refine hd_int.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds ⟨haw, hwb⟩] with s hs
    exact hI_K s hs
  -- Identify `∫ K' w t + 1/w - 1 = -(1-w) ∫ Dker (1-w) t`!
  have hd_R : HasDerivAt Rfun ((∫ t in Set.Ioo (0 : ℝ) 1, K' w t) + w⁻¹ - 1) w := by
    unfold Rfun
    have hlog := Real.hasDerivAt_log hw0.ne'
    have hlin : HasDerivAt (fun s : ℝ => 1 - s) (-1) w :=
      ((hasDerivAt_id w).const_sub 1).congr_deriv (by ring)
    exact ((hd_I.add hlog).add hlin).congr_deriv (by ring)
  refine hd_R.congr_deriv ?_
  -- Express `1/w - 1 = ∫_0^1 (1 - w) / (w + (1 - w) t) dt`... wait:
  -- Recall `-I'(w) - (1-w)/w = ∫_w^1 w √(1-x) / (x² √(1-w²/x)) dx`
  -- Let's match `K' w t` directly against `w * (1-w) * √(1-t) / (2 * (w+t)^{1/2} * x^{3/2})` + boundary!
  set l := 1 - w
  have hl0 : 0 < l := sub_pos.mpr hw1
  have h1_w : w⁻¹ - 1 = l / w := by simp only [l]; field_simp [hw0.ne']
  have h_ibp : (∫ t in Set.Ioo (0 : ℝ) 1, K' w t) + l / w =
      -(l * ∫ t in Set.Ioo (0 : ℝ) 1, Dker l t) := by
    -- Rewrite `∫_0^1 Dker l t dt` back as `∫_0^1 √(1-t) √(w+t) / (l (w+(1-w)t)^{1/2} ...)`
    -- Actually, by the exact identity `f(t) = (1-w) * √((1-t)/(w+t)) / (w+(1-w)t)^{1/2}`:
    -- `d/dt [ -2 (1-w)² √((1-t)(w+t)) / (w+(1-w)t)^{1/2} ]`... let's check the paper's proof!
    -- Paper: `I'(w) = -l/w - ∫_w^1 w √(1-x) / (x² √(1-w²/x)) dx`.
    -- Putting `x = w + l t` gives `∫_w^1 w √(1-x) / (x² √(1-w²/x)) dx = l ∫_0^1 w √(1-t) / (x^{3/2} √(w+t)) dt`!
    -- And `l / w - l ∫_0^1 Dker l t dt = ...`!
    -- Wait: let's check the identity at `t`:
    -- `-R'(w) = ∫_w^1 Pw w z / (1 - w z) dz = l ∫_0^1 D(l, t) dt`
    -- `= ∫_w^1 w √(1-x) / (x² √(1-w²/x)) dx` via `x = w / z`!
    -- Let's check that! Under `x = w / z`: `1 - w z = 1 - w² / x`, `1 - w / z = 1 - x`,
    -- `dz / (1 - w z) = (-w/x²) dx / (1 - w²/x)`, so `Pw w z dz / (1 - w z) = w √(1-x) / (x² √(1-w²/x)) dx`!
    -- SO: we just need `∫_0^1 K' w t dt = -l/w - l ∫_0^1 Dker l t dt`!
    -- Subtract the term `T2 = l² √(1-t) / (2 √(w+t) x^{3/2})` (which has `l - w = 1 - 2w`? Wait:
    -- notice `l ∫_0^1 Dker l t dt` equals `∫_0^1 l w √(1-t) / (√(w+t) x^{3/2}) dt`!
    -- Let's check the exact difference `K' w t + l w √(1-t) / (√(w+t) x^{3/2})`!)
    -- Compute it! Write `x = w + l t`, `a = 1 - t`, `b = w + t`, so `x = w a + b`:
    -- `K' w t + l w √a / (√b x^{3/2}) = l √a / (2 √b x^{5/2}) * [ -4 b x + l x - 3 l a b + 2 w x ]`!
    -- Wait: what is the antiderivative of `K' w t + l w √a / (√b x^{3/2})`?
    -- Check `G(t) = -l √a √b / (x^{1/2})`!
    -- `G'(t) = -l [ (a-b)/(2√a√b) / x^{1/2} - l √a√b / (2 x^{3/2}) ]`
    -- Wait, with `x^{-1/2}`: at `t = 0`, `G(0) = -l √(1·w) / √w = -l` (not `-l/w`).
    -- With `x^{-3/2}`: `G(0) = -l √w / w^{3/2} = -l / w`, `G(1) = 0`!
    -- `G(1) - G(0) = 0 - (-l/w) = l/w`! So try `H(t) = l √a √b / x^{3/2}`:
    -- Wait, `H(0) = l/w`, `H(1) = 0`, so `∫_0^1 H'(t) dt = -l/w`!
    -- Let's check `H'(t)` with `x = w + l t`, `a = 1 - t`, `b = w + t`:
    -- `a' = -1`, `b' = 1`, `x' = l`.
    -- `H'(t) = l [ (a - b) / (2 √a √b x^{3/2}) - 3 l √a √b / (2 x^{5/2}) ]`.
    -- We need `K' w t + l w √a / (√b x^{3/2}) - H'(t) = 0`!
    -- Let's factor out `l / (2 √a √b x^{5/2})`:
    -- From `K' w t`: `a * (-4 b x + l x - 3 l a b)`
    -- From `+ l w √a / (√b x^{3/2})`: `+ 2 w a x`
    -- From `- H'(t)`: `- (a - b) x + 3 l a b`
    --WAIT: `K' w t` has `1 - s` in front, `t ∈ (0,1)` has `w+t` and `1-t`!
    -- Check the coefficient of `x`:
    -- `a * (-4b + l + 2w) - (a - b) = a(-4b + 1 + w) - a + b = a(-4b + w) + b`.
    -- Not zero! Because `K(s, t)` has `(1 - s)^2 = l^2` and `x = w + l t`!
    -- Check `H(t) = l √(1 - t) √(w + t) / x^{3/2}` vs `H(t) = -l (1-t) √(w+t) / ...` — oh! We got `x = w + l t`, so the antiderivative is `H(t) = l √((1-t)(w+t)) / x^{3/2} * (1-t)`?
    -- Wait: let's simply change back to `x`!
    -- In `I(w) = ∫_w^1 √(1 - x) √(1 - w² / x) / x dx`, the integrand is `F(w, x)`.
    -- Under `x = w + l t`, `F(w, x) * l = K(w, t)`!
    -- By the chain rule, `∂_w K(w, t) = l * ∂_w F(w, x) + (1 - t) * l * ∂_x F(w, x) - F(w, x)`
    -- `= l * ∂_w F(w, x) + ∂_t [ (1 - t) * F(w, x) ]`!!
    -- OH!! GENIUS!! Look at that:
    -- `d/dt [ (1 - t) * F(w, w + l t) ] = -F(w, x) + (1 - t) * l * ∂_x F(w, x)`!
    -- And at `t = 1`: `0`. At `t = 0`: `F(w, w) = √(1 - w) √(1 - w) / w = (1 - w) / w = l / w`!!
    -- So `∫_0^1 d/dt [(1 - t) F(w, w + l t)] dt = -l / w`!!
    -- And `l * ∂_w F(w, x) = -l * w √(1 - x) / (x² √(1 - w² / x)) = -l * w √(1-t) / (x^{3/2} √(w+t))`!!
    -- Let's verify `K' w t - d/dt[(1-t) F(w, w+lt)] = -l w √(1-t) / (x^{3/2} √(w+t))`! It's pure algebra!
    let P (t : ℝ) : ℝ := (1 - t) * (1 - w) * Real.sqrt ((1 - t) * (w + t)) / (w + (1 - w) * t) ^ ((3 : ℝ) / 2)
    have hP_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        HasDerivAt P (K' w t + l * w * Real.sqrt (1 - t) / (Real.sqrt (w + t) * (w + l * t) ^ ((3 : ℝ) / 2))) t := by
      intro t ht
      have h1t : 0 < 1 - t := sub_pos.mpr ht.2
      have hwt : 0 < w + t := by linarith [ht.1]
      have hx : 0 < w + l * t := by nlinarith [ht.1]
      have hev : P =ᶠ[nhds t] fun u => l * (1 - u) * Real.sqrt (1 - u) * Real.sqrt (w + u) *
          (w + l * u) ^ (-(3 : ℝ) / 2) := by
        filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu
        have hxu : 0 < w + l * u := by nlinarith [hu.1]
        dsimp only [P]; rw [Real.sqrt_mul (sub_nonneg.mpr hu.2.le), neg_div, Real.rpow_neg hxu.le]; ring
      have hd1 : HasDerivAt (fun u : ℝ => l * (1 - u)) (-l) t :=
        (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).const_mul l).congr_deriv (by ring)
      have hd2 : HasDerivAt (fun u : ℝ => Real.sqrt (1 - u)) (-(1 / (2 * Real.sqrt (1 - t)))) t := by
        have h := (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).sqrt h1t.ne')
        refine h.congr_deriv ?_
        simp only [Pi.sub_apply, id_eq]; ring
      have hd3 : HasDerivAt (fun u : ℝ => Real.sqrt (w + u)) (1 / (2 * Real.sqrt (w + t))) t := by
        have h := (((hasDerivAt_const t w).add (hasDerivAt_id t)).sqrt hwt.ne')
        refine h.congr_deriv ?_
        simp only [Pi.add_apply, id_eq]; ring
      have hd4 : HasDerivAt (fun u : ℝ => (w + l * u) ^ (-(3 : ℝ) / 2))
          ((-(3 : ℝ) / 2) * (w + l * t) ^ (-(5 : ℝ) / 2) * l) t := by
        have hlin : HasDerivAt (fun u : ℝ => w + l * u) l t :=
          ((hasDerivAt_const t w).add ((hasDerivAt_id t).const_mul l)).congr_deriv (by ring)
        exact (hlin.rpow_const (p := -(3 : ℝ) / 2) (Or.inl hx.ne')).congr_deriv (by
          rw [show -(3 : ℝ) / 2 - 1 = -(5 : ℝ) / 2 by norm_num]; ring)
      refine (((hd1.mul hd2).mul hd3).mul hd4).congr_of_eventuallyEq hev |>.congr_deriv ?_
      dsimp only [K']
      have hxp3 : (w + l * t) ^ (-(3 : ℝ) / 2) = 1 / (w + l * t) ^ ((3 : ℝ) / 2) := by
        rw [neg_div, Real.rpow_neg hx.le, one_div]
      have hxp5 : (w + l * t) ^ (-(5 : ℝ) / 2) = 1 / (w + l * t) ^ ((5 : ℝ) / 2) := by
        rw [neg_div, Real.rpow_neg hx.le, one_div]
      have hxp_rel : (w + l * t) ^ ((5 : ℝ) / 2) = (w + l * t) * (w + l * t) ^ ((3 : ℝ) / 2) := by
        rw [show (5 : ℝ) / 2 = 1 + 3 / 2 by norm_num, Real.rpow_add hx, Real.rpow_one]
      have hsq1 : Real.sqrt (1 - t) ^ 2 = 1 - t := Real.sq_sqrt h1t.le
      have hsq2 : Real.sqrt (w + t) ^ 2 = w + t := Real.sq_sqrt hwt.le
      have hne1 : Real.sqrt (1 - t) ≠ 0 := (Real.sqrt_pos.mpr h1t).ne'
      have hne2 : Real.sqrt (w + t) ≠ 0 := (Real.sqrt_pos.mpr hwt).ne'
      have hne3 : (w + l * t) ^ ((3 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hx _).ne'
      rw [hxp3, hxp5, hxp_rel]
      simp only [Pi.mul_apply, l] at hne3 hx ⊢
      field_simp [hne1, hne2, hne3, hx.ne']
      rw [hsq1, hsq2]; ring
    -- Apply FTC on `[0, 1]` to `P`: `P(1) - P(0) = -l/w`!
    have hP_cont : ContinuousOn P (Set.Icc 0 1) := by
      dsimp only [P]
      refine (((continuousOn_const.sub continuousOn_id).mul continuousOn_const).mul
        (Real.continuous_sqrt.comp_continuousOn
          ((continuousOn_const.sub continuousOn_id).mul (continuousOn_const.add continuousOn_id)))).div
        ((continuousOn_const.add (continuousOn_const.mul continuousOn_id)).rpow_const fun t ht =>
          Or.inl (by nlinarith [ht.1] : w + (1 - w) * t ≠ 0))
        fun t ht => (Real.rpow_pos_of_pos (by nlinarith [ht.1]) _).ne'
    have hP'_int : IntegrableOn (fun t =>
        K' w t + l * w * Real.sqrt (1 - t) / (Real.sqrt (w + t) * (w + l * t) ^ ((3 : ℝ) / 2)))
        (Set.Ioo 0 1) volume := by
      refine (integrableOn_const (hs := measure_Ioo_lt_top.ne)
        (C := M + l * w / (Real.sqrt w * w ^ ((3 : ℝ) / 2)))).mono' ?_ ?_
      · refine hK'_meas.add ?_
        have hx_c : ContinuousOn (fun t : ℝ => w + l * t) (Set.Ioo 0 1) :=
          continuousOn_const.add (continuousOn_const.mul continuousOn_id)
        have hc : ContinuousOn (fun t : ℝ =>
            l * w * Real.sqrt (1 - t) / (Real.sqrt (w + t) * (w + l * t) ^ ((3 : ℝ) / 2))) (Set.Ioo 0 1) :=
          (continuousOn_const.mul (Real.continuous_sqrt.comp_continuousOn (continuousOn_const.sub continuousOn_id))).div
            ((Real.continuous_sqrt.comp_continuousOn (continuousOn_const.add continuousOn_id)).mul
              (hx_c.rpow_const fun t ht => Or.inl (by nlinarith [ht.1] : w + l * t ≠ 0)))
            fun t ht => (mul_pos (Real.sqrt_pos.mpr (by linarith [ht.1]))
              (Real.rpow_pos_of_pos (by nlinarith [ht.1]) _)).ne'
        exact hc.aestronglyMeasurable measurableSet_Ioo
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        have h1 : ‖K' w t‖ ≤ M := hM w ⟨haw, hwb⟩ t ht
        have h2 : ‖l * w * Real.sqrt (1 - t) / (Real.sqrt (w + t) * (w + l * t) ^ ((3 : ℝ) / 2))‖ ≤
            l * w / (Real.sqrt w * w ^ ((3 : ℝ) / 2)) := by
          rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (mul_nonneg (mul_nonneg hl0.le hw0.le) (Real.sqrt_nonneg _))
            (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_pos_of_pos (by nlinarith [ht.1]) _).le))]
          have hsq1 : Real.sqrt (1 - t) ≤ 1 := by simpa using Real.sqrt_le_sqrt (by linarith [ht.1] : 1 - t ≤ 1)
          have hsq2 : Real.sqrt w ≤ Real.sqrt (w + t) := Real.sqrt_le_sqrt (by linarith [ht.1])
          have hx3 : w ^ ((3 : ℝ) / 2) ≤ (w + l * t) ^ ((3 : ℝ) / 2) :=
            Real.rpow_le_rpow hw0.le (by nlinarith [ht.1]) (by norm_num)
          exact div_le_div₀ (mul_nonneg hl0.le hw0.le)
            (mul_le_of_le_one_right (mul_nonneg hl0.le hw0.le) hsq1)
            (mul_pos (Real.sqrt_pos.mpr hw0) (Real.rpow_pos_of_pos hw0 _))
            (mul_le_mul hsq2 hx3 (Real.rpow_pos_of_pos hw0 _).le (Real.sqrt_nonneg _))
        exact (norm_add_le _ _).trans (add_le_add h1 h2)
    have hftc : ∫ t in Set.Ioo (0 : ℝ) 1,
        (K' w t + l * w * Real.sqrt (1 - t) / (Real.sqrt (w + t) * (w + l * t) ^ ((3 : ℝ) / 2))) =
        P 1 - P 0 := by
      rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hP_cont hP_deriv
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr hP'_int)
    have hP1 : P 1 = 0 := by simp [P]
    have hP0 : P 0 = l / w := by
      simp only [P, sub_zero, one_mul, add_zero, mul_zero]
      have hw32 : w ^ ((3 : ℝ) / 2) = w * Real.sqrt w := by
        rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hw0, Real.rpow_one,
          ← Real.sqrt_eq_rpow]
      rw [hw32]; simp only [l]; field_simp [hw0.ne', (Real.sqrt_pos.mpr hw0).ne']
    rw [hP1, hP0, zero_sub] at hftc
    have hK'_int : IntegrableOn (K' w) (Set.Ioo 0 1) volume :=
      (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := M)).mono' hK'_meas
        (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht; exact hM w ⟨haw, hwb⟩ t ht)
    have hD_int_eq : ∫ t in Set.Ioo (0 : ℝ) 1,
        l * w * Real.sqrt (1 - t) / (Real.sqrt (w + t) * (w + l * t) ^ ((3 : ℝ) / 2)) =
        l * ∫ t in Set.Ioo (0 : ℝ) 1, Dker l t := by
      -- Substitute `t ↦ 1 - t`? Even better: substitute `s = w * (1 - t) / (w + l * t)`!
      -- Check: `1 - s = (w + l t - w + w t) / (w + l t) = t / (w + l t)`!
      -- `s = w(1-t)/(w+lt)` maps `(0, 1) → (0, 1)` strictly decreasing!
      -- Wait: `ds = -w dt / (w + l t)²`!
      -- Check `Dker l s * (-ds) = √(w(1-t)/(w+lt)) / √(...) * w dt / (w+lt)²`!
      -- Actually `1 - l(1-s) = 1 - l t / (w + l t) = w / (w + l t)`!
      -- `1 + (1-l)(1-s) = 1 + w t / (w + l t) = (w + t) / (w + l t)`!
      -- OH!! Look at the cancellation:
      -- `Dker l s = √(t / (w + l t)) / √(w(w + t) / (w + l t)²) = √t √(w + l t) / √(w (w + t))`!
      -- Multiply by `|ds| = w dt / (w + l t)²`:
      -- `Dker l s * |ds| = √w √t / (√(w + t) (w + l t)^{3/2}) dt`!
      -- That has `s = 1 - (w + l t) / ...`, so `1 - t` becomes `s = t / (w + l t)`!
      -- Let's check `φ(t) = w(1 - t) / (w + l t)` vs `ψ(t) = t / (w + l t)`!
      -- At `t = 0`: `ψ(0) = 0`. At `t = 1`: `ψ(1) = 1 / (w + l) = 1`.
      -- `ψ'(t) = w / (w + l t)²`!
      -- And `1 - ψ(t) = w(1 - t) / (w + l t)`.
      -- `1 - l(1 - ψ(t)) = 1 - l w(1 - t) / (w + l t) = (w + l t - l w + l w t) / (w + l t) = w (1 - l + t + l t) / (w + l t)`.
      -- Try `φ(t) = w(1 - t) / (w + l t)` with `1 - s = t / (w + l t)`:
      -- Then `1 - l(1 - s) = w / (w + l t)`, `1 + w(1 - s) = (w + t) / (w + l t)`.
      -- So `Dker l (1 - s)` = `√(w(1-t)/(w+lt)) / √(w(w+t)/(w+lt)²) = √(1-t) √(w+lt) / √(w+t)`!
      -- Wait: `Dker l s` has `s` in numerator, and `1 - s` in denominator!
      -- Putting `s = 1 - t / (w + l t) = w(1 - t) / (w + l t)`:
      -- `Dker l s |ds| = w √(1 - t) / (√(w + t) (w + l t)^{3/2}) dt`!!
      -- YES! EXACT MATCH!!
      let φ (t : ℝ) : ℝ := w * (1 - t) / (w + l * t)
      have himg : φ '' Set.Ioo (0 : ℝ) 1 = Set.Ioo 0 1 := by
        ext s; constructor
        · rintro ⟨t, ht, rfl⟩
          have hx : 0 < w + l * t := by nlinarith [ht.1]
          exact ⟨div_pos (mul_pos hw0 (sub_pos.mpr ht.2)) hx,
            (div_lt_one hx).mpr (by simp only [l]; nlinarith [ht.1])⟩
        · intro hs
          have hden : 0 < w + l * s := by nlinarith [hs.1]
          refine ⟨w * (1 - s) / (w + l * s),
            ⟨div_pos (mul_pos hw0 (sub_pos.mpr hs.2)) hden,
              (div_lt_one hden).mpr (by simp only [l]; nlinarith [hs.1])⟩, ?_⟩
          dsimp only [φ]
          have h1 : w + l * (w * (1 - s) / (w + l * s)) = w / (w + l * s) := by
            rw [mul_div_assoc', add_div_eq_mul_add_div _ _ hden.ne']; congr 1; simp only [l]; ring
          have h2 : w * (1 - w * (1 - s) / (w + l * s)) = w * s / (w + l * s) := by
            rw [sub_div' hden.ne', mul_div_assoc']; congr 1; simp only [l]; ring
          rw [h2, h1, div_div_div_cancel_right₀ hden.ne', mul_div_cancel_left₀ _ hw0.ne']
      have hinj : Set.InjOn φ (Set.Ioo (0 : ℝ) 1) := by
        intro x hx y hy h
        dsimp only [φ] at h
        have hx0 : 0 < w + l * x := by nlinarith [hx.1]
        have hy0 : 0 < w + l * y := by nlinarith [hy.1]
        field_simp [hx0.ne', hy0.ne'] at h
        have hx0' : w + x * (1 - w) ≠ 0 := by simp only [l] at hx0; linarith
        have hcross : (1 - x) * (w + (1 - w) * y) = (1 - y) * (w + x * (1 - w)) := by
          have h' := h; simp only [l] at h'; exact (div_eq_iff hx0').mp h'
        linarith [hcross]
      have hd : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
          HasDerivWithinAt φ (-(w / (w + l * t) ^ 2)) (Set.Ioo 0 1) t := fun t ht => by
        have hx : 0 < w + l * t := by nlinarith [ht.1]
        have h1 : HasDerivAt (fun u : ℝ => w * (1 - u)) (-w) t :=
          (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).const_mul w).congr_deriv (by ring)
        have h2 : HasDerivAt (fun u : ℝ => w + l * u) l t :=
          ((hasDerivAt_const t w).add ((hasDerivAt_id t).const_mul l)).congr_deriv (by ring)
        exact (h1.div h2 hx.ne' |>.congr_deriv (by simp only [l]; field_simp [hx.ne']; ring)).hasDerivWithinAt
      rw [← integral_const_mul]
      conv_rhs => rw [← himg, MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hd hinj]
      refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
      have hx : 0 < w + l * t := by nlinarith [ht.1]
      have h1t : 0 < 1 - t := sub_pos.mpr ht.2
      have hwt : 0 < w + t := by linarith [ht.1]
      rw [smul_eq_mul, abs_neg, abs_of_pos (by positivity)]
      dsimp only [Dker, φ]
      have h1ms : 1 - w * (1 - t) / (w + l * t) = t / (w + l * t) := by
        rw [sub_div' hx.ne']; congr 1; simp only [l]; ring
      have hden1 : 1 - l * (t / (w + l * t)) = w / (w + l * t) := by
        rw [mul_div_assoc', sub_div' hx.ne']; congr 1; ring
      have hden2 : 1 + (1 - l) * (t / (w + l * t)) = (w + t) / (w + l * t) := by
        rw [mul_div_assoc', add_div_eq_mul_add_div _ _ hx.ne']; congr 1; simp only [l]; ring
      rw [h1ms, hden1, hden2,
        Real.sqrt_div (mul_nonneg hw0.le h1t.le), Real.sqrt_mul hw0.le,
        show w / (w + l * t) * ((w + t) / (w + l * t)) = w * (w + t) / (w + l * t) ^ 2 by
          rw [div_mul_div_comm, ← sq],
        Real.sqrt_div (mul_nonneg hw0.le hwt.le), Real.sqrt_mul hw0.le,
        Real.sqrt_sq hx.le]
      have hx32 : (w + l * t) ^ ((3 : ℝ) / 2) = (w + l * t) * Real.sqrt (w + l * t) := by
        rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hx, Real.rpow_one,
          ← Real.sqrt_eq_rpow]
      rw [hx32]
      have hw_ne : Real.sqrt w ≠ 0 := (Real.sqrt_pos.mpr hw0).ne'
      have hx_ne : Real.sqrt (w + l * t) ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
      have hwt_ne : Real.sqrt (w + t) ≠ 0 := (Real.sqrt_pos.mpr hwt).ne'
      field_simp [hw_ne, hx_ne, hwt_ne, hx.ne']
    have hadd_int : IntegrableOn (fun t =>
        l * w * Real.sqrt (1 - t) / (Real.sqrt (w + t) * (w + l * t) ^ ((3 : ℝ) / 2)))
        (Set.Ioo 0 1) volume := by
      have : (fun t => l * w * Real.sqrt (1 - t) / (Real.sqrt (w + t) * (w + l * t) ^ ((3 : ℝ) / 2))) =
          fun t => (K' w t + l * w * Real.sqrt (1 - t) / (Real.sqrt (w + t) * (w + l * t) ^ ((3 : ℝ) / 2))) - K' w t := by
        ext t; ring
      rw [this]; exact hP'_int.sub hK'_int
    rw [integral_add hK'_int hadd_int, hD_int_eq] at hftc
    linarith [hftc]
  rw [add_sub_assoc, h1_w]; linarith [h_ibp]

private lemma Dker_continuousOn {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    ContinuousOn (Dker r) (Set.Ioo 0 1) := by
  unfold Dker
  refine (Real.continuous_sqrt.comp_continuousOn continuousOn_id).div
    (Real.continuous_sqrt.comp_continuousOn (by fun_prop))
    fun t ht => (Real.sqrt_pos.mpr (mul_pos
      (by
        have h1t : 0 < 1 - t := sub_pos.mpr ht.2
        have hle : r * (1 - t) ≤ 1 * (1 - t) := mul_le_mul_of_nonneg_right hr1 h1t.le
        linarith [ht.1])
      (by
        have h1t : 0 < 1 - t := sub_pos.mpr ht.2
        have hnn : 0 ≤ (1 - r) * (1 - t) := mul_nonneg (sub_nonneg.mpr hr1) h1t.le
        linarith))).ne'

private lemma Dker_integrableOn {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    IntegrableOn (Dker r) (Set.Ioo 0 1) volume :=
  (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := (1 : ℝ))).mono'
    ((Dker_continuousOn hr0 hr1).aestronglyMeasurable measurableSet_Ioo)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      rw [Real.norm_eq_abs, abs_of_nonneg (Dker_nonneg ht)]
      exact Dker_le_one hr0 hr1 ht)

private lemma continuousOn_integral_Dker {s : Set ℝ} (hs : ∀ r ∈ s, 0 ≤ r ∧ r ≤ 1) :
    ContinuousOn (fun r => ∫ t in Set.Ioo (0 : ℝ) 1, Dker r t) s :=
  continuousOn_of_dominated (bound := fun _ => (1 : ℝ))
    (fun r hr => (Dker_integrableOn (hs r hr).1 (hs r hr).2).aestronglyMeasurable)
    (fun r hr => by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      rw [Real.norm_eq_abs, abs_of_nonneg (Dker_nonneg ht)]
      exact Dker_le_one (hs r hr).1 (hs r hr).2 ht)
    (integrableOn_const (hs := measure_Ioo_lt_top.ne))
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      unfold Dker
      refine continuousOn_const.div (Real.continuous_sqrt.comp_continuousOn (by fun_prop))
        fun r hr => (Real.sqrt_pos.mpr (mul_pos
          (by
            have h1t : 0 < 1 - t := sub_pos.mpr ht.2
            have hle : r * (1 - t) ≤ 1 * (1 - t) := mul_le_mul_of_nonneg_right (hs r hr).2 h1t.le
            linarith [ht.1])
          (by
            have h1t : 0 < 1 - t := sub_pos.mpr ht.2
            have hnn : 0 ≤ (1 - r) * (1 - t) := mul_nonneg (sub_nonneg.mpr (hs r hr).2) h1t.le
            linarith))).ne')

private lemma Iint_tendsto_one :
    Tendsto (fun u => Iint u) (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
  have hbd : ∀ u ∈ Set.Ioo (1 / 2 : ℝ) 1, 0 ≤ Iint u ∧ Iint u ≤ 2 * (1 - u) := fun u hu => by
    unfold Iint
    constructor
    · exact setIntegral_nonneg measurableSet_Ioo fun z hz =>
        div_nonneg (Real.sqrt_nonneg _) (by linarith [hu.1, hz.1])
    · have hle : ∀ z ∈ Set.Ioo u 1, Pw u z / z ≤ 2 := fun z hz => by
        have hP : Pw u z ≤ 1 := by
          unfold Pw
          have h1 : 0 ≤ 1 - u * z := by nlinarith [hu.1, hu.2, hz.2]
          have h2 : 0 ≤ 1 - u / z := sub_nonneg.mpr ((div_le_one (by linarith [hu.1, hz.1])).mpr hz.1.le)
          have h3 : 1 - u * z ≤ 1 := by nlinarith [hu.1, hz.1]
          have h4 : 1 - u / z ≤ 1 := by
            linarith [div_pos (by linarith [hu.1] : 0 < u) (by linarith [hu.1, hz.1] : 0 < z)]
          simpa using Real.sqrt_le_sqrt (mul_le_one₀ h3 h2 h4)
        exact (div_le_iff₀ (by linarith [hu.1, hz.1])).mpr (by linarith [hu.1, hz.1])
      have hcont : ContinuousOn (fun z => Pw u z / z) (Set.Icc u 1) :=
        (Real.continuous_sqrt.comp_continuousOn
          ((continuousOn_const.sub (continuousOn_const.mul continuousOn_id)).mul
           (continuousOn_const.sub (continuousOn_const.div continuousOn_id fun z hz =>
             (by linarith [hu.1, hz.1] : z ≠ 0))))).div continuousOn_id fun z hz =>
               (by linarith [hu.1, hz.1] : z ≠ 0)
      calc ∫ z in Set.Ioo u 1, Pw u z / z
          ≤ ∫ _z in Set.Ioo u 1, (2 : ℝ) :=
            setIntegral_mono_on (hcont.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self)
              (integrableOn_const (hs := measure_Ioo_lt_top.ne)) measurableSet_Ioo hle
        _ = 2 * (1 - u) := by
            simp only [integral_const, Measure.real_def, Measure.restrict_apply_univ,
              Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr hu.2.le), smul_eq_mul]; ring
  have htop : Tendsto (fun u : ℝ => 2 * (1 - u)) (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
    have hc : Continuous (fun u : ℝ => 2 * (1 - u)) := by fun_prop
    have := (hc.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Set.Iio 1))
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop ?_ ?_
  · filter_upwards [Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1)] with u hu; exact (hbd u hu).1
  · filter_upwards [Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1)] with u hu; exact (hbd u hu).2

private lemma Rfun_tendsto_zero {l : ℝ} (hl1 : l < 1) :
    Tendsto (fun s : ℝ => Rfun (1 - s)) (nhdsWithin 0 (Set.Icc 0 l)) (nhds 0) := by
  have hI : Tendsto (fun s : ℝ => Iint (1 - s)) (nhdsWithin 0 (Set.Icc 0 l)) (nhds 0) := by
    have := Metric.tendsto_nhdsWithin_nhds.mp Iint_tendsto_one
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε; obtain ⟨δ, hδ, h⟩ := this ε hε
    refine ⟨δ, hδ, fun s hs hdist => ?_⟩
    by_cases h0 : s = 0
    · subst h0; simp [Iint, hε]
    · have hlt : 1 - s < 1 := by linarith [lt_of_le_of_ne hs.1 (Ne.symm h0)]
      exact h hlt (by rw [Real.dist_eq] at hdist ⊢; simpa using hdist)
  have h1m : Tendsto (fun s : ℝ => 1 - s) (nhdsWithin 0 (Set.Icc 0 l)) (nhds 1) := by
    have hc : Continuous (fun s : ℝ => 1 - s) := by fun_prop
    have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Icc 0 l))
    simpa using this
  have hlog : Tendsto (fun s : ℝ => Real.log (1 - s)) (nhdsWithin 0 (Set.Icc 0 l)) (nhds 0) := by
    have hcomp := (Real.continuousAt_log one_ne_zero).tendsto.comp h1m
    change Tendsto (fun s : ℝ => Real.log (1 - s)) (nhdsWithin 0 (Set.Icc 0 l)) (nhds (Real.log 1)) at hcomp
    rwa [Real.log_one] at hcomp
  have hlin : Tendsto (fun s : ℝ => 1 - (1 - s)) (nhdsWithin 0 (Set.Icc 0 l)) (nhds 0) := by
    have hc : Continuous (fun s : ℝ => 1 - (1 - s)) := by fun_prop
    have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Icc 0 l))
    simpa using this
  have hsum := (hI.add hlog).add hlin
  simpa [Rfun] using hsum

/-- Lemma `lem:u`: for `0 < w = r/2 ≤ 1`, `l = 1 - w`,
`U(r) / r² ≤ c (-log w - l) + b_2 l² + b_3 l³`. -/
theorem Uint_div_sq_le_poly {w : ℝ} (hw0 : 0 < w) (hw1 : w ≤ 1) :
    Uint (2 * w) / (2 * w) ^ 2 ≤
      cC * (-Real.log w - (1 - w)) + b2C * (1 - w) ^ 2 + b3C * (1 - w) ^ 3 := by
  by_cases hw_eq : w = 1
  · subst hw_eq
    simp [Uint_eq_zero_of_ge_two (le_refl 2)]
  have hw_lt : w < 1 := lt_of_le_of_ne hw1 hw_eq
  set l := 1 - w
  have hl0 : 0 < l := sub_pos.mpr hw_lt
  have hl1 : l < 1 := by simp only [l]; linarith
  -- Step 1: `R(w) = I(w) + log w + l` satisfies `R(1 - l) = ∫_0^l s (∫_0^1 D(s, t) dt) ds`.
  have hR_int : Rfun w = ∫ s in (0 : ℝ)..l, s * ∫ t in Set.Ioo (0 : ℝ) 1, Dker s t := by
    let g (s : ℝ) : ℝ := Rfun (1 - s)
    let g' (s : ℝ) : ℝ := s * ∫ t in Set.Ioo (0 : ℝ) 1, Dker s t
    have hD_cont : ContinuousOn g' (Set.Icc 0 l) :=
      continuousOn_id.mul (continuousOn_integral_Dker fun s hs => ⟨hs.1, hs.2.trans hl1.le⟩)
    have hg_cont : ContinuousOn g (Set.Icc 0 l) := by
      intro s hs
      by_cases hs0 : s = 0
      · subst hs0
        rw [ContinuousWithinAt, show g 0 = 0 by simp [g, Rfun, Iint]]
        exact Rfun_tendsto_zero hl1
      · have hs_pos : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hs0)
        have h1 := hasDerivAt_Rfun (by linarith [hs.2] : 0 < 1 - s) (by linarith)
        have h2 : HasDerivAt (fun u : ℝ => 1 - u) (-1) s :=
          ((hasDerivAt_id s).const_sub 1).congr_deriv (by ring)
        exact (h1.comp s h2).continuousAt.continuousWithinAt
    have hg_deriv : ∀ s ∈ Set.Ioo 0 l, HasDerivAt g (g' s) s := fun s hs => by
      have h1 := hasDerivAt_Rfun (by linarith [hs.2] : 0 < 1 - s) (by linarith [hs.1])
      have h2 : HasDerivAt (fun u : ℝ => 1 - u) (-1) s :=
        ((hasDerivAt_id s).const_sub 1).congr_deriv (by ring)
      exact (h1.comp s h2).congr_deriv (by dsimp only [g']; ring)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hl0.le hg_cont hg_deriv
      (hD_cont.intervalIntegrable_of_Icc hl0.le)
    have hg0 : g 0 = 0 := by simp [g, Rfun, Iint]
    have hgl : g l = Rfun w := by simp [g, l]
    rw [hg0, hgl, sub_zero] at hftc
    exact hftc.symm
  -- Step 2: bound `∫_0^1 D(s, t) dt ≤ (1 - s)(π/2 - 1) + s` and `∫_0^1 t D(s, t) dt ≤ (1 - s)(3π/4 - 2) + s/2`.
  have hD_int_le : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ∫ t in Set.Ioo (0 : ℝ) 1, Dker s t ≤ (1 - s) * (Real.pi / 2 - 1) + s := by
    intro s hs
    have h0_int : IntegrableOn (Dker 0) (Set.Ioo 0 1) volume := by
      refine (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := (1 : ℝ))).mono' ?_ ?_
      · have hc : ContinuousOn (Dker 0) (Set.Ioo 0 1) := Dker_continuousOn le_rfl zero_le_one
        exact hc.aestronglyMeasurable measurableSet_Ioo
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        rw [Real.norm_eq_abs, abs_of_nonneg (Dker_nonneg ht)]
        exact Dker_le_one le_rfl zero_le_one ht
    have hs_int : IntegrableOn (Dker s) (Set.Ioo 0 1) volume := Dker_integrableOn hs.1 hs.2
    have h1_int : IntegrableOn (Dker 1) (Set.Ioo 0 1) volume :=
      (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := (1 : ℝ))).congr_fun
        (fun t ht => (Dker_one ht).symm) measurableSet_Ioo
    calc ∫ t in Set.Ioo (0 : ℝ) 1, Dker s t
        ≤ ∫ t in Set.Ioo (0 : ℝ) 1, ((1 - s) * Dker 0 t + s * Dker 1 t) :=
          setIntegral_mono_on hs_int ((h0_int.const_mul _).add (h1_int.const_mul _))
            measurableSet_Ioo fun t ht => Dker_le_chord hs.1 hs.2 ht
      _ = (1 - s) * (∫ t in Set.Ioo 0 1, Dker 0 t) + s * ∫ t in Set.Ioo 0 1, Dker 1 t := by
          rw [integral_add (h0_int.const_mul _) (h1_int.const_mul _),
            integral_const_mul, integral_const_mul]
      _ = (1 - s) * (Real.pi / 2 - 1) + s := by
          rw [integral_Dker_zero, setIntegral_congr_fun measurableSet_Ioo (fun t ht => Dker_one ht)]
          simp [Measure.real_def, Real.volume_Ioo]
  have hH_le : Hint w ≤ (3 * Real.pi / 4 - 2) * l ^ 2 + (1 / 2 - (3 * Real.pi / 4 - 2)) * l ^ 3 := by
    have ht0_int : IntegrableOn (fun t => t * Dker 0 t) (Set.Ioo 0 1) volume := by
      refine (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := (1 : ℝ))).mono'
        ((continuousOn_id.mul (Dker_continuousOn le_rfl zero_le_one)).aestronglyMeasurable measurableSet_Ioo) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ht.1.le (Dker_nonneg ht))]
      exact (mul_le_of_le_one_right ht.1.le (Dker_le_one le_rfl zero_le_one ht)).trans ht.2.le
    have htl_int : IntegrableOn (fun t => t * Dker l t) (Set.Ioo 0 1) volume := by
      refine (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := (1 : ℝ))).mono'
        ((continuousOn_id.mul (Dker_continuousOn hl0.le hl1.le)).aestronglyMeasurable measurableSet_Ioo) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ht.1.le (Dker_nonneg ht))]
      exact (mul_le_of_le_one_right ht.1.le (Dker_le_one hl0.le hl1.le ht)).trans ht.2.le
    have ht1_int : IntegrableOn (fun t => t * Dker 1 t) (Set.Ioo 0 1) volume :=
      (continuous_id.continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self).congr_fun
        (fun t ht => by simp [Dker_one ht]) measurableSet_Ioo
    have hdiv : Hint w / l ^ 2 ≤ (1 - l) * (3 * Real.pi / 4 - 2) + l * (1 / 2) := by
      rw [Hint_div_sq_eq hw0 hw_lt]
      calc ∫ t in Set.Ioo (0 : ℝ) 1, t * Dker l t
          ≤ ∫ t in Set.Ioo (0 : ℝ) 1, ((1 - l) * (t * Dker 0 t) + l * (t * Dker 1 t)) :=
            setIntegral_mono_on htl_int ((ht0_int.const_mul _).add (ht1_int.const_mul _))
              measurableSet_Ioo fun t ht => by
                have := Dker_le_chord hl0.le hl1.le ht; nlinarith [ht.1]
        _ = (1 - l) * (∫ t in Set.Ioo 0 1, t * Dker 0 t) +
              l * (∫ t in Set.Ioo 0 1, t * Dker 1 t) := by
            rw [integral_add (ht0_int.const_mul _) (ht1_int.const_mul _),
              integral_const_mul, integral_const_mul]
        _ = (1 - l) * (3 * Real.pi / 4 - 2) + l * (1 / 2) := by
            rw [integral_mul_Dker_zero,
              setIntegral_congr_fun measurableSet_Ioo (fun t ht => by rw [Dker_one ht, mul_one]),
              setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
            have hd : ∀ t : ℝ, HasDerivAt (fun s => s ^ 2 / 2) t t := fun t =>
              ((hasDerivAt_pow 2 t).div_const 2).congr_deriv (by push_cast; ring)
            rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
              (continuous_id.intervalIntegrable _ _)]
            ring
    have hmul := mul_le_mul_of_nonneg_right hdiv (sq_nonneg l)
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 hl0.ne')] at hmul
    linarith
  -- Step 3: sharper bound on `R(w)` via the chord of `p ↦ ∫_0^1 D(p, t) dt` on `[0, 1]`!
  -- Actually `D(s, t) ≤ (1 - s) D(0, t) + s D(1, t)` gives `R(w) ≤ (π/4 - 1/2) l² + (1/3 - (π/6 - 1/3)) l³`.
  -- Check numerically: `log 4 - 1 ≈ 0.3863`, `π/4 - 1/2 ≈ 0.2854`, diff `≈ 0.1009`.
  -- `1/3 - (π/6 - 1/3) = 2/3 - π/6 ≈ 0.1431 > 0.1009`, so wait: the chord with `D(1,t)=1` is slightly LOOSER than `b_3`!
  -- So prove `R(1 - l) / l² ≤ (1 - l)(π/4 - 1/2) + l (log 4 - 1)` using `D(p l, t) ≤ (1 - l) D(0, t) + l D(p, t)`!
  have hR_le : Rfun w ≤ (Real.pi / 4 - 1 / 2) * l ^ 2 + (Real.log 4 - 1 - (Real.pi / 4 - 1 / 2)) * l ^ 3 := by
    -- Compute `∫_0^1 s (∫_0^1 D(s, t) dt) ds = log 4 - 1`!
    have hR_one : ∫ s in (0 : ℝ)..(1 : ℝ), s * ∫ t in Set.Ioo (0 : ℝ) 1, Dker s t = Real.log 4 - 1 := by
      have hlim_R : Tendsto (fun u => Rfun u) (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.log 4 - 1)) := by
        -- `I(u) + log u = ∫_u^1 (√(1-x)√(1-u²/x) - 1)/x dx`
        have hIu : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
            Iint u + Real.log u =
              ∫ x in Set.Ioo (0 : ℝ) 1,
                (Set.Ioo u 1).indicator (fun x => (Real.sqrt (1 - x) * Real.sqrt (1 - u ^ 2 / x) - 1) / x) x := by
          intro u hu
          rw [Iint_eq_subst hu.1 hu.2]
          have hlog : Real.log u = -∫ x in Set.Ioo u 1, (1 : ℝ) / x := by
            rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hu.2.le]
            have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
              (f := Real.log)
              (f' := fun x => (1 : ℝ) / x)
              (fun x hx => by
                rw [Set.uIcc_of_le hu.2.le] at hx
                simpa only [one_div] using Real.hasDerivAt_log (lt_of_lt_of_le hu.1 hx.1).ne')
              ((continuousOn_const.div continuousOn_id fun x (hx : x ∈ Set.uIcc u 1) => by
                rw [Set.uIcc_of_le hu.2.le] at hx
                exact (lt_of_lt_of_le hu.1 hx.1).ne').intervalIntegrable)
            rw [hftc, Real.log_one]; ring
          have hsub_eq : ∫ x in Set.Ioo (0 : ℝ) 1,
              (Set.Ioo u 1).indicator (fun x => (Real.sqrt (1 - x) * Real.sqrt (1 - u ^ 2 / x) - 1) / x) x =
              ∫ x in Set.Ioo u 1, (Real.sqrt (1 - x) * Real.sqrt (1 - u ^ 2 / x) - 1) / x := by
            rw [setIntegral_indicator measurableSet_Ioo,
              Set.inter_eq_self_of_subset_right (Set.Ioo_subset_Ioo_left hu.1.le)]
          rw [hsub_eq, hlog, ← sub_eq_add_neg]
          have h1 : IntegrableOn (fun x => Real.sqrt (1 - x) * Real.sqrt (1 - u ^ 2 / x) / x) (Set.Ioo u 1) volume :=
            (((Real.continuous_sqrt.comp_continuousOn (continuousOn_const.sub continuousOn_id)).mul
              (Real.continuous_sqrt.comp_continuousOn (continuousOn_const.sub
                (continuousOn_const.div continuousOn_id fun x (hx : x ∈ Set.Icc u 1) =>
                  (lt_of_lt_of_le hu.1 hx.1).ne')))).div
              continuousOn_id fun x (hx : x ∈ Set.Icc u 1) => (lt_of_lt_of_le hu.1 hx.1).ne').integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
          have h2 : IntegrableOn (fun x : ℝ => 1 / x) (Set.Ioo u 1) volume :=
            (continuousOn_const.div continuousOn_id fun x (hx : x ∈ Set.Icc u 1) =>
              (lt_of_lt_of_le hu.1 hx.1).ne').integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
          rw [← integral_sub h1 h2]
          exact setIntegral_congr_fun measurableSet_Ioo fun x _ => by ring
        have hdom : ∀ u ∈ Set.Ioo (0 : ℝ) 1, ∀ x ∈ Set.Ioo (0 : ℝ) 1,
            |(Set.Ioo u 1).indicator (fun x => (Real.sqrt (1 - x) * Real.sqrt (1 - u ^ 2 / x) - 1) / x) x| ≤ 2 := by
          intro u hu x hx
          by_cases hxu : x ∈ Set.Ioo u 1
          · rw [Set.indicator_of_mem hxu]
            have hnn1 : 0 ≤ Real.sqrt (1 - x) * Real.sqrt (1 - u ^ 2 / x) := by positivity
            have hle1 : Real.sqrt (1 - x) * Real.sqrt (1 - u ^ 2 / x) ≤ 1 := by
              have ha : Real.sqrt (1 - x) ≤ 1 := by simpa using Real.sqrt_le_sqrt (by linarith [hx.1] : 1 - x ≤ 1)
              have hb : Real.sqrt (1 - u ^ 2 / x) ≤ 1 := by
                simpa using Real.sqrt_le_sqrt (by linarith [div_pos (sq_pos_of_pos hu.1) hx.1] : 1 - u ^ 2 / x ≤ 1)
              exact (mul_le_of_le_one_right (Real.sqrt_nonneg _) hb).trans ha
            have hge : 1 - 2 * x ≤ Real.sqrt (1 - x) * Real.sqrt (1 - u ^ 2 / x) := by
              have h1x : 1 - x ≤ Real.sqrt (1 - x) := by
                have h := mul_le_mul_of_nonneg_left (show 1 - x ≤ 1 by linarith [hx.1]) (sub_nonneg.mpr hx.2.le)
                exact Real.le_sqrt_of_sq_le (by nlinarith)
              have h1u : 1 - x ≤ Real.sqrt (1 - u ^ 2 / x) := by
                have : u ^ 2 / x ≤ x := by rw [div_le_iff₀ hx.1]; nlinarith [hxu.1, hu.1]
                exact Real.le_sqrt_of_sq_le (by nlinarith [hx.1, hx.2])
              nlinarith [hx.1, hx.2]
            rw [abs_div, abs_of_pos hx.1, abs_of_nonpos (by linarith), div_le_iff₀ hx.1]; linarith
          · simp [Set.indicator_of_notMem hxu]
        have hpt_lim : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
            Tendsto (fun u : ℝ => (Set.Ioo u 1).indicator
              (fun y => (Real.sqrt (1 - y) * Real.sqrt (1 - u ^ 2 / y) - 1) / y) x)
              (nhdsWithin 0 (Set.Ioi 0)) (nhds ((Real.sqrt (1 - x) - 1) / x)) := by
          intro x hx
          have h1 : Tendsto (fun u : ℝ => (Real.sqrt (1 - x) * Real.sqrt (1 - u ^ 2 / x) - 1) / x)
              (nhdsWithin 0 (Set.Ioi 0)) (nhds ((Real.sqrt (1 - x) - 1) / x)) := by
            have hu2 : Tendsto (fun u : ℝ => 1 - u ^ 2 / x) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
              have hc : Continuous (fun u : ℝ => 1 - u ^ 2 / x) := by fun_prop
              simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
            have hsq := (Real.continuous_sqrt.tendsto 1).comp hu2
            simpa using (((hsq.const_mul (Real.sqrt (1 - x))).sub_const 1).div_const x)
          refine h1.congr' ?_
          filter_upwards [Ioo_mem_nhdsGT hx.1] with u hu
          rw [Set.indicator_of_mem (show x ∈ Set.Ioo u 1 from ⟨hu.2, hx.2⟩)]
        have hlim_int : Tendsto (fun u => Iint u + Real.log u) (nhdsWithin 0 (Set.Ioi 0))
            (nhds (∫ x in Set.Ioo (0 : ℝ) 1, (Real.sqrt (1 - x) - 1) / x)) := by
          refine (tendsto_integral_filter_of_dominated_convergence
            (F := fun u x => (Set.Ioo u 1).indicator
              (fun y => (Real.sqrt (1 - y) * Real.sqrt (1 - u ^ 2 / y) - 1) / y) x)
            (fun _ => (2 : ℝ)) ?_ ?_
            (integrableOn_const (hs := measure_Ioo_lt_top.ne)) ?_).congr' ?_
          · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with u hu
            have hc : ContinuousOn (fun x => (Real.sqrt (1 - x) * Real.sqrt (1 - u ^ 2 / x) - 1) / x) (Set.Ioo u 1) :=
              (((Real.continuous_sqrt.comp_continuousOn (continuousOn_const.sub continuousOn_id)).mul
                (Real.continuous_sqrt.comp_continuousOn (continuousOn_const.sub
                  (continuousOn_const.div continuousOn_id fun x (hx : x ∈ Set.Ioo u 1) =>
                    (lt_trans hu.1 hx.1).ne')))).sub
                continuousOn_const).div continuousOn_id fun x (hx : x ∈ Set.Ioo u 1) =>
                  (lt_trans hu.1 hx.1).ne'
            exact (aestronglyMeasurable_indicator_iff (μ := volume.restrict (Set.Ioo 0 1))
              measurableSet_Ioo).mpr (by
                rw [Measure.restrict_restrict measurableSet_Ioo,
                  Set.inter_eq_self_of_subset_left (Set.Ioo_subset_Ioo_left hu.1.le)]
                exact hc.aestronglyMeasurable measurableSet_Ioo)
          · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with u hu
            filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
            simpa [Real.norm_eq_abs] using hdom u hu x hx
          · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
            exact hpt_lim x hx
          · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with u hu
            exact (hIu u hu).symm
        have heval : ∫ x in Set.Ioo (0 : ℝ) 1, (Real.sqrt (1 - x) - 1) / x = Real.log 4 - 2 := by
          have himg : (fun t : ℝ => 1 - t ^ 2) '' Set.Ioo (0 : ℝ) 1 = Set.Ioo 0 1 := by
            ext x; constructor
            · rintro ⟨t, ht, rfl⟩
              have ht2 : t ^ 2 < 1 := by nlinarith [ht.1, ht.2]
              have ht0 : 0 < t ^ 2 := sq_pos_of_pos ht.1
              dsimp only; exact ⟨by linarith, by linarith⟩
            · intro hx; exact ⟨Real.sqrt (1 - x),
                ⟨Real.sqrt_pos.mpr (by linarith [hx.2]), by
                  have : 1 - x < 1 := by linarith [hx.1]
                  simpa using Real.sqrt_lt_sqrt (by linarith [hx.2]) this⟩,
                by dsimp only; rw [Real.sq_sqrt (by linarith [hx.2])]; ring⟩
          have hinj : Set.InjOn (fun t : ℝ => 1 - t ^ 2) (Set.Ioo (0 : ℝ) 1) := by
            intro x hx y hy h; dsimp only at h; nlinarith [hx.1, hy.1]
          have hd : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
              HasDerivWithinAt (fun s : ℝ => 1 - s ^ 2) (-2 * t) (Set.Ioo 0 1) t :=
            fun t _ => (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_pow 2 t)).congr_deriv
              (by push_cast; ring)).hasDerivWithinAt
          rw [← himg, MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hd hinj]
          have hcongr : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
              |-2 * t| • ((Real.sqrt (1 - (1 - t ^ 2)) - 1) / (1 - t ^ 2)) = -2 + 2 / (1 + t) := by
            intro t ht
            rw [smul_eq_mul, abs_of_neg (by linarith [ht.1]),
              show 1 - (1 - t ^ 2) = t ^ 2 by ring, Real.sqrt_sq ht.1.le]
            have h1 : 1 - t ≠ 0 := by linarith [ht.2]
            have h2 : 1 + t ≠ 0 := by linarith [ht.1]
            have h3 : 1 - t ^ 2 ≠ 0 := (sub_pos.mpr (by nlinarith [ht.1, ht.2] : t ^ 2 < 1)).ne'
            field_simp [h1, h2, h3]; ring
          rw [setIntegral_congr_fun measurableSet_Ioo hcongr,
            setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
          have hanti : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
              HasDerivAt (fun s => -2 * s + 2 * Real.log (1 + s)) (-2 + 2 / (1 + t)) t := by
            intro t ht; rw [Set.uIcc_of_le zero_le_one] at ht
            have h1 : HasDerivAt (fun s : ℝ => -2 * s) (-2) t :=
              ((hasDerivAt_id t).const_mul (-2)).congr_deriv (by ring)
            have h2 : HasDerivAt (fun s : ℝ => 2 * Real.log (1 + s)) (2 / (1 + t)) t := by
              have hlin : HasDerivAt (fun s : ℝ => 1 + s) 1 t :=
                ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)).congr_deriv (by ring)
              have hl := (Real.hasDerivAt_log (by linarith [ht.1] : 1 + t ≠ 0)).comp t hlin
              exact (hl.const_mul 2).congr_deriv (by field_simp [(by linarith [ht.1] : 1 + t ≠ 0)])
            exact h1.add h2
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hanti
            ((continuousOn_const.add (continuousOn_const.div (continuousOn_const.add continuousOn_id)
              fun t (ht : t ∈ Set.uIcc 0 1) => by
                rw [Set.uIcc_of_le zero_le_one] at ht
                change 1 + t ≠ 0; linarith [ht.1])).intervalIntegrable)]
          have hlog4 : 2 * Real.log 2 = Real.log 4 := by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
          norm_num [Real.log_one]; linarith [hlog4]
        rw [heval] at hlim_int
        have h1m : Tendsto (fun u : ℝ => 1 - u) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
          have hc : Continuous (fun u : ℝ => 1 - u) := by fun_prop
          have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
          simpa using this
        have hsum_lim : Tendsto (fun u : ℝ => (Iint u + Real.log u) + (1 - u))
            (nhdsWithin 0 (Set.Ioi 0)) (nhds ((Real.log 4 - 2) + 1)) := hlim_int.add h1m
        rw [show (Real.log 4 - 2) + 1 = Real.log 4 - 1 by ring] at hsum_lim
        exact hsum_lim.congr fun u => by unfold Rfun; ring
      -- Connect `Rfun (1 - s)` for `s ∈ (0, 1)` to `∫_0^s t ∫ Dker t dt` and take `s → 1⁻`!
      have hseq : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
          Rfun (1 - s) = ∫ r in (0 : ℝ)..s, r * ∫ t in Set.Ioo (0 : ℝ) 1, Dker r t := by
        intro s hs
        let f (r : ℝ) : ℝ := r * ∫ t in Set.Ioo (0 : ℝ) 1, Dker r t
        have hD_c : ContinuousOn f (Set.Icc 0 s) :=
          continuousOn_id.mul (continuousOn_integral_Dker fun r hr => ⟨hr.1, hr.2.trans hs.2.le⟩)
        have hg_c : ContinuousOn (fun r => Rfun (1 - r)) (Set.Icc 0 s) := by
          intro r hr
          by_cases hr0 : r = 0
          · subst hr0
            rw [ContinuousWithinAt, sub_zero, show Rfun 1 = 0 by unfold Rfun Iint; simp]
            exact Rfun_tendsto_zero hs.2
          · have hr_pos : 0 < r := lt_of_le_of_ne hr.1 (Ne.symm hr0)
            have h1 := hasDerivAt_Rfun (by linarith [hr.2, hs.2] : 0 < 1 - r) (by linarith)
            have h2 : HasDerivAt (fun u : ℝ => 1 - u) (-1) r :=
              ((hasDerivAt_id r).const_sub 1).congr_deriv (by ring)
            exact (h1.comp r h2).continuousAt.continuousWithinAt
        have hg_d : ∀ r ∈ Set.Ioo 0 s, HasDerivAt (fun u => Rfun (1 - u)) (f r) r := fun r hr => by
          have h1 := hasDerivAt_Rfun (by linarith [hr.2, hs.2] : 0 < 1 - r) (by linarith [hr.1])
          have h2 : HasDerivAt (fun u : ℝ => 1 - u) (-1) r :=
            ((hasDerivAt_id r).const_sub 1).congr_deriv (by ring)
          exact (h1.comp r h2).congr_deriv (by dsimp only [f]; ring)
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1.le hg_c hg_d
          (hD_c.intervalIntegrable_of_Icc hs.1.le)
        rw [show Rfun (1 - 0) = 0 by unfold Rfun Iint; simp, sub_zero] at hftc
        exact hftc.symm
      have hL : Tendsto (fun s : ℝ => Rfun (1 - s)) (nhdsWithin 1 (Set.Ioo 0 1)) (nhds (Real.log 4 - 1)) := by
        refine hlim_R.comp ?_
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (by
            have hc : Continuous (fun s : ℝ => 1 - s) := by fun_prop
            simpa using (hc.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Set.Ioo 0 1))) ?_
        filter_upwards [self_mem_nhdsWithin] with s hs; exact sub_pos.mpr hs.2
      have hR : Tendsto (fun s : ℝ => ∫ r in (0 : ℝ)..s, r * ∫ t in Set.Ioo (0 : ℝ) 1, Dker r t)
          (nhdsWithin 1 (Set.Ioo 0 1))
          (nhds (∫ r in (0 : ℝ)..(1 : ℝ), r * ∫ t in Set.Ioo (0 : ℝ) 1, Dker r t)) := by
        have hD_c_all : ContinuousOn (fun r : ℝ => r * ∫ t in Set.Ioo (0 : ℝ) 1, Dker r t) (Set.Icc 0 1) :=
          continuousOn_id.mul (continuousOn_integral_Dker fun _ hr => hr)
        have hD_int_all : IntegrableOn (fun r : ℝ => r * ∫ t in Set.Ioo (0 : ℝ) 1, Dker r t) (Set.uIcc 0 1) volume := by
          rw [Set.uIcc_of_le zero_le_one]; exact hD_c_all.integrableOn_Icc
        have hc_prim := intervalIntegral.continuousOn_primitive_interval (a := (0 : ℝ)) (b := 1) hD_int_all
        have hprim_at := (hc_prim 1 (by rw [Set.uIcc_of_le zero_le_one]; exact ⟨zero_le_one, le_rfl⟩)).tendsto
        rw [Set.uIcc_of_le zero_le_one] at hprim_at
        exact hprim_at.mono_left (nhdsWithin_mono 1 fun s (hs : s ∈ Set.Ioo (0 : ℝ) 1) => ⟨hs.1.le, hs.2.le⟩)
      haveI : (nhdsWithin (1 : ℝ) (Set.Ioo 0 1)).NeBot :=
        mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]; norm_num)
      exact tendsto_nhds_unique (hR.congr' (by
        filter_upwards [self_mem_nhdsWithin] with s hs; exact (hseq s hs).symm)) hL
    -- Now use `R(w) / l² = ∫_0^1 p (∫_0^1 D(p l, t) dt) dp` and `D(p l, t) ≤ (1 - l) D(0, t) + l D(p, t)`!
    have hD_chord_p : ∀ p ∈ Set.Ioo (0 : ℝ) 1, ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        Dker (p * l) t ≤ (1 - l) * Dker 0 t + l * Dker p t := by
      intro p hp t ht
      have hlin : p * l = (1 - l) * 0 + l * p := by ring
      have hc : ∀ (x y α : ℝ), 0 < x → 0 < y → 0 ≤ α → α ≤ 1 →
          (α * x + (1 - α) * y) ^ (-(1 / 2 : ℝ)) ≤
            α * x ^ (-(1 / 2 : ℝ)) + (1 - α) * y ^ (-(1 / 2 : ℝ)) := fun x y α hx hy hα0 hα1 => by
        have hcv : ConvexOn ℝ (Set.Ioi 0) (fun s : ℝ => s ^ (-(1 / 2 : ℝ))) := by
          refine convexOn_of_deriv2_nonneg (convex_Ioi 0)
            (continuousOn_id.rpow_const fun r hr => Or.inl (ne_of_gt hr)) ?_ ?_ ?_
          · intro r hr
            exact (Real.differentiableAt_rpow_const_of_ne (-(1 / 2 : ℝ)) (interior_subset hr).ne').differentiableWithinAt
          · intro r hr
            have hr' : 0 < r := interior_subset hr
            have heq : deriv (fun s : ℝ => s ^ (-(1 / 2 : ℝ))) =ᶠ[nhds r] fun s => -(1 / 2 : ℝ) * s ^ (-(3 / 2 : ℝ)) := by
              filter_upwards [Ioi_mem_nhds hr'] with s hs
              rw [(Real.hasDerivAt_rpow_const (p := -(1 / 2 : ℝ)) (Or.inl hs.ne')).deriv]; norm_num
            exact (((Real.hasDerivAt_rpow_const (p := -(3 / 2 : ℝ)) (Or.inl hr'.ne')).const_mul (-(1 / 2 : ℝ))).congr_of_eventuallyEq heq).differentiableAt.differentiableWithinAt
          · intro r hr
            have hr' : 0 < r := interior_subset hr
            have heq : deriv (fun s : ℝ => s ^ (-(1 / 2 : ℝ))) =ᶠ[nhds r] fun s => -(1 / 2 : ℝ) * s ^ (-(3 / 2 : ℝ)) := by
              filter_upwards [Ioi_mem_nhds hr'] with s hs
              rw [(Real.hasDerivAt_rpow_const (p := -(1 / 2 : ℝ)) (Or.inl hs.ne')).deriv]; norm_num
            change 0 ≤ deriv (deriv (fun s : ℝ => s ^ (-(1 / 2 : ℝ)))) r
            rw [heq.deriv_eq, ((Real.hasDerivAt_rpow_const (p := -(3 / 2 : ℝ)) (Or.inl hr'.ne')).const_mul (-(1 / 2 : ℝ))).deriv]
            rw [show -(3 / 2 : ℝ) - 1 = -(5 / 2 : ℝ) by norm_num]
            have hnn : 0 ≤ (-(1 / 2 : ℝ)) * (-(3 / 2 : ℝ)) := by norm_num
            have hpow : 0 ≤ r ^ (-(5 / 2 : ℝ)) := Real.rpow_nonneg hr'.le _
            rw [← mul_assoc]; exact mul_nonneg hnn hpow
        simpa [smul_eq_mul] using hcv.2 hx hy hα0 (sub_nonneg.mpr hα1) (by ring)
      let f (s : ℝ) : ℝ := (1 - s * (1 - t)) ^ (-(1 / 2 : ℝ))
      let g (s : ℝ) : ℝ := (1 + (1 - s) * (1 - t)) ^ (-(1 / 2 : ℝ))
      have h1t : 0 < 1 - t := sub_pos.mpr ht.2
      have h1t_le : 1 - t ≤ 1 := by linarith [ht.1]
      have hf0 : 0 < 1 - 0 * (1 - t) := by linarith
      have hfp : 0 < 1 - p * (1 - t) := by
        have : p * (1 - t) < 1 * 1 := mul_lt_mul hp.2 h1t_le h1t zero_le_one
        linarith
      have hg0 : 0 < 1 + (1 - 0) * (1 - t) := by linarith
      have hgp : 0 < 1 + (1 - p) * (1 - t) := by
        have hnn : 0 ≤ (1 - p) * (1 - t) := mul_nonneg (sub_nonneg.mpr hp.2.le) h1t.le
        linarith
      have hf_le : f (p * l) ≤ (1 - l) * f 0 + l * f p := by
        dsimp only [f]; rw [show 1 - p * l * (1 - t) = (1 - l) * (1 - 0 * (1 - t)) + l * (1 - p * (1 - t)) by ring]
        simpa [sub_sub_cancel] using hc _ _ (1 - l) hf0 hfp (by linarith) (by linarith)
      have hg_le : g (p * l) ≤ (1 - l) * g 0 + l * g p := by
        dsimp only [g]; rw [show 1 + (1 - p * l) * (1 - t) = (1 - l) * (1 + (1 - 0) * (1 - t)) + l * (1 + (1 - p) * (1 - t)) by ring]
        simpa [sub_sub_cancel] using hc _ _ (1 - l) hg0 hgp (by linarith) (by linarith)
      have hf_inc : f 0 ≤ f p := Real.rpow_le_rpow_of_nonpos hfp (by nlinarith [hp.1]) (by norm_num)
      have hg_inc : g 0 ≤ g p := Real.rpow_le_rpow_of_nonpos hgp (by nlinarith [hp.1]) (by norm_num)
      have hfg : f (p * l) * g (p * l) ≤ (1 - l) * (f 0 * g 0) + l * (f p * g p) := by
        have hm := mul_le_mul hf_le hg_le (Real.rpow_nonneg (by nlinarith [hp.2, hl0, hl1]) _)
          (add_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg hf0.le _))
            (mul_nonneg hl0.le (Real.rpow_nonneg hfp.le _)))
        have hgap : ((1 - l) * f 0 + l * f p) * ((1 - l) * g 0 + l * g p) =
            (1 - l) * (f 0 * g 0) + l * (f p * g p) - l * (1 - l) * (f p - f 0) * (g p - g 0) := by ring
        have hnn : 0 ≤ l * (1 - l) * (f p - f 0) * (g p - g 0) :=
          mul_nonneg (mul_nonneg (mul_nonneg hl0.le (by linarith)) (sub_nonneg.mpr hf_inc))
            (sub_nonneg.mpr hg_inc)
        linarith
      have hDeq : ∀ s ∈ Set.Icc (0 : ℝ) 1, Dker s t = Real.sqrt t * (f s * g s) := by
        intro s hs
        have hA : 0 < 1 - s * (1 - t) := by
          have : s * (1 - t) ≤ 1 * (1 - t) := mul_le_mul_of_nonneg_right hs.2 h1t.le
          linarith [ht.1]
        have hB : 0 < 1 + (1 - s) * (1 - t) := by
          have : 0 ≤ (1 - s) * (1 - t) := mul_nonneg (sub_nonneg.mpr hs.2) h1t.le
          linarith
        unfold Dker; dsimp only [f, g]
        rw [Real.sqrt_mul hA.le, Real.rpow_neg hA.le, Real.rpow_neg hB.le,
          ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]; ring
      rw [hDeq (p * l) ⟨mul_nonneg hp.1.le hl0.le, (mul_le_of_le_one_right hp.1.le hl1.le).trans hp.2.le⟩,
        hDeq 0 ⟨le_rfl, zero_le_one⟩, hDeq p ⟨hp.1.le, hp.2.le⟩]
      have := mul_le_mul_of_nonneg_left hfg (Real.sqrt_nonneg t)
      linarith
    have hcov_l : Rfun w = l ^ 2 * ∫ p in Set.Ioo (0 : ℝ) 1, p * ∫ t in Set.Ioo (0 : ℝ) 1, Dker (p * l) t := by
      rw [hR_int]
      have hsub := intervalIntegral.integral_comp_mul_right (fun s => s * ∫ t in Set.Ioo (0 : ℝ) 1, Dker s t)
        hl0.ne' (a := (0 : ℝ)) (b := 1)
      simp only [zero_mul, one_mul, smul_eq_mul] at hsub
      calc ∫ s in (0 : ℝ)..l, s * ∫ t in Set.Ioo (0 : ℝ) 1, Dker s t
          = l * (l⁻¹ * ∫ s in (0 : ℝ)..l, s * ∫ t in Set.Ioo (0 : ℝ) 1, Dker s t) := by
            field_simp [hl0.ne']
        _ = l * ∫ p in (0 : ℝ)..(1 : ℝ), (p * l) * ∫ t in Set.Ioo (0 : ℝ) 1, Dker (p * l) t := by
            rw [hsub]
        _ = l * ∫ p in Set.Ioo (0 : ℝ) 1, (p * l) * ∫ t in Set.Ioo (0 : ℝ) 1, Dker (p * l) t := by
            rw [intervalIntegral.integral_of_le zero_le_one, setIntegral_congr_set Ioo_ae_eq_Ioc]
        _ = l ^ 2 * ∫ p in Set.Ioo (0 : ℝ) 1, p * ∫ t in Set.Ioo (0 : ℝ) 1, Dker (p * l) t := by
            have heq : ∫ p in Set.Ioo (0 : ℝ) 1, (p * l) * ∫ t in Set.Ioo (0 : ℝ) 1, Dker (p * l) t =
                l * ∫ p in Set.Ioo (0 : ℝ) 1, p * ∫ t in Set.Ioo (0 : ℝ) 1, Dker (p * l) t := by
              rw [← integral_const_mul]
              exact setIntegral_congr_fun measurableSet_Ioo fun _ _ => by ring
            rw [heq]; ring
    have hR1_eq : ∫ p in Set.Ioo (0 : ℝ) 1, p * ∫ t in Set.Ioo (0 : ℝ) 1, Dker p t = Real.log 4 - 1 := by
      rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
      exact hR_one
    have hDp_int : ∀ s ∈ Set.Icc (0 : ℝ) 1, IntegrableOn (Dker s) (Set.Ioo 0 1) volume :=
      fun _ hs => Dker_integrableOn hs.1 hs.2
    have hinner_le : ∀ p ∈ Set.Ioo (0 : ℝ) 1,
        ∫ t in Set.Ioo (0 : ℝ) 1, Dker (p * l) t ≤
          (1 - l) * (Real.pi / 2 - 1) + l * ∫ t in Set.Ioo (0 : ℝ) 1, Dker p t := by
      intro p hp
      calc ∫ t in Set.Ioo (0 : ℝ) 1, Dker (p * l) t
          ≤ ∫ t in Set.Ioo (0 : ℝ) 1, ((1 - l) * Dker 0 t + l * Dker p t) :=
            setIntegral_mono_on (hDp_int (p * l) ⟨by nlinarith [hp.1], by nlinarith [hp.2]⟩)
              (((hDp_int 0 ⟨le_rfl, zero_le_one⟩).const_mul _).add ((hDp_int p ⟨hp.1.le, hp.2.le⟩).const_mul _))
              measurableSet_Ioo (hD_chord_p p hp)
        _ = (1 - l) * (Real.pi / 2 - 1) + l * ∫ t in Set.Ioo (0 : ℝ) 1, Dker p t := by
            rw [integral_add ((hDp_int 0 ⟨le_rfl, zero_le_one⟩).const_mul _)
                ((hDp_int p ⟨hp.1.le, hp.2.le⟩).const_mul _),
              integral_const_mul, integral_const_mul, integral_Dker_zero]
    have hp_int : ∀ c : ℝ, 0 ≤ c → c ≤ 1 →
        IntegrableOn (fun p : ℝ => p * ∫ t in Set.Ioo (0 : ℝ) 1, Dker (p * c) t)
        (Set.Ioo 0 1) volume := fun c hc0 hc1 => by
      have hcont : ContinuousOn (fun p : ℝ => p * ∫ t in Set.Ioo (0 : ℝ) 1, Dker (p * c) t) (Set.Icc 0 1) :=
        continuousOn_id.mul ((continuousOn_integral_Dker (s := Set.Icc 0 1) fun _ hr => hr).comp
          (continuousOn_id.mul continuousOn_const)
          fun p (hp : p ∈ Set.Icc 0 1) => ⟨mul_nonneg hp.1 hc0, (mul_le_of_le_one_right hp.1 hc1).trans hp.2⟩)
      exact hcont.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
    have hR_div : Rfun w / l ^ 2 ≤ (1 - l) * (Real.pi / 4 - 1 / 2) + l * (Real.log 4 - 1) := by
      rw [hcov_l, mul_div_cancel_left₀ _ (pow_ne_zero 2 hl0.ne')]
      have h1i : IntegrableOn (fun p : ℝ => p * ((1 - l) * (Real.pi / 2 - 1))) (Set.Ioo 0 1) volume :=
        (continuous_id.mul continuous_const).continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
      have h2i : IntegrableOn (fun p : ℝ => l * (p * ∫ t in Set.Ioo (0 : ℝ) 1, Dker p t)) (Set.Ioo 0 1) volume := by
        have h1 := hp_int 1 zero_le_one le_rfl
        simp only [mul_one] at h1
        exact h1.const_mul l
      calc ∫ p in Set.Ioo (0 : ℝ) 1, p * ∫ t in Set.Ioo (0 : ℝ) 1, Dker (p * l) t
          ≤ ∫ p in Set.Ioo (0 : ℝ) 1,
              (p * ((1 - l) * (Real.pi / 2 - 1)) + l * (p * ∫ t in Set.Ioo (0 : ℝ) 1, Dker p t)) :=
            setIntegral_mono_on (hp_int l hl0.le hl1.le) (h1i.add h2i) measurableSet_Ioo fun p hp => by
              have := hinner_le p hp; nlinarith [hp.1]
        _ = (1 - l) * (Real.pi / 2 - 1) * (∫ p in Set.Ioo (0 : ℝ) 1, p) +
              l * ∫ p in Set.Ioo (0 : ℝ) 1, p * ∫ t in Set.Ioo (0 : ℝ) 1, Dker p t := by
            rw [integral_add h1i h2i, integral_const_mul, integral_mul_const, mul_comm (∫ p in Set.Ioo (0 : ℝ) 1, p)]
        _ = (1 - l) * (Real.pi / 4 - 1 / 2) + l * (Real.log 4 - 1) := by
            rw [hR1_eq, setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
            have hd : ∀ t : ℝ, HasDerivAt (fun s => s ^ 2 / 2) t t := fun t =>
              ((hasDerivAt_pow 2 t).div_const 2).congr_deriv (by push_cast; ring)
            rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
              (continuous_id.intervalIntegrable _ _)]
            ring
    have hmul := mul_le_mul_of_nonneg_right hR_div (sq_nonneg l)
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 hl0.ne')] at hmul
    linarith
  -- Step 4: combine with `Uint_div_sq_le`!
  have hU := Uint_div_sq_le hw0 hw_lt
  have hI : Iint w = (-Real.log w - l) + Rfun w := by unfold Rfun; ring
  have hc_nn : 0 ≤ cC := by unfold cC; norm_num
  have hwc_nn : 0 ≤ omegaC ^ 2 - cC := by unfold omegaC cC; norm_num
  unfold b3C b2C
  rw [hI] at hU
  have h1 := mul_le_mul_of_nonneg_left hR_le hc_nn
  have h2 := mul_le_mul_of_nonneg_left hH_le hwc_nn
  linarith

/-! ### Lemma `lem:t` (mixed integral) -/

/-- The sequence `p_0 = 1`, `p_{n+1} = (2n+1) p_n / (2n+2)`. -/
noncomputable def pSeq : ℕ → ℝ
  | 0 => 1
  | n + 1 => ((2 * n + 1 : ℝ) / (2 * n + 2 : ℝ)) * pSeq n

/-- The sequence `c_0 = 1`, `c_{n+1} = p_{n+1} - p_n`. -/
noncomputable def cSeq : ℕ → ℝ
  | 0 => 1
  | n + 1 => pSeq (n + 1) - pSeq n

theorem pSeq_pos : ∀ n : ℕ, 0 < pSeq n
  | 0 => by simp [pSeq]
  | n + 1 => mul_pos (by positivity) (pSeq_pos n)

theorem pSeq_sq_le : ∀ n : ℕ, pSeq n ^ 2 ≤ 1 / ((n : ℝ) + 1)
  | 0 => by simp [pSeq]
  | n + 1 => by
    have ih := pSeq_sq_le n
    unfold pSeq
    have hstep : ((2 * (n : ℝ) + 1) / (2 * (n : ℝ) + 2)) ^ 2 * (1 / ((n : ℝ) + 1)) ≤
        1 / (((n + 1 : ℕ) : ℝ) + 1) := by
      push_cast
      rw [div_pow, div_mul_div_comm, mul_one, div_le_div_iff₀ (by positivity) (by positivity)]
      have hpoly : (2 * (n : ℝ) + 2) ^ 2 * ((n : ℝ) + 1) - (2 * (n : ℝ) + 1) ^ 2 * ((n : ℝ) + 1 + 1) =
          3 * (n : ℝ) + 2 := by ring
      linarith [hpoly, Nat.cast_nonneg (α := ℝ) n]
    calc (((2 * (n : ℝ) + 1) / (2 * (n : ℝ) + 2)) * pSeq n) ^ 2
        = ((2 * (n : ℝ) + 1) / (2 * (n : ℝ) + 2)) ^ 2 * pSeq n ^ 2 := mul_pow _ _ _
      _ ≤ ((2 * (n : ℝ) + 1) / (2 * (n : ℝ) + 2)) ^ 2 * (1 / ((n : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left ih (sq_nonneg _)
      _ ≤ 1 / (((n + 1 : ℕ) : ℝ) + 1) := hstep

theorem cSeq_neg_of_pos : ∀ n : ℕ, cSeq (n + 1) < 0 := fun n => by
  have hp : pSeq (n + 1) = (2 * (n : ℝ) + 1) / (2 * (n : ℝ) + 2) * pSeq n := rfl
  have hlt : (2 * (n : ℝ) + 1) / (2 * (n : ℝ) + 2) < 1 := by
    rw [div_lt_one (by positivity)]; linarith
  change pSeq (n + 1) - pSeq n < 0
  rw [hp]; nlinarith [pSeq_pos n]

theorem cSeq_recurrence : ∀ n : ℕ, 2 * ((n : ℝ) + 1) * cSeq (n + 1) = (2 * (n : ℝ) - 1) * cSeq n
  | 0 => by simp [cSeq, pSeq]; norm_num
  | n + 1 => by
    have hp : ∀ k : ℕ, pSeq (k + 1) = (2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2) * pSeq k := fun _ => rfl
    have hc1 : cSeq (n + 1) = -(1 / (2 * (n : ℝ) + 2)) * pSeq n := by
      change pSeq (n + 1) - pSeq n = _; rw [hp n]
      field_simp [(by positivity : 2 * (n : ℝ) + 2 ≠ 0)]; ring
    have hc2 : cSeq (n + 2) = -(1 / (2 * (n : ℝ) + 4)) * pSeq (n + 1) := by
      change pSeq (n + 2) - pSeq (n + 1) = _
      have := hp (n + 1); push_cast at this; rw [this]
      field_simp [(by positivity : 2 * (n : ℝ) + 4 ≠ 0)]; ring
    rw [hc2, hc1, hp n]
    push_cast
    field_simp [(by positivity : 2 * (n : ℝ) + 2 ≠ 0), (by positivity : 2 * (n : ℝ) + 4 ≠ 0)]
    ring

theorem cSeq_coeff_pos_in : ∀ n : ℕ, 0 < cSeq n * (cSeq n + cSeq (n + 1) / 2)
  | 0 => by simp [cSeq, pSeq]; norm_num
  | n + 1 => by
    have hneg := cSeq_neg_of_pos n
    have hneg' := cSeq_neg_of_pos (n + 1)
    exact mul_pos_of_neg_of_neg hneg (by linarith)

theorem cSeq_coeff_pos_out : ∀ n : ℕ, 0 < cSeq (n + 2) * (cSeq (n + 2) + cSeq (n + 1) / 2) :=
  fun n => mul_pos_of_neg_of_neg (cSeq_neg_of_pos (n + 1)) (by linarith [cSeq_neg_of_pos n, cSeq_neg_of_pos (n + 1)])

theorem cSeq_summable_abs : Summable (fun n : ℕ => |cSeq n|) := by
  have htel : ∀ N : ℕ, ∑ n ∈ Finset.range (N + 1), |cSeq n| = 2 - pSeq N := by
    intro N; induction N with
    | zero => simp [cSeq, pSeq]; norm_num
    | succ N ih =>
      rw [Finset.sum_range_succ, ih, abs_of_neg (cSeq_neg_of_pos N)]
      change 2 - pSeq N + -(pSeq (N + 1) - pSeq N) = 2 - pSeq (N + 1); ring
  refine summable_of_sum_range_le (c := 2) (fun n => abs_nonneg _) fun N => ?_
  cases N with
  | zero => simp
  | succ N => rw [htel N]; linarith [pSeq_pos N]

theorem tsum_cSeq_mul_cSeq_add : ∀ k : ℕ,
    ∑' n : ℕ, cSeq n * cSeq (k - n) * (if n ≤ k then (1 : ℝ) else 0) =
      if k = 0 then 1 else if k = 1 then -1 else 0 := by
  -- Use `(1 - z) * C'(z) = -C(z) / 2`, so `D = C²` satisfies `(1 - z) D' = -D`.
  -- For `k = 0, 1`: direct evaluation; for `k ≥ 2`: induction using `cSeq_recurrence`.
  intro k
  let D (m : ℕ) : ℝ := ∑ n ∈ Finset.range (m + 1), cSeq n * cSeq (m - n)
  have heq : ∑' n : ℕ, cSeq n * cSeq (k - n) * (if n ≤ k then (1 : ℝ) else 0) = D k := by
    rw [tsum_eq_sum (s := Finset.range (k + 1))]
    · refine Finset.sum_congr rfl fun n hn => by
        rw [ite_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)), mul_one]
    · intro n hn
      have : ¬(n ≤ k) := by simpa [Finset.mem_range, Nat.lt_succ_iff] using hn
      simp [this]
  rw [heq]
  have hD_rec : ∀ m : ℕ, ((m : ℝ) + 1) * D (m + 1) = ((m : ℝ) - 1) * D m := by
    intro m
    -- Compare `2 * (m + 1) * D (m + 1)` using `n + (m + 1 - n) = m + 1` and `cSeq_recurrence`!
    have hsplit : ∀ n ∈ Finset.range (m + 2),
        2 * ((m : ℝ) + 1) * (cSeq n * cSeq (m + 1 - n)) =
          (2 * (n : ℝ) * cSeq n) * cSeq (m + 1 - n) +
          cSeq n * (2 * ((m + 1 - n : ℕ) : ℝ) * cSeq (m + 1 - n)) := by
      intro n hn
      have hle : n ≤ m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
      have : (n : ℝ) + ((m + 1 - n : ℕ) : ℝ) = (m : ℝ) + 1 := by exact_mod_cast Nat.add_sub_cancel' hle
      calc 2 * ((m : ℝ) + 1) * (cSeq n * cSeq (m + 1 - n))
          = 2 * ((n : ℝ) + ((m + 1 - n : ℕ) : ℝ)) * (cSeq n * cSeq (m + 1 - n)) := by rw [this]
        _ = _ := by ring
    have hsum1 : ∑ n ∈ Finset.range (m + 2), (2 * (n : ℝ) * cSeq n) * cSeq (m + 1 - n) =
        ∑ j ∈ Finset.range (m + 1), (2 * (j : ℝ) - 1) * cSeq j * cSeq (m - j) := by
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hsub : m + 1 - (j + 1) = m - j := by omega
      rw [hsub]; congr 1
      have hrec := cSeq_recurrence j
      push_cast; linarith [hrec]
    have hsum2 : ∑ n ∈ Finset.range (m + 2),
        cSeq n * (2 * ((m + 1 - n : ℕ) : ℝ) * cSeq (m + 1 - n)) =
        ∑ j ∈ Finset.range (m + 1), cSeq j * ((2 * ((m - j : ℕ) : ℝ) - 1) * cSeq (m - j)) := by
      rw [Finset.sum_range_succ]
      simp only [Nat.sub_self, Nat.cast_zero, mul_zero, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjle : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hsub : m + 1 - j = (m - j) + 1 := by omega
      rw [hsub]; congr 1
      have hrec := cSeq_recurrence (m - j)
      push_cast; linarith [hrec]
    have h2 : 2 * ((m : ℝ) + 1) * D (m + 1) = 2 * ((m : ℝ) - 1) * D m := by
      dsimp only [D]
      rw [Finset.mul_sum, Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, hsum1, hsum2,
        ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjle : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have : (j : ℝ) + ((m - j : ℕ) : ℝ) = (m : ℝ) := by exact_mod_cast Nat.add_sub_cancel' hjle
      linear_combination 2 * (cSeq j * cSeq (m - j)) * this
    linarith
  have hD0 : D 0 = 1 := by simp [D, cSeq]
  have hD1 : D 1 = -1 := by
    have := hD_rec 0; norm_num [hD0] at this; exact this
  have hD_ge2 : ∀ m : ℕ, D (m + 2) = 0 := by
    intro m; induction m with
    | zero => have := hD_rec 1; norm_num at this; exact this
    | succ m ih =>
      have h := hD_rec (m + 2); rw [ih, mul_zero] at h
      exact (mul_eq_zero.mp h).resolve_left (by positivity)
  match k with
  | 0 => simpa using hD0
  | 1 => simpa using hD1
  | m + 2 => simpa using hD_ge2 m

/-- `|C(q e^{iθ})|² = √(1 - 2 q cos θ + q²)` for `0 ≤ q ≤ 1`. -/
theorem norm_sq_Cseries {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (θ : ℝ) :
    ‖∑' n : ℕ, (cSeq n : ℂ) * ((q : ℂ) * Complex.exp (Complex.I * θ)) ^ n‖ ^ 2 =
      Real.sqrt (1 - 2 * q * Real.cos θ + q ^ 2) := by
  set z : ℂ := (q : ℂ) * Complex.exp (Complex.I * θ)
  have hznorm : ‖z‖ = q := by
    simp only [z, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hq0]
    rw [show Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I by ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hsum_c : Summable (fun n : ℕ => ‖(cSeq n : ℂ) * z ^ n‖) :=
    cSeq_summable_abs.of_nonneg_of_le (fun _ => norm_nonneg _) fun n => by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow, hznorm]
      exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hq0 hq1)
  have hsq : (∑' n : ℕ, (cSeq n : ℂ) * z ^ n) ^ 2 = 1 - z := by
    rw [sq, tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hsum_c hsum_c]
    have hanti : ∑' k : ℕ, ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k,
        ((cSeq p.1 : ℂ) * z ^ p.1) * ((cSeq p.2 : ℂ) * z ^ p.2) =
        ∑' k : ℕ, ((∑' n : ℕ, cSeq n * cSeq (k - n) * (if n ≤ k then (1 : ℝ) else 0) : ℝ) : ℂ) * z ^ k := by
      refine tsum_congr fun k => ?_
      have heq1 : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k,
          ((cSeq p.1 : ℂ) * z ^ p.1) * ((cSeq p.2 : ℂ) * z ^ p.2) =
          (∑ n ∈ Finset.range (k + 1), ((cSeq n * cSeq (k - n) : ℝ) : ℂ)) * z ^ k := by
        rw [Finset.sum_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (f := fun a b => ((cSeq a : ℂ) * z ^ a) * ((cSeq b : ℂ) * z ^ b))]
        refine Finset.sum_congr rfl fun n hn => ?_
        have hle : n ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
        have hz : z ^ n * z ^ (k - n) = z ^ k := by rw [← pow_add, Nat.add_sub_cancel' hle]
        push_cast; linear_combination ((cSeq n : ℂ) * (cSeq (k - n) : ℂ)) * hz
      rw [heq1, tsum_eq_sum (s := Finset.range (k + 1))]
      · push_cast; congr 1; refine Finset.sum_congr rfl fun n hn => by
          rw [ite_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)), Complex.ofReal_one, mul_one]
      · intro n hn
        have : ¬(n ≤ k) := by simpa [Finset.mem_range, Nat.lt_succ_iff] using hn
        simp [this]
    rw [hanti]
    simp_rw [tsum_cSeq_mul_cSeq_add]
    rw [tsum_eq_sum (s := {0, 1})]
    · norm_num; ring
    · intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      simp [hk.1, hk.2]
  have hnorm_sq : ‖∑' n : ℕ, (cSeq n : ℂ) * z ^ n‖ ^ 2 = ‖1 - z‖ := by
    rw [← norm_pow, hsq]
  rw [hnorm_sq]
  have h1z : ‖1 - z‖ ^ 2 = 1 - 2 * q * Real.cos θ + q ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [z, Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.sub_im, Complex.one_im, Complex.mul_im]
    rw [show Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I by ring,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    nlinarith [Real.sin_sq_add_cos_sq θ]
  rw [← h1z, Real.sqrt_sq (norm_nonneg _)]

/-- Trigonometric representation of `T(r) / r²` (`eq:theta`):
`T(r) / r² = ∫_0^π [u(θ) (1 + cos θ / (2w)) - w] dθ`, where `u(θ) = √(1 - 2w cos θ + w²)`. -/
theorem Tint_div_sq_eq_theta {w : ℝ} (hw0 : 0 < w) :
    Tint (2 * w) / (2 * w) ^ 2 =
      ∫ θ in Set.Ioo (0 : ℝ) Real.pi,
        (Real.sqrt (1 - 2 * w * Real.cos θ + w ^ 2) * (1 + Real.cos θ / (2 * w)) - w) := by
  let ufun (θ : ℝ) : ℝ := Real.sqrt (1 - 2 * w * Real.cos θ + w ^ 2)
  have hu_pos : ∀ θ ∈ Set.Ioo (0 : ℝ) Real.pi, 0 < ufun θ := fun θ hθ => by
    unfold ufun; refine Real.sqrt_pos.mpr ?_
    have hc : Real.cos θ < 1 := by
      simpa using Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hθ.1.le, hθ.2.le⟩ hθ.1
    nlinarith [sq_nonneg (1 - w)]
  have hset : {s ∈ Set.Ioo (-1 : ℝ) 1 | 1 < s + 2 * w} = Set.Ioo (max (-1) (1 - 2 * w)) 1 := by
    ext s; simp only [Set.mem_ofPred_eq, Set.mem_Ioo, max_lt_iff]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, by linarith⟩, h2⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, h3⟩, by linarith⟩
  have hcov : Tint (2 * w) / (2 * w) ^ 2 =
      ∫ θ in Set.Ioo (0 : ℝ) Real.pi,
        (ufun θ + Real.cos θ - w - Real.sin θ ^ 2 / (2 * ufun θ)) := by
    unfold Tint; rw [hset]
    let φ (θ : ℝ) : ℝ := ufun θ - w
    have hφ_deriv : ∀ θ ∈ Set.Ioo (0 : ℝ) Real.pi,
        HasDerivAt φ (w * Real.sin θ / ufun θ) θ := fun θ hθ => by
      have hinner : 0 < 1 - 2 * w * Real.cos θ + w ^ 2 := by
        have hc : Real.cos θ < 1 := by
          simpa using Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hθ.1.le, hθ.2.le⟩ hθ.1
        nlinarith [sq_nonneg (1 - w)]
      have hc_d : HasDerivAt (fun t => 1 - 2 * w * Real.cos t + w ^ 2) (2 * w * Real.sin θ) θ := by
        have h := (((hasDerivAt_const θ (1 : ℝ)).sub ((Real.hasDerivAt_cos θ).const_mul (2 * w))).add
          (hasDerivAt_const θ (w ^ 2)))
        convert h using 1; ring
      have hu_d := hc_d.sqrt hinner.ne'
      convert hu_d.sub (hasDerivAt_const θ w) using 1
      dsimp only [ufun]; ring
    have hφ_cont : ContinuousOn φ (Set.Icc 0 Real.pi) :=
      (Real.continuous_sqrt.comp_continuousOn (by fun_prop)).sub continuousOn_const
    have hφ_mono : StrictMonoOn φ (Set.Icc 0 Real.pi) :=
      strictMonoOn_of_deriv_pos (convex_Icc 0 Real.pi) hφ_cont fun θ hθ => by
        rw [interior_Icc] at hθ
        rw [(hφ_deriv θ hθ).deriv]
        exact div_pos (mul_pos hw0 (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2)) (hu_pos θ hθ)
    have hφ0 : φ 0 = max (-1) (1 - 2 * w) := by
      simp only [φ, ufun, Real.cos_zero, mul_one]
      have : 1 - 2 * w + w ^ 2 = (1 - w) ^ 2 := by ring
      rw [this, Real.sqrt_sq_eq_abs]
      by_cases hw1 : w ≤ 1
      · rw [abs_of_nonneg (sub_nonneg.mpr hw1), max_eq_right (by linarith)]; ring
      · rw [abs_of_neg (by linarith), max_eq_left (by linarith)]; ring
    have hφpi : φ Real.pi = 1 := by
      simp only [φ, ufun, Real.cos_pi, mul_neg, mul_one]
      have : 1 - -(2 * w) + w ^ 2 = (1 + w) ^ 2 := by ring
      rw [this, Real.sqrt_sq (by linarith)]; ring
    have himg : φ '' Set.Ioo (0 : ℝ) Real.pi = Set.Ioo (max (-1) (1 - 2 * w)) 1 := by
      ext s; constructor
      · rintro ⟨θ, hθ, rfl⟩
        exact ⟨by simpa [hφ0] using hφ_mono ⟨le_rfl, Real.pi_pos.le⟩ ⟨hθ.1.le, hθ.2.le⟩ hθ.1,
               by simpa [hφpi] using hφ_mono ⟨hθ.1.le, hθ.2.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ hθ.2⟩
      · intro hs
        have hmem : s ∈ Set.Icc (φ 0) (φ Real.pi) := by rw [hφ0, hφpi]; exact ⟨hs.1.le, hs.2.le⟩
        obtain ⟨θ, hθ, hθs⟩ := intermediate_value_Icc Real.pi_pos.le hφ_cont hmem
        have h0lt : 0 < θ := lt_of_le_of_ne hθ.1 fun h => by subst h; rw [hφ0] at hθs; linarith [hs.1]
        have hltpi : θ < Real.pi := lt_of_le_of_ne hθ.2 fun h => by subst h; rw [hφpi] at hθs; linarith [hs.2]
        exact ⟨θ, ⟨h0lt, hltpi⟩, hθs⟩
    rw [← himg, MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
      (fun θ hθ => (hφ_deriv θ hθ).hasDerivWithinAt) (hφ_mono.injOn.mono Set.Ioo_subset_Icc_self),
      ← integral_div]
    refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ => ?_
    have hs_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
    have hup : 0 < ufun θ := hu_pos θ hθ
    have hu_sq : ufun θ ^ 2 = 1 - 2 * w * Real.cos θ + w ^ 2 :=
      Real.sq_sqrt (by nlinarith [Real.cos_le_one θ, sq_nonneg (1 - w)])
    have ha2 : 1 - (φ θ) ^ 2 = 2 * w * (ufun θ + Real.cos θ - w) := by
      dsimp only [φ]; linarith [hu_sq]
    have hh2 : (φ θ + 2 * w) ^ 2 - 1 = 2 * w * (ufun θ - Real.cos θ + w) := by
      dsimp only [φ]; linarith [hu_sq]
    have hah : aFun (φ θ) * hFun (2 * w) (φ θ) = 2 * w * Real.sin θ := by
      unfold aFun hFun
      have ha_nn : 0 ≤ 1 - φ θ ^ 2 := by
        have : φ θ ∈ Set.Ioo (max (-1) (1 - 2 * w)) 1 := by rw [← himg]; exact ⟨θ, hθ, rfl⟩
        have h1 : -1 < φ θ := lt_of_le_of_lt (le_max_left _ _) this.1
        nlinarith [this.2]
      rw [← Real.sqrt_mul ha_nn, ha2, hh2]
      have : 2 * w * (ufun θ + Real.cos θ - w) * (2 * w * (ufun θ - Real.cos θ + w)) =
          (2 * w * Real.sin θ) ^ 2 := by
        calc _ = 4 * w ^ 2 * (ufun θ ^ 2 - (Real.cos θ - w) ^ 2) := by ring
          _ = 4 * w ^ 2 * (1 - Real.cos θ ^ 2) := by rw [hu_sq]; ring
          _ = (2 * w * Real.sin θ) ^ 2 := by nlinarith [Real.sin_sq_add_cos_sq θ]
      rw [this, Real.sqrt_sq (by positivity)]
    have ha4 : aFun (φ θ) ^ 4 =
        4 * w ^ 2 * (2 * ufun θ * (ufun θ + Real.cos θ - w) - Real.sin θ ^ 2) := by
      have ha_nn : 0 ≤ 1 - φ θ ^ 2 := by
        have : φ θ ∈ Set.Ioo (max (-1) (1 - 2 * w)) 1 := by rw [← himg]; exact ⟨θ, hθ, rfl⟩
        have h1 : -1 < φ θ := lt_of_le_of_lt (le_max_left _ _) this.1
        nlinarith [this.2]
      rw [show aFun (φ θ) ^ 4 = (aFun (φ θ) ^ 2) ^ 2 by ring,
        show aFun (φ θ) ^ 2 = 1 - φ θ ^ 2 from Real.sq_sqrt ha_nn, ha2]
      nlinarith [hu_sq, Real.sin_sq_add_cos_sq θ]
    rw [smul_eq_mul, abs_of_pos (div_pos (mul_pos hw0 hs_pos) hup)]
    have ha_ne : aFun (φ θ) ≠ 0 := by
      intro h; rw [h, zero_mul] at hah; exact (by positivity : (0 : ℝ) < 2 * w * Real.sin θ).ne' hah.symm
    have hh_ne : hFun (2 * w) (φ θ) ≠ 0 := by
      intro h; rw [h, mul_zero] at hah; exact (by positivity : (0 : ℝ) < 2 * w * Real.sin θ).ne' hah.symm
    have hstep : aFun (φ θ) ^ 3 / hFun (2 * w) (φ θ) = aFun (φ θ) ^ 4 / (aFun (φ θ) * hFun (2 * w) (φ θ)) := by
      field_simp [ha_ne, hh_ne]
    rw [hstep, ha4, hah]
    field_simp [hw0.ne', hs_pos.ne', hup.ne']; ring
  rw [hcov]
  -- Integrate `-(sin² θ) / (2 ufun θ)` by parts using `u' = w sin θ / ufun θ`!
  have hdiff : ∫ θ in Set.Ioo (0 : ℝ) Real.pi,
      (ufun θ * Real.cos θ / (2 * w) + Real.sin θ ^ 2 / (2 * ufun θ)) = 0 := by
    let F (θ : ℝ) : ℝ := ufun θ * Real.sin θ / (2 * w)
    have hF_c : ContinuousOn F (Set.Icc 0 Real.pi) := by
      dsimp only [F, ufun]
      exact ((Real.continuous_sqrt.comp_continuousOn (by fun_prop)).mul Real.continuous_sin.continuousOn).div_const _
    have hF_d : ∀ θ ∈ Set.Ioo (0 : ℝ) Real.pi,
        HasDerivAt F (ufun θ * Real.cos θ / (2 * w) + Real.sin θ ^ 2 / (2 * ufun θ)) θ := fun θ hθ => by
      have hinner : 0 < 1 - 2 * w * Real.cos θ + w ^ 2 := by
        have hc : Real.cos θ < 1 := by
          simpa using Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hθ.1.le, hθ.2.le⟩ hθ.1
        nlinarith [sq_nonneg (1 - w)]
      have hu_d : HasDerivAt ufun (w * Real.sin θ / ufun θ) θ := by
        have hc_d : HasDerivAt (fun t => 1 - 2 * w * Real.cos t + w ^ 2) (2 * w * Real.sin θ) θ := by
          convert (((hasDerivAt_const θ (1 : ℝ)).sub ((Real.hasDerivAt_cos θ).const_mul (2 * w))).add
            (hasDerivAt_const θ (w ^ 2))) using 1; ring
        convert hc_d.sqrt hinner.ne' using 1; dsimp only [ufun]; ring
      convert (hu_d.mul (Real.hasDerivAt_sin θ)).div_const (2 * w) using 1
      field_simp [hw0.ne', (hu_pos θ hθ).ne']; ring
    have hint_g : IntegrableOn (fun θ => ufun θ * Real.cos θ / (2 * w) + Real.sin θ ^ 2 / (2 * ufun θ))
        (Set.Ioo 0 Real.pi) volume := by
      refine (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := (1 + w) / (2 * w) + 1 / (2 * w))).mono' ?_ ?_
      · refine (((Real.continuous_sqrt.comp_continuousOn (by fun_prop)).mul Real.continuous_cos.continuousOn).div_const _ |>.add
          ((Real.continuous_sin.continuousOn.pow 2).div
            (continuousOn_const.mul (Real.continuous_sqrt.comp_continuousOn (by fun_prop)))
            fun θ hθ => (mul_pos (by norm_num) (hu_pos θ hθ)).ne')).aestronglyMeasurable measurableSet_Ioo
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
        have hu_le : ufun θ ≤ 1 + w := by
          unfold ufun; have : 1 - 2 * w * Real.cos θ + w ^ 2 ≤ (1 + w) ^ 2 := by
            nlinarith [Real.neg_one_le_cos θ]
          exact Real.sqrt_le_iff.mpr ⟨by linarith, this⟩
        have hsin_le : Real.sin θ ^ 2 / (2 * ufun θ) ≤ 1 / (2 * w) := by
          -- `sin² θ / ufun θ ≤ 1 / w` since `u² = (w - cos θ)² + sin² θ ≥ sin² θ` and `u ≥ |1-w|`,
          -- actually `sin² θ = (1-cosθ)(1+cosθ) ≤ 2(1-cosθ)` and `u² ≥ 2w(1-cosθ)` -> `sin² θ / u² ≤ 1/w`!
          have hs_bd : Real.sin θ ^ 2 ≤ ufun θ / w := by
            have hu_sq : ufun θ ^ 2 = 1 - 2 * w * Real.cos θ + w ^ 2 :=
              Real.sq_sqrt (by nlinarith [Real.cos_le_one θ, sq_nonneg (1 - w)])
            have h1 : Real.sin θ ^ 2 * w ≤ ufun θ := by
              have hs_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
              have hsq : (Real.sin θ * w) ^ 2 ≤ ufun θ ^ 2 := by
                rw [hu_sq]
                have : 1 - 2 * w * Real.cos θ + w ^ 2 = (1 - w * Real.cos θ) ^ 2 + w ^ 2 * Real.sin θ ^ 2 := by
                  nlinarith [Real.sin_sq_add_cos_sq θ]
                linarith [sq_nonneg (1 - w * Real.cos θ)]
              have hsw : Real.sin θ * w ≤ ufun θ :=
                (sq_le_sq₀ (mul_pos hs_pos hw0).le (hu_pos θ hθ).le).mp hsq
              have hsin_le : Real.sin θ ^ 2 ≤ Real.sin θ := by
                nlinarith [Real.sin_le_one θ, hs_pos]
              nlinarith
            exact (le_div_iff₀ hw0).mpr h1
          exact (div_le_div_iff₀ (mul_pos (by norm_num) (hu_pos θ hθ)) (mul_pos (by norm_num) hw0)).mpr (by
            have := (le_div_iff₀ hw0).mp hs_bd; linarith)
        have h1 : |ufun θ * Real.cos θ / (2 * w)| ≤ (1 + w) / (2 * w) := by
          rw [abs_div, abs_mul, abs_of_pos (hu_pos θ hθ), abs_of_pos (mul_pos (by norm_num) hw0)]
          exact div_le_div_of_nonneg_right (by nlinarith [Real.abs_cos_le_one θ, hu_pos θ hθ]) (by positivity)
        have h2 : |Real.sin θ ^ 2 / (2 * ufun θ)| ≤ 1 / (2 * w) := by
          rw [abs_of_nonneg (div_nonneg (sq_nonneg _) (mul_pos (by norm_num) (hu_pos θ hθ)).le)]; exact hsin_le
        rw [Real.norm_eq_abs]; exact (abs_add_le _ _).trans (add_le_add h1 h2)
    rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le Real.pi_pos.le,
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le Real.pi_pos.le hF_c hF_d
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le Real.pi_pos.le).mpr hint_g)]
    simp [F, Real.sin_pi, Real.sin_zero]
  have hcos_zero : ∫ θ in Set.Ioo (0 : ℝ) Real.pi, Real.cos θ = 0 := by
    rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le Real.pi_pos.le,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => Real.hasDerivAt_sin θ)
        (Real.continuous_cos.intervalIntegrable _ _)]
    simp [Real.sin_pi, Real.sin_zero]
  have hi1 : IntegrableOn (fun θ => ufun θ + Real.cos θ - w - Real.sin θ ^ 2 / (2 * ufun θ))
      (Set.Ioo 0 Real.pi) volume := by
    have hsin_bd : ∀ θ ∈ Set.Ioo (0 : ℝ) Real.pi, |Real.sin θ ^ 2 / (2 * ufun θ)| ≤ 1 / (2 * w) := by
      intro θ hθ
      have hup : 0 < ufun θ := hu_pos θ hθ
      rw [abs_of_nonneg (div_nonneg (sq_nonneg _) (by positivity))]
      have hu_sq : ufun θ ^ 2 = 1 - 2 * w * Real.cos θ + w ^ 2 :=
        Real.sq_sqrt (by nlinarith [Real.cos_le_one θ, sq_nonneg (1 - w)])
      have hs_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
      have hsw : Real.sin θ * w ≤ ufun θ := by
        have hsq : (Real.sin θ * w) ^ 2 ≤ ufun θ ^ 2 := by
          rw [hu_sq]; nlinarith [Real.sin_sq_add_cos_sq θ, sq_nonneg (1 - w * Real.cos θ)]
        exact (sq_le_sq₀ (mul_pos hs_pos hw0).le hup.le).mp hsq
      exact (div_le_div_iff₀ (mul_pos (by norm_num) hup) (mul_pos (by norm_num) hw0)).mpr
        (by nlinarith [Real.sin_le_one θ, hs_pos])
    refine (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := (1 + w) + 1 + w + 1 / (2 * w))).mono' ?_ ?_
    · refine (((Real.continuous_sqrt.comp_continuousOn (by fun_prop)).add Real.continuous_cos.continuousOn).sub
        continuousOn_const |>.sub ((Real.continuous_sin.continuousOn.pow 2).div
          (continuousOn_const.mul (Real.continuous_sqrt.comp_continuousOn (by fun_prop)))
          fun θ hθ => (mul_pos (by norm_num) (hu_pos θ hθ)).ne')).aestronglyMeasurable measurableSet_Ioo
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
      have hu_le : ufun θ ≤ 1 + w := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith [Real.neg_one_le_cos θ]⟩
      rw [Real.norm_eq_abs]
      calc |ufun θ + Real.cos θ - w - Real.sin θ ^ 2 / (2 * ufun θ)|
          ≤ |ufun θ + Real.cos θ - w| + |Real.sin θ ^ 2 / (2 * ufun θ)| := abs_sub _ _
        _ ≤ (|ufun θ + Real.cos θ| + |w|) + 1 / (2 * w) := add_le_add (abs_sub _ _) (hsin_bd θ hθ)
        _ ≤ ((|ufun θ| + |Real.cos θ|) + w) + 1 / (2 * w) := by
            rw [abs_of_pos hw0]; gcongr; exact abs_add_le _ _
        _ ≤ _ := by rw [abs_of_pos (hu_pos θ hθ)]; linarith [Real.abs_cos_le_one θ]
  have hi2 : IntegrableOn (fun θ => ufun θ * Real.cos θ / (2 * w) + Real.sin θ ^ 2 / (2 * ufun θ))
      (Set.Ioo 0 Real.pi) volume := by
    refine (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := (1 + w) / (2 * w) + 1 / (2 * w))).mono' ?_ ?_
    · refine (((Real.continuous_sqrt.comp_continuousOn (by fun_prop)).mul Real.continuous_cos.continuousOn).div_const _ |>.add
        ((Real.continuous_sin.continuousOn.pow 2).div
          (continuousOn_const.mul (Real.continuous_sqrt.comp_continuousOn (by fun_prop)))
          fun θ hθ => (mul_pos (by norm_num) (hu_pos θ hθ)).ne')).aestronglyMeasurable measurableSet_Ioo
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
      have hu_le : ufun θ ≤ 1 + w := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith [Real.neg_one_le_cos θ]⟩
      have hsw : Real.sin θ * w ≤ ufun θ := by
        have hu_sq : ufun θ ^ 2 = 1 - 2 * w * Real.cos θ + w ^ 2 :=
          Real.sq_sqrt (by nlinarith [Real.cos_le_one θ, sq_nonneg (1 - w)])
        have hsq : (Real.sin θ * w) ^ 2 ≤ ufun θ ^ 2 := by
          rw [hu_sq]; nlinarith [Real.sin_sq_add_cos_sq θ, sq_nonneg (1 - w * Real.cos θ)]
        nlinarith [hu_pos θ hθ, Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2]
      have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
      have h1 : |ufun θ * Real.cos θ / (2 * w)| ≤ (1 + w) / (2 * w) := by
        rw [abs_div, abs_mul, abs_of_pos (hu_pos θ hθ), abs_of_pos (by positivity : 0 < 2 * w)]
        refine div_le_div_of_nonneg_right ?_ (by positivity : 0 ≤ 2 * w)
        exact (mul_le_of_le_one_right (hu_pos θ hθ).le (Real.abs_cos_le_one θ)).trans hu_le
      have h2 : |Real.sin θ ^ 2 / (2 * ufun θ)| ≤ 1 / (2 * w) := by
        have hdu : 0 < 2 * ufun θ := mul_pos (by norm_num) (hu_pos θ hθ)
        have hdw : 0 < 2 * w := mul_pos (by norm_num) hw0
        rw [abs_of_nonneg (div_nonneg (sq_nonneg _) hdu.le)]
        refine (div_le_div_iff₀ hdu hdw).mpr ?_
        have hsin_sq : Real.sin θ ^ 2 ≤ Real.sin θ := by
          nlinarith [Real.sin_le_one θ, hsin_pos]
        have : Real.sin θ ^ 2 * w ≤ Real.sin θ * w := mul_le_mul_of_nonneg_right hsin_sq hw0.le
        linarith [hsw]
      rw [Real.norm_eq_abs]; exact (abs_add_le _ _).trans (add_le_add h1 h2)
  have hi3 : IntegrableOn Real.cos (Set.Ioo 0 Real.pi) volume :=
    Real.continuous_cos.continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  have hsum : ∫ θ in Set.Ioo (0 : ℝ) Real.pi,
      (ufun θ * (1 + Real.cos θ / (2 * w)) - w) =
      (∫ θ in Set.Ioo (0 : ℝ) Real.pi, (ufun θ + Real.cos θ - w - Real.sin θ ^ 2 / (2 * ufun θ))) +
      (∫ θ in Set.Ioo (0 : ℝ) Real.pi, (ufun θ * Real.cos θ / (2 * w) + Real.sin θ ^ 2 / (2 * ufun θ))) -
      (∫ θ in Set.Ioo (0 : ℝ) Real.pi, Real.cos θ) := by
    have hsub1 := integral_sub (μ := volume.restrict (Set.Ioo 0 Real.pi)) (hi1.add hi2) hi3
    have hadd1 := integral_add (μ := volume.restrict (Set.Ioo 0 Real.pi)) hi1 hi2
    have hcomb := hsub1.trans (congrArg (· - _) hadd1)
    dsimp only [Pi.sub_apply, Pi.add_apply] at hcomb
    rw [← hcomb]
    exact setIntegral_congr_fun measurableSet_Ioo fun θ _ => by ring
  rw [hsum, hdiff, hcos_zero, add_zero, sub_zero]

/-- Exact value `T(2) = T_* = 40/3 - 4π`. -/
theorem Tint_two_eq : Tint 2 = TstarC := by
  have h := Tint_div_sq_eq_theta (w := 1) one_pos
  norm_num at h
  have hcongr : ∀ θ ∈ Set.Ioo (0 : ℝ) Real.pi,
      Real.sqrt (1 - 2 * Real.cos θ + 1) * (1 + Real.cos θ / 2) - 1 =
        2 * Real.sin (θ / 2) + Real.sin (θ / 2) * Real.cos θ - 1 := by
    intro θ hθ
    have hs_nn : 0 ≤ Real.sin (θ / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hθ.1]) (by linarith [hθ.2, Real.pi_pos])
    have : 1 - 2 * Real.cos θ + 1 = (2 * Real.sin (θ / 2)) ^ 2 := by
      have hc := Real.cos_two_mul' (θ / 2)
      rw [show 2 * (θ / 2) = θ by ring] at hc
      linarith [Real.sin_sq_add_cos_sq (θ / 2)]
    rw [this, Real.sqrt_sq (by linarith)]; ring
  rw [setIntegral_congr_fun measurableSet_Ioo hcongr,
    setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le Real.pi_pos.le] at h
  have hd : ∀ θ : ℝ,
      HasDerivAt (fun t => -4 * Real.cos (t / 2) +
          (Real.cos (t / 2) - Real.cos (3 * t / 2) / 3) - t)
        (2 * Real.sin (θ / 2) + Real.sin (θ / 2) * Real.cos θ - 1) θ := fun θ => by
    have h1 : HasDerivAt (fun t : ℝ => -4 * Real.cos (t / 2)) (2 * Real.sin (θ / 2)) θ := by
      have ht : HasDerivAt (fun t : ℝ => t / 2) (1 / 2) θ :=
        ((hasDerivAt_id θ).div_const 2).congr_deriv (by ring)
      exact (((Real.hasDerivAt_cos (θ / 2)).comp θ ht).const_mul (-4)).congr_deriv (by ring)
    have h2 : HasDerivAt (fun t : ℝ => Real.cos (t / 2) - Real.cos (3 * t / 2) / 3)
        (Real.sin (θ / 2) * Real.cos θ) θ := by
      have ht1 : HasDerivAt (fun t : ℝ => t / 2) (1 / 2) θ :=
        ((hasDerivAt_id θ).div_const 2).congr_deriv (by ring)
      have ha := (Real.hasDerivAt_cos (θ / 2)).comp θ ht1
      have ht2 : HasDerivAt (fun t : ℝ => 3 * t / 2) (3 / 2) θ :=
        (((hasDerivAt_id θ).const_mul 3).div_const 2).congr_deriv (by ring)
      have hb := ((Real.hasDerivAt_cos (3 * θ / 2)).comp θ ht2).div_const 3
      refine (ha.sub hb).congr_deriv ?_
      have : Real.sin (3 * θ / 2) - Real.sin (θ / 2) = 2 * Real.sin (θ / 2) * Real.cos θ := by
        rw [show 3 * θ / 2 = θ / 2 + θ by ring, Real.sin_add]
        rw [show θ = 2 * (θ / 2) by ring, Real.sin_two_mul, Real.cos_two_mul]; ring
      linarith
    exact (h1.add h2).sub (hasDerivAt_id θ)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hd θ)
    ((by fun_prop : Continuous _).intervalIntegrable _ _)] at h
  simp only [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring,
    Real.cos_add_pi, Real.cos_pi_div_two, zero_div, mul_zero, Real.cos_zero] at h
  unfold TstarC; linarith

private lemma integral_finset_sum_loc {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (μ : Measure ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hsi : Integrable (fun x => ∑ i ∈ s, f i x) μ := by
      have hsub : ∀ t : Finset ι, (∀ i ∈ t, Integrable (f i) μ) →
          Integrable (fun x => ∑ i ∈ t, f i x) μ := by
        intro t ht; induction t using Finset.induction_on with
        | empty =>
          exact (integrable_zero ℝ ℝ μ).congr (Eventually.of_forall fun _ => by simp only [Finset.sum_empty]; rfl)
        | @insert b s' hb ih' =>
          exact ((ht b (Finset.mem_insert_self _ _)).add
            (ih' fun i hi => ht i (Finset.mem_insert_of_mem hi))).congr
            (Eventually.of_forall fun x => by
              rw [Pi.add_apply]; exact (Finset.sum_insert (f := fun i => f i x) hb).symm)
      exact hsub s fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, ← ih fun i hi => hf i (Finset.mem_insert_of_mem hi),
      ← integral_add (hf a (Finset.mem_insert_self _ _)) hsi]
    exact integral_congr_ae (Eventually.of_forall fun x => Finset.sum_insert (f := fun i => f i x) ha)

private lemma cSeq_sq_summable : Summable (fun n : ℕ => cSeq n ^ 2) := by
  have hprod : Summable (fun p : ℕ × ℕ => |cSeq p.1| * |cSeq p.2|) :=
    cSeq_summable_abs.mul_of_nonneg cSeq_summable_abs (fun _ => abs_nonneg _) (fun _ => abs_nonneg _)
  have hcomp : Summable (fun n : ℕ => |cSeq n| * |cSeq n|) :=
    hprod.comp_injective (show Function.Injective (fun n : ℕ => (n, n)) from fun _ _ h => (Prod.mk.inj h).1)
  exact hcomp.congr fun n => by rw [← sq, sq_abs]

private lemma cSeq_mul_succ_summable : Summable (fun n : ℕ => |cSeq n| * |cSeq (n + 1)|) := by
  have hprod : Summable (fun p : ℕ × ℕ => |cSeq p.1| * |cSeq p.2|) :=
    cSeq_summable_abs.mul_of_nonneg cSeq_summable_abs (fun _ => abs_nonneg _) (fun _ => abs_nonneg _)
  exact hprod.comp_injective (show Function.Injective (fun n : ℕ => (n, n + 1)) from fun _ _ h => (Prod.mk.inj h).1)

/-- Helper: `∫_0^π √(1 - 2 q cos θ + q²) dθ = π ∑' n, c_n² q^{2n}` for `0 ≤ q ≤ 1`. -/
theorem integral_sqrt_quad_eq_tsum {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    ∫ θ in Set.Ioo (0 : ℝ) Real.pi, Real.sqrt (1 - 2 * q * Real.cos θ + q ^ 2) =
      Real.pi * ∑' n : ℕ, cSeq n ^ 2 * q ^ (2 * n) := by
  let S (N : ℕ) (θ : ℝ) : ℂ := ∑ n ∈ Finset.range N, (cSeq n : ℂ) * ((q : ℂ) * Complex.exp (Complex.I * θ)) ^ n
  let C (θ : ℝ) : ℂ := ∑' n : ℕ, (cSeq n : ℂ) * ((q : ℂ) * Complex.exp (Complex.I * θ)) ^ n
  have hS_norm_le : ∀ N θ, ‖S N θ‖ ≤ 2 := fun N θ => by
    calc ‖S N θ‖
        ≤ ∑ n ∈ Finset.range N, ‖(cSeq n : ℂ) * ((q : ℂ) * Complex.exp (Complex.I * θ)) ^ n‖ :=
          norm_sum_le _ _
      _ ≤ ∑ n ∈ Finset.range N, |cSeq n| := Finset.sum_le_sum fun n _ => by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow, norm_mul,
            Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hq0,
            show Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I by ring,
            Complex.norm_exp_ofReal_mul_I, mul_one]
          exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hq0 hq1)
      _ ≤ 2 := by
          cases N with
          | zero => simp
          | succ N =>
            have htel : ∑ n ∈ Finset.range (N + 1), |cSeq n| = 2 - pSeq N := by
              induction N with
              | zero => simp [cSeq, pSeq]; norm_num
              | succ N ih =>
                rw [Finset.sum_range_succ, ih, abs_of_neg (cSeq_neg_of_pos N)]
                unfold cSeq; ring
            rw [htel]; linarith [pSeq_pos N]
  have hS_tend : ∀ θ, Tendsto (fun N => ‖S N θ‖ ^ 2) atTop (nhds (‖C θ‖ ^ 2)) := fun θ => by
    have hs : Summable (fun n : ℕ => (cSeq n : ℂ) * ((q : ℂ) * Complex.exp (Complex.I * θ)) ^ n) :=
      Summable.of_norm (cSeq_summable_abs.of_nonneg_of_le (fun _ => norm_nonneg _) fun n => by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow, norm_mul,
          Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hq0,
          show Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I by ring,
          Complex.norm_exp_ofReal_mul_I, mul_one]
        exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hq0 hq1))
    exact (hs.hasSum.tendsto_sum_nat.norm).pow 2
  have hlim_L : Tendsto (fun N => ∫ θ in Set.Ioo (0 : ℝ) Real.pi, ‖S N θ‖ ^ 2) atTop
      (nhds (∫ θ in Set.Ioo (0 : ℝ) Real.pi, Real.sqrt (1 - 2 * q * Real.cos θ + q ^ 2))) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (4 : ℝ))
      (fun N => (by fun_prop : Continuous fun θ => ‖S N θ‖ ^ 2).aestronglyMeasurable)
      (integrableOn_const (hs := measure_Ioo_lt_top.ne))
      (fun N => Eventually.of_forall fun θ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; nlinarith [hS_norm_le N θ, norm_nonneg (S N θ)])
      (Eventually.of_forall fun θ => by
        have h := hS_tend θ; rwa [norm_sq_Cseries hq0 hq1 θ] at h)
  -- Evaluate `∫_0^π ‖S N θ‖² dθ = π ∑_{n < N} c_n² q^{2n}`!
  have hcos_orth : ∀ n m : ℕ,
      ∫ θ in Set.Ioo (0 : ℝ) Real.pi, Real.cos (((n : ℤ) - (m : ℤ) : ℝ) * θ) =
        if n = m then Real.pi else 0 := fun n m => by
    by_cases hnm : n = m
    · subst hnm; simp [Measure.real_def, Real.volume_Ioo, Real.pi_pos.le]
    · rw [ite_eq_right hnm]
      have hk : ((n : ℤ) - (m : ℤ) : ℝ) ≠ 0 := by
        exact_mod_cast (sub_ne_zero.mpr (by exact_mod_cast hnm : (n : ℤ) ≠ (m : ℤ)))
      rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le Real.pi_pos.le]
      have hd : ∀ θ : ℝ, HasDerivAt (fun t => Real.sin (((n : ℤ) - (m : ℤ) : ℝ) * t) / ((n : ℤ) - (m : ℤ) : ℝ))
          (Real.cos (((n : ℤ) - (m : ℤ) : ℝ) * θ)) θ := fun θ => by
        have ht : HasDerivAt (fun t : ℝ => ((n : ℤ) - (m : ℤ) : ℝ) * t) ((n : ℤ) - (m : ℤ) : ℝ) θ :=
          ((hasDerivAt_id θ).const_mul ((n : ℤ) - (m : ℤ) : ℝ)).congr_deriv (mul_one _)
        exact (((Real.hasDerivAt_sin _).comp θ ht).div_const ((n : ℤ) - (m : ℤ) : ℝ)).congr_deriv
          (by field_simp [hk])
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hd θ)
        ((by fun_prop : Continuous _).intervalIntegrable _ _)]
      rw [show ((n : ℤ) - (m : ℤ) : ℝ) * Real.pi = (((n : ℤ) - (m : ℤ) : ℤ) : ℝ) * Real.pi by push_cast; ring,
        Real.sin_int_mul_pi, mul_zero, Real.sin_zero, zero_div, sub_self]
  have hS_int : ∀ N : ℕ, ∫ θ in Set.Ioo (0 : ℝ) Real.pi, ‖S N θ‖ ^ 2 =
      Real.pi * ∑ n ∈ Finset.range N, cSeq n ^ 2 * q ^ (2 * n) := fun N => by
    have hexp : ∀ θ : ℝ, ‖S N θ‖ ^ 2 =
        ∑ n ∈ Finset.range N, ∑ m ∈ Finset.range N,
          cSeq n * cSeq m * q ^ (n + m) * Real.cos (((n : ℤ) - (m : ℤ) : ℝ) * θ) := fun θ => by
      have hre : ‖S N θ‖ ^ 2 = (S N θ * starRingEnd ℂ (S N θ)).re := by
        rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
      rw [hre, map_sum, Finset.sum_mul, Complex.re_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [Finset.mul_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      have hprod : ((cSeq n : ℂ) * ((q : ℂ) * Complex.exp (Complex.I * θ)) ^ n) *
          starRingEnd ℂ ((cSeq m : ℂ) * ((q : ℂ) * Complex.exp (Complex.I * θ)) ^ m) =
          ((cSeq n * cSeq m * q ^ (n + m) : ℝ) : ℂ) *
            Complex.exp ((((n : ℤ) - (m : ℤ) : ℝ) * θ : ℝ) * Complex.I) := by
        rw [map_mul, map_pow, map_mul, Complex.conj_ofReal, Complex.conj_ofReal,
          ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
          mul_pow, mul_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
        push_cast
        have hqpow : (q : ℂ) ^ n * (q : ℂ) ^ m = (q : ℂ) ^ (n + m) := (pow_add _ _ _).symm
        have hepow : Complex.exp ((n : ℂ) * (Complex.I * (θ : ℂ))) *
            Complex.exp ((m : ℂ) * (-Complex.I * (θ : ℂ))) =
            Complex.exp ((((n : ℂ) - (m : ℂ)) * (θ : ℂ)) * Complex.I) := by
          rw [← Complex.exp_add]; congr 1; ring
        calc _ = (cSeq n : ℂ) * (cSeq m : ℂ) * ((q : ℂ) ^ n * (q : ℂ) ^ m) *
                (Complex.exp ((n : ℂ) * (Complex.I * (θ : ℂ))) *
                 Complex.exp ((m : ℂ) * (-Complex.I * (θ : ℂ)))) := by ring
          _ = _ := by rw [hqpow, hepow]
      rw [hprod, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.exp_ofReal_mul_I_re, zero_mul, sub_zero]
    simp_rw [hexp]
    rw [integral_finset_sum_loc _ _ _ fun n _ => (by fun_prop : Continuous _).continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [integral_finset_sum_loc _ _ _ fun m _ => (by fun_prop : Continuous _).continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self]
    simp_rw [integral_const_mul, hcos_orth]
    rw [Finset.sum_eq_single n]
    · simp [pow_add, two_mul]; ring
    · intro m _ hmn; simp [Ne.symm hmn]
    · intro hnot; exact absurd hn hnot
  have hsum_sq : Summable (fun n : ℕ => cSeq n ^ 2 * q ^ (2 * n)) :=
    cSeq_sq_summable.of_nonneg_of_le (fun _ => by positivity) fun n =>
      mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ hq0 hq1)
  have hlim_R : Tendsto (fun N => Real.pi * ∑ n ∈ Finset.range N, cSeq n ^ 2 * q ^ (2 * n)) atTop
      (nhds (Real.pi * ∑' n : ℕ, cSeq n ^ 2 * q ^ (2 * n))) :=
    hsum_sq.hasSum.tendsto_sum_nat.const_mul Real.pi
  exact tendsto_nhds_unique (hlim_L.congr hS_int) hlim_R

/-- Helper: `∫_0^π √(1 - 2 q cos θ + q²) cos θ dθ = π ∑' n, c_n c_{n+1} q^{2n+1}` for `0 ≤ q ≤ 1`. -/
theorem integral_sqrt_quad_cos_eq_tsum {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    ∫ θ in Set.Ioo (0 : ℝ) Real.pi, Real.sqrt (1 - 2 * q * Real.cos θ + q ^ 2) * Real.cos θ =
      Real.pi * ∑' n : ℕ, cSeq n * cSeq (n + 1) * q ^ (2 * n + 1) := by
  let S (N : ℕ) (θ : ℝ) : ℂ := ∑ n ∈ Finset.range N, (cSeq n : ℂ) * ((q : ℂ) * Complex.exp (Complex.I * θ)) ^ n
  let C (θ : ℝ) : ℂ := ∑' n : ℕ, (cSeq n : ℂ) * ((q : ℂ) * Complex.exp (Complex.I * θ)) ^ n
  have hS_norm_le : ∀ N θ, ‖S N θ‖ ≤ 2 := fun N θ => by
    calc ‖S N θ‖
        ≤ ∑ n ∈ Finset.range N, |cSeq n| := (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow, norm_mul,
            Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hq0,
            show Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I by ring,
            Complex.norm_exp_ofReal_mul_I, mul_one]
          exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hq0 hq1))
      _ ≤ 2 := by
          cases N with
          | zero => simp
          | succ N =>
            have htel : ∑ n ∈ Finset.range (N + 1), |cSeq n| = 2 - pSeq N := by
              induction N with
              | zero => simp [cSeq, pSeq]; norm_num
              | succ N ih =>
                rw [Finset.sum_range_succ, ih, abs_of_neg (cSeq_neg_of_pos N)]
                unfold cSeq pSeq; push_cast; field_simp [(by positivity : 2 * (N : ℝ) + 2 ≠ 0)]; ring
            rw [htel]; linarith [pSeq_pos N]
  have hlim_L : Tendsto (fun N => ∫ θ in Set.Ioo (0 : ℝ) Real.pi, ‖S N θ‖ ^ 2 * Real.cos θ) atTop
      (nhds (∫ θ in Set.Ioo (0 : ℝ) Real.pi, Real.sqrt (1 - 2 * q * Real.cos θ + q ^ 2) * Real.cos θ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (4 : ℝ))
      (fun N => (by fun_prop : Continuous fun θ => ‖S N θ‖ ^ 2 * Real.cos θ).aestronglyMeasurable)
      (integrableOn_const (hs := measure_Ioo_lt_top.ne))
      (fun N => Eventually.of_forall fun θ => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
        nlinarith [hS_norm_le N θ, norm_nonneg (S N θ), Real.abs_cos_le_one θ])
      (Eventually.of_forall fun θ => by
        have hs : Summable (fun n : ℕ => (cSeq n : ℂ) * ((q : ℂ) * Complex.exp (Complex.I * θ)) ^ n) :=
          Summable.of_norm (cSeq_summable_abs.of_nonneg_of_le (fun _ => norm_nonneg _) fun n => by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow, norm_mul,
              Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hq0,
              show Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I by ring,
              Complex.norm_exp_ofReal_mul_I, mul_one]
            exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hq0 hq1))
        have h := ((hs.hasSum.tendsto_sum_nat.norm).pow 2).mul_const (Real.cos θ)
        rwa [norm_sq_Cseries hq0 hq1 θ] at h)
  have hcos_cos : ∀ n m : ℕ,
      ∫ θ in Set.Ioo (0 : ℝ) Real.pi, Real.cos (((n : ℤ) - (m : ℤ) : ℝ) * θ) * Real.cos θ =
        if n = m + 1 ∨ m = n + 1 then Real.pi / 2 else 0 := fun n m => by
    have hprod : ∀ θ, Real.cos (((n : ℤ) - (m : ℤ) : ℝ) * θ) * Real.cos θ =
        (Real.cos (((n : ℤ) - (m : ℤ) + 1 : ℝ) * θ) +
         Real.cos (((n : ℤ) - (m : ℤ) - 1 : ℝ) * θ)) / 2 := fun θ => by
      have h1 := Real.cos_add (((n : ℤ) - (m : ℤ) : ℝ) * θ) θ
      have h2 := Real.cos_sub (((n : ℤ) - (m : ℤ) : ℝ) * θ) θ
      rw [show ((n : ℤ) - (m : ℤ) + 1 : ℝ) * θ = ((n : ℤ) - (m : ℤ) : ℝ) * θ + θ by ring,
          show ((n : ℤ) - (m : ℤ) - 1 : ℝ) * θ = ((n : ℤ) - (m : ℤ) : ℝ) * θ - θ by ring,
          h1, h2]; ring
    have hI : ∀ k : ℤ, ∫ θ in Set.Ioo (0 : ℝ) Real.pi, Real.cos ((k : ℝ) * θ) =
        if k = 0 then Real.pi else 0 := fun k => by
      by_cases hk : k = 0
      · subst hk; simp [Measure.real_def, Real.volume_Ioo, Real.pi_pos.le]
      · rw [ite_eq_right hk, setIntegral_congr_set Ioo_ae_eq_Ioc,
          ← intervalIntegral.integral_of_le Real.pi_pos.le]
        have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk
        have hd : ∀ θ : ℝ, HasDerivAt (fun t => Real.sin ((k : ℝ) * t) / (k : ℝ))
            (Real.cos ((k : ℝ) * θ)) θ := fun θ => by
          have ht : HasDerivAt (fun t : ℝ => (k : ℝ) * t) (k : ℝ) θ :=
            ((hasDerivAt_id θ).const_mul (k : ℝ)).congr_deriv (by ring)
          exact (((Real.hasDerivAt_sin ((k : ℝ) * θ)).comp θ ht).div_const (k : ℝ)).congr_deriv
            (by field_simp [hk'])
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hd θ)
          ((by fun_prop : Continuous _).intervalIntegrable _ _)]
        simp [Real.sin_int_mul_pi k]
    simp_rw [hprod]
    rw [integral_div, integral_add
      ((by fun_prop : Continuous _).continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self)
      ((by fun_prop : Continuous _).continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self)]
    have e1 := hI ((n : ℤ) - (m : ℤ) + 1)
    have e2 := hI ((n : ℤ) - (m : ℤ) - 1)
    have e1' : ∫ θ in Set.Ioo (0 : ℝ) Real.pi, Real.cos ((((n : ℤ) : ℝ) - ((m : ℤ) : ℝ) + 1) * θ) =
        if (n : ℤ) - (m : ℤ) + 1 = 0 then Real.pi else 0 := by
      simpa only [Int.cast_add, Int.cast_sub, Int.cast_natCast, Int.cast_one] using e1
    have e2' : ∫ θ in Set.Ioo (0 : ℝ) Real.pi, Real.cos ((((n : ℤ) : ℝ) - ((m : ℤ) : ℝ) - 1) * θ) =
        if (n : ℤ) - (m : ℤ) - 1 = 0 then Real.pi else 0 := by
      simpa only [Int.cast_sub, Int.cast_natCast, Int.cast_one] using e2
    rw [e1', e2']
    by_cases h1 : (n : ℤ) - (m : ℤ) + 1 = 0
    · have h2 : (n : ℤ) - (m : ℤ) - 1 ≠ 0 := by omega
      have h3 : n = m + 1 ∨ m = n + 1 := by omega
      rw [ite_eq_left h1, ite_eq_right h2, ite_eq_left h3]; ring
    · by_cases h2 : (n : ℤ) - (m : ℤ) - 1 = 0
      · have h3 : n = m + 1 ∨ m = n + 1 := by omega
        rw [ite_eq_right h1, ite_eq_left h2, ite_eq_left h3]; ring
      · have h3 : ¬(n = m + 1 ∨ m = n + 1) := by omega
        rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]; ring
  have hS_int : ∀ N : ℕ, ∫ θ in Set.Ioo (0 : ℝ) Real.pi, ‖S N θ‖ ^ 2 * Real.cos θ =
      Real.pi * ∑ n ∈ Finset.range (N - 1), cSeq n * cSeq (n + 1) * q ^ (2 * n + 1) := fun N => by
    have hexp : ∀ θ : ℝ, ‖S N θ‖ ^ 2 * Real.cos θ =
        ∑ n ∈ Finset.range N, ∑ m ∈ Finset.range N,
          cSeq n * cSeq m * q ^ (n + m) * (Real.cos (((n : ℤ) - (m : ℤ) : ℝ) * θ) * Real.cos θ) := fun θ => by
      have hre : ‖S N θ‖ ^ 2 = (S N θ * starRingEnd ℂ (S N θ)).re := by
        rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
      rw [hre, map_sum, Finset.sum_mul, Complex.re_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [Finset.mul_sum, Complex.re_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ => ?_
      have hprod : ((cSeq n : ℂ) * ((q : ℂ) * Complex.exp (Complex.I * θ)) ^ n) *
          starRingEnd ℂ ((cSeq m : ℂ) * ((q : ℂ) * Complex.exp (Complex.I * θ)) ^ m) =
          ((cSeq n * cSeq m * q ^ (n + m) : ℝ) : ℂ) *
            Complex.exp ((((n : ℤ) - (m : ℤ) : ℝ) * θ : ℝ) * Complex.I) := by
        rw [map_mul, map_pow, map_mul, Complex.conj_ofReal, Complex.conj_ofReal,
          ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
          mul_pow, mul_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
        push_cast
        have hqpow : (q : ℂ) ^ n * (q : ℂ) ^ m = (q : ℂ) ^ (n + m) := (pow_add _ _ _).symm
        have hepow : Complex.exp ((n : ℂ) * (Complex.I * (θ : ℂ))) *
            Complex.exp ((m : ℂ) * (-Complex.I * (θ : ℂ))) =
            Complex.exp ((((n : ℂ) - (m : ℂ)) * (θ : ℂ)) * Complex.I) := by
          rw [← Complex.exp_add]; congr 1; ring
        calc _ = (cSeq n : ℂ) * (cSeq m : ℂ) * ((q : ℂ) ^ n * (q : ℂ) ^ m) *
                (Complex.exp ((n : ℂ) * (Complex.I * (θ : ℂ))) *
                 Complex.exp ((m : ℂ) * (-Complex.I * (θ : ℂ)))) := by ring
          _ = _ := by rw [hqpow, hepow]
      rw [hprod, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.exp_ofReal_mul_I_re, zero_mul, sub_zero]; ring
    simp_rw [hexp]
    rw [integral_finset_sum_loc _ _ _ fun n _ => (by fun_prop : Continuous _).continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self]
    have hstep : ∀ n ∈ Finset.range N,
        ∫ θ in Set.Ioo (0 : ℝ) Real.pi,
          ∑ m ∈ Finset.range N, cSeq n * cSeq m * q ^ (n + m) *
            (Real.cos (((n : ℤ) - (m : ℤ) : ℝ) * θ) * Real.cos θ) =
        (if n + 1 < N then cSeq n * cSeq (n + 1) * q ^ (2 * n + 1) * (Real.pi / 2) else 0) +
        (if 1 ≤ n then cSeq n * cSeq (n - 1) * q ^ (2 * n - 1) * (Real.pi / 2) else 0) := by
      intro n hn
      rw [integral_finset_sum_loc _ _ _ fun m _ => (by fun_prop : Continuous _).continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self]
      simp_rw [integral_const_mul, hcos_cos]
      have hn' : n < N := Finset.mem_range.mp hn
      cases n with
      | zero =>
        simp only [show ¬(1 ≤ 0) by omega, ite_false, add_zero]
        by_cases h1 : 1 < N
        · rw [ite_eq_left h1, Finset.sum_eq_single 1]
          · simp
          · intro m _ hm; rw [ite_eq_right (by omega : ¬(0 = m + 1 ∨ m = 0 + 1)), mul_zero]
          · intro hnot; exact absurd (Finset.mem_range.mpr h1) hnot
        · rw [ite_eq_right h1]; refine Finset.sum_eq_zero fun m hm => ?_
          have hm' := Finset.mem_range.mp hm
          rw [ite_eq_right (by omega : ¬(0 = m + 1 ∨ m = 0 + 1)), mul_zero]
      | succ k =>
        have hk_mem : k ∈ Finset.range N := Finset.mem_range.mpr (by omega)
        by_cases h2 : k + 2 < N
        · rw [ite_eq_left h2]
          have hsub : ({k + 2, k} : Finset ℕ) ⊆ Finset.range N := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> exact Finset.mem_range.mpr (by omega)
          rw [← Finset.sum_subset hsub]
          · rw [Finset.sum_pair (by omega : k + 2 ≠ k)]
            simp [show (k + 1) + (k + 2) = 2 * (k + 1) + 1 by omega,
                  show (k + 1) + k = 2 * (k + 1) - 1 by omega]
          · intro m _ hm; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
            by_cases hc : k + 1 = m + 1 ∨ m = k + 1 + 1
            · exfalso; omega
            · rw [ite_eq_right hc, mul_zero]
        · rw [ite_eq_right h2, zero_add, Finset.sum_eq_single k]
          · simp [show (k + 1) + k = 2 * (k + 1) - 1 by omega]
          · intro m hm hmk; have hm' := Finset.mem_range.mp hm
            by_cases hc : k + 1 = m + 1 ∨ m = k + 1 + 1
            · exfalso; omega
            · rw [ite_eq_right hc, mul_zero]
          · intro hnot; exact absurd hk_mem hnot
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib]
    cases N with
    | zero => simp
    | succ M =>
      have h1 : ∑ n ∈ Finset.range (M + 1),
          (if n + 1 < M + 1 then cSeq n * cSeq (n + 1) * q ^ (2 * n + 1) * (Real.pi / 2) else 0) =
          (Real.pi / 2) * ∑ n ∈ Finset.range M, cSeq n * cSeq (n + 1) * q ^ (2 * n + 1) := by
        rw [Finset.sum_range_succ, ite_eq_right (by omega), add_zero, Finset.mul_sum]
        refine Finset.sum_congr rfl fun n hn => by
          rw [ite_eq_left (by have := Finset.mem_range.mp hn; omega)]; ring
      have h2 : ∑ n ∈ Finset.range (M + 1),
          (if 1 ≤ n then cSeq n * cSeq (n - 1) * q ^ (2 * n - 1) * (Real.pi / 2) else 0) =
          (Real.pi / 2) * ∑ n ∈ Finset.range M, cSeq n * cSeq (n + 1) * q ^ (2 * n + 1) := by
        rw [Finset.sum_range_succ', ite_eq_right (by omega), add_zero, Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ => by
          rw [ite_eq_left (by omega : 1 ≤ n + 1), Nat.add_sub_cancel,
            show 2 * (n + 1) - 1 = 2 * n + 1 by omega]; ring
      rw [h1, h2, Nat.add_sub_cancel]; ring
  have hsum_c : Summable (fun n : ℕ => cSeq n * cSeq (n + 1) * q ^ (2 * n + 1)) :=
    Summable.of_norm (cSeq_mul_succ_summable.of_nonneg_of_le (fun _ => norm_nonneg _) fun n => by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hq0 _)]
      exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ hq0 hq1))
  have hlim_R : Tendsto (fun N => Real.pi * ∑ n ∈ Finset.range (N - 1), cSeq n * cSeq (n + 1) * q ^ (2 * n + 1))
      atTop (nhds (Real.pi * ∑' n : ℕ, cSeq n * cSeq (n + 1) * q ^ (2 * n + 1))) :=
    (hsum_c.hasSum.tendsto_sum_nat.comp (tendsto_sub_atTop_nat 1)).const_mul Real.pi
  exact tendsto_nhds_unique (hlim_L.congr hS_int) hlim_R

/-- Power series of `T(2w) / (π (2w)²)` for `0 < w ≤ 1`. -/
theorem Tint_div_pi_sq_in {w : ℝ} (hw0 : 0 < w) (hw1 : w ≤ 1) :
    Tint (2 * w) / (Real.pi * (2 * w) ^ 2) =
      -w + ∑' n : ℕ, cSeq n * (cSeq n + cSeq (n + 1) / 2) * w ^ (2 * n) := by
  have hθ := Tint_div_sq_eq_theta hw0
  have h1 := integral_sqrt_quad_eq_tsum hw0.le hw1
  have h2 := integral_sqrt_quad_cos_eq_tsum hw0.le hw1
  have hsum1 : Summable (fun n : ℕ => cSeq n ^ 2 * w ^ (2 * n)) :=
    cSeq_sq_summable.of_nonneg_of_le (fun _ => by positivity) fun n =>
      mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ hw0.le hw1)
  have hsum2 : Summable (fun n : ℕ => cSeq n * cSeq (n + 1) * w ^ (2 * n + 1)) :=
    Summable.of_norm (cSeq_mul_succ_summable.of_nonneg_of_le
      (fun _ => norm_nonneg _) fun n => by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hw0.le _)]
        exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ hw0.le hw1))
  have hi1 : IntegrableOn (fun θ => Real.sqrt (1 - 2 * w * Real.cos θ + w ^ 2)) (Set.Ioo 0 Real.pi) volume :=
    (Real.continuous_sqrt.comp (by fun_prop)).continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  have hi2 : IntegrableOn (fun θ => Real.sqrt (1 - 2 * w * Real.cos θ + w ^ 2) * Real.cos θ / (2 * w))
      (Set.Ioo 0 Real.pi) volume :=
    (((Real.continuous_sqrt.comp (by fun_prop)).mul Real.continuous_cos).div_const _).continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  have hi3 : IntegrableOn (fun _ : ℝ => w) (Set.Ioo 0 Real.pi) volume :=
    integrableOn_const (hs := measure_Ioo_lt_top.ne)
  have hsplit : Tint (2 * w) / (2 * w) ^ 2 =
      Real.pi * (∑' n : ℕ, cSeq n ^ 2 * w ^ (2 * n)) +
      Real.pi * (∑' n : ℕ, cSeq n * cSeq (n + 1) * w ^ (2 * n + 1)) / (2 * w) -
      Real.pi * w := by
    rw [hθ]
    have heq : (fun θ => Real.sqrt (1 - 2 * w * Real.cos θ + w ^ 2) * (1 + Real.cos θ / (2 * w)) - w) =
        fun θ => Real.sqrt (1 - 2 * w * Real.cos θ + w ^ 2) +
          Real.sqrt (1 - 2 * w * Real.cos θ + w ^ 2) * Real.cos θ / (2 * w) - w := by ext θ; ring
    have hsub1 : ∫ θ in Set.Ioo (0 : ℝ) Real.pi,
        (Real.sqrt (1 - 2 * w * Real.cos θ + w ^ 2) +
          Real.sqrt (1 - 2 * w * Real.cos θ + w ^ 2) * Real.cos θ / (2 * w) - w) =
        (∫ θ in Set.Ioo (0 : ℝ) Real.pi,
          (Real.sqrt (1 - 2 * w * Real.cos θ + w ^ 2) +
            Real.sqrt (1 - 2 * w * Real.cos θ + w ^ 2) * Real.cos θ / (2 * w))) -
        ∫ _θ in Set.Ioo (0 : ℝ) Real.pi, w :=
      integral_sub (μ := volume.restrict (Set.Ioo 0 Real.pi)) (hi1.add hi2) hi3
    have hadd1 : ∫ θ in Set.Ioo (0 : ℝ) Real.pi,
        (Real.sqrt (1 - 2 * w * Real.cos θ + w ^ 2) +
          Real.sqrt (1 - 2 * w * Real.cos θ + w ^ 2) * Real.cos θ / (2 * w)) =
        (∫ θ in Set.Ioo (0 : ℝ) Real.pi, Real.sqrt (1 - 2 * w * Real.cos θ + w ^ 2)) +
        ∫ θ in Set.Ioo (0 : ℝ) Real.pi, Real.sqrt (1 - 2 * w * Real.cos θ + w ^ 2) * Real.cos θ / (2 * w) :=
      integral_add (μ := volume.restrict (Set.Ioo 0 Real.pi)) hi1 hi2
    rw [heq, hsub1, hadd1, integral_div, h1, h2]
    simp [Measure.real_def, Measure.restrict_apply_univ, Real.volume_Ioo, Real.pi_pos.le]
  rw [show Tint (2 * w) / (Real.pi * (2 * w) ^ 2) = (Tint (2 * w) / (2 * w) ^ 2) / Real.pi by
    field_simp [Real.pi_pos.ne', hw0.ne'], hsplit]
  have htsum_eq : (∑' n : ℕ, cSeq n ^ 2 * w ^ (2 * n)) +
      (∑' n : ℕ, cSeq n * cSeq (n + 1) * w ^ (2 * n + 1)) / (2 * w) =
      ∑' n : ℕ, cSeq n * (cSeq n + cSeq (n + 1) / 2) * w ^ (2 * n) := by
    rw [← tsum_div_const, ← hsum1.tsum_add (hsum2.div_const (2 * w))]
    refine tsum_congr fun n => ?_
    rw [pow_succ]; field_simp [hw0.ne']; ring
  rw [← htsum_eq]; field_simp [Real.pi_pos.ne']; ring

/-- Lemma `lem:t` (in-range): `T(2w) / (2w)² ≤ P_*(w)` for `0 < w ≤ 1`. -/
theorem Tint_div_sq_le_Pstar {w : ℝ} (hw0 : 0 < w) (hw1 : w ≤ 1) :
    Tint (2 * w) / (2 * w) ^ 2 ≤ Pstar w := by
  have hser := Tint_div_pi_sq_in hw0 hw1
  have hser1 := Tint_div_pi_sq_in one_pos le_rfl
  rw [mul_one, Tint_two_eq] at hser1
  let a (n : ℕ) : ℝ := cSeq n * (cSeq n + cSeq (n + 1) / 2)
  have ha_pos : ∀ n : ℕ, 0 < a n := cSeq_coeff_pos_in
  have hsum_a : Summable a :=
    (cSeq_sq_summable.add (cSeq_mul_succ_summable.div_const 2)).of_nonneg_of_le (fun n => (ha_pos n).le) fun n => by
      dsimp only [a]; rw [mul_add]
      refine add_le_add (by rw [sq]) ?_
      rw [← mul_div_assoc]
      have hle : cSeq n * cSeq (n + 1) ≤ |cSeq n| * |cSeq (n + 1)| := by
        rw [← abs_mul]; exact le_abs_self _
      exact div_le_div_of_nonneg_right hle (by norm_num : (0 : ℝ) ≤ 2)
  have ha0 : a 0 = 3 / 4 := by simp [a, cSeq, pSeq]; norm_num
  have ha1 : a 1 = 9 / 32 := by simp [a, cSeq, pSeq]; norm_num
  have htail_sum : ∑' n : ℕ, a (n + 2) = TstarC / (4 * Real.pi) - 1 / 32 := by
    have hsplit : ∑' n : ℕ, a n = a 0 + a 1 + ∑' n : ℕ, a (n + 2) := by
      have hsp := hsum_a.sum_add_tsum_nat_add 2
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at hsp
      linarith [hsp]
    have hser1' : TstarC / (Real.pi * 2 ^ 2) = -1 + ∑' n : ℕ, a n := by
      simpa only [a, one_pow, mul_one] using hser1
    have h1 : TstarC / (4 * Real.pi) = -1 + ∑' n : ℕ, a n := by
      have hrew : (4 : ℝ) * Real.pi = Real.pi * 2 ^ 2 := by ring
      rw [hrew]; exact hser1'
    linarith [h1, hsplit, ha0, ha1]
  have hbd_ser : ∑' n : ℕ, a n * w ^ (2 * n) ≤
      a 0 + a 1 * w ^ 2 + w ^ 4 * ∑' n : ℕ, a (n + 2) := by
    have hsum_aw : Summable (fun n : ℕ => a n * w ^ (2 * n)) :=
      hsum_a.of_nonneg_of_le (fun n => mul_nonneg (ha_pos n).le (by positivity))
        fun n => mul_le_of_le_one_right (ha_pos n).le (pow_le_one₀ hw0.le hw1)
    have hsplit : ∑' n : ℕ, a n * w ^ (2 * n) =
        a 0 * w ^ 0 + a 1 * w ^ 2 + ∑' n : ℕ, a (n + 2) * w ^ (2 * (n + 2)) := by
      have := hsum_aw.sum_add_tsum_nat_add 2
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        mul_zero, mul_one] at this
      linarith
    rw [hsplit, pow_zero, mul_one]
    have htail_le : ∑' n : ℕ, a (n + 2) * w ^ (2 * (n + 2)) ≤ w ^ 4 * ∑' n : ℕ, a (n + 2) := by
      rw [← tsum_mul_left]
      exact (hsum_aw.comp_injective (add_left_injective 2)).tsum_le_tsum
        (fun n => by
          have : w ^ (2 * (n + 2)) ≤ w ^ 4 := by
            rw [show 2 * (n + 2) = 4 + 2 * n by omega, pow_add]
            exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ hw0.le hw1)
          nlinarith [ha_pos (n + 2)])
        ((hsum_a.comp_injective (add_left_injective 2)).mul_left (w ^ 4))
    linarith
  have hpi : 0 < Real.pi := Real.pi_pos
  have hmul : Tint (2 * w) / (2 * w) ^ 2 = Real.pi * (-w + ∑' n : ℕ, a n * w ^ (2 * n)) := by
    have hrew : Tint (2 * w) / (Real.pi * (2 * w) ^ 2) = (Tint (2 * w) / (2 * w) ^ 2) / Real.pi := by
      field_simp [hpi.ne', hw0.ne']
    rw [hrew] at hser
    have := (div_eq_iff hpi.ne').mp hser
    rw [this]; ring
  rw [hmul]
  unfold Pstar
  calc Real.pi * (-w + ∑' n : ℕ, a n * w ^ (2 * n))
      ≤ Real.pi * (-w + (a 0 + a 1 * w ^ 2 + w ^ 4 * ∑' n : ℕ, a (n + 2))) :=
        mul_le_mul_of_nonneg_left (by linarith) hpi.le
    _ = Real.pi * (3 / 4 - w + 9 * w ^ 2 / 32) + (TstarC / 4 - Real.pi / 32) * w ^ 4 := by
        rw [ha0, ha1, htail_sum]; field_simp [hpi.ne']; ring

/-- Lemma `lem:t` (out-of-range): `T(2w) ≤ (3π/16) w⁻¹ + (T_* - 3π/16) w⁻³` for `w ≥ 1`. -/
theorem Tint_le_out {w : ℝ} (hw : 1 ≤ w) :
    Tint (2 * w) ≤ (3 * Real.pi / 16) * w⁻¹ + (TstarC - 3 * Real.pi / 16) * w⁻¹ ^ 3 := by
  have hw0 : 0 < w := by linarith
  set q := w⁻¹
  have hq0 : 0 < q := inv_pos.mpr hw0
  have hq1 : q ≤ 1 := inv_le_one_of_one_le₀ hw
  have hu_scale : ∀ θ : ℝ, Real.sqrt (1 - 2 * w * Real.cos θ + w ^ 2) =
      w * Real.sqrt (1 - 2 * q * Real.cos θ + q ^ 2) := fun θ => by
    have hnn : 0 ≤ 1 - 2 * q * Real.cos θ + q ^ 2 := by nlinarith [Real.cos_le_one θ, sq_nonneg (1 - q)]
    have heq : 1 - 2 * w * Real.cos θ + w ^ 2 = w ^ 2 * (1 - 2 * q * Real.cos θ + q ^ 2) := by
      simp only [q]; field_simp [hw0.ne']; ring
    rw [heq, Real.sqrt_mul (sq_nonneg w), Real.sqrt_sq hw0.le]
  have hsum1 : Summable (fun n : ℕ => cSeq n ^ 2 * q ^ (2 * n)) :=
    cSeq_sq_summable.of_nonneg_of_le (fun _ => by positivity) fun n =>
      mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ hq0.le hq1)
  have hsum2 : Summable (fun n : ℕ => cSeq n * cSeq (n + 1) * q ^ (2 * n + 1)) :=
    Summable.of_norm (cSeq_mul_succ_summable.of_nonneg_of_le
      (fun _ => norm_nonneg _) fun n => by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hq0.le _)]
        exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ hq0.le hq1))
  let b (n : ℕ) : ℝ := cSeq (n + 2) * (cSeq (n + 2) + cSeq (n + 1) / 2)
  have hb_pos : ∀ n : ℕ, 0 < b n := cSeq_coeff_pos_out
  have hsum_b : Summable b := by
    have h1 : Summable (fun n : ℕ => cSeq (n + 2) ^ 2) := cSeq_sq_summable.comp_injective (add_left_injective 2)
    have h2 : Summable (fun n : ℕ => |cSeq (n + 1)| * |cSeq (n + 2)|) :=
      cSeq_mul_succ_summable.comp_injective Nat.succ_injective
    exact (h1.add (h2.div_const 2)).of_nonneg_of_le (fun n => (hb_pos n).le) fun n => by
      dsimp only [b]; rw [mul_add]
      refine add_le_add (by rw [sq]) ?_
      rw [← mul_div_assoc]
      have hle : cSeq (n + 2) * cSeq (n + 1) ≤ |cSeq (n + 1)| * |cSeq (n + 2)| := by
        rw [mul_comm (cSeq (n + 2)), ← abs_mul]; exact le_abs_self _
      exact div_le_div_of_nonneg_right hle (by norm_num : (0 : ℝ) ≤ 2)
  have hser : Tint (2 * w) / (Real.pi * (2 * w) ^ 2) =
      w * ∑' n : ℕ, b n * q ^ (2 * (n + 2)) := by
    have hθ := Tint_div_sq_eq_theta hw0
    simp_rw [hu_scale] at hθ
    have h1 := integral_sqrt_quad_eq_tsum hq0.le hq1
    have h2 := integral_sqrt_quad_cos_eq_tsum hq0.le hq1
    have hi1 : IntegrableOn (fun θ => w * Real.sqrt (1 - 2 * q * Real.cos θ + q ^ 2)) (Set.Ioo 0 Real.pi) volume :=
      (continuous_const.mul (Real.continuous_sqrt.comp (by fun_prop))).continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
    have hi2 : IntegrableOn (fun θ => Real.sqrt (1 - 2 * q * Real.cos θ + q ^ 2) * Real.cos θ / 2)
        (Set.Ioo 0 Real.pi) volume :=
      (((Real.continuous_sqrt.comp (by fun_prop)).mul Real.continuous_cos).div_const _).continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
    have hi3 : IntegrableOn (fun _ : ℝ => w) (Set.Ioo 0 Real.pi) volume :=
      integrableOn_const (hs := measure_Ioo_lt_top.ne)
    have hrew : (fun θ => w * Real.sqrt (1 - 2 * q * Real.cos θ + q ^ 2) * (1 + Real.cos θ / (2 * w)) - w) =
        fun θ => w * Real.sqrt (1 - 2 * q * Real.cos θ + q ^ 2) +
          Real.sqrt (1 - 2 * q * Real.cos θ + q ^ 2) * Real.cos θ / 2 - w := by
      ext θ; field_simp [hw0.ne']
    have hsub1 : ∫ θ in Set.Ioo (0 : ℝ) Real.pi,
        (w * Real.sqrt (1 - 2 * q * Real.cos θ + q ^ 2) +
          Real.sqrt (1 - 2 * q * Real.cos θ + q ^ 2) * Real.cos θ / 2 - w) =
        (∫ θ in Set.Ioo (0 : ℝ) Real.pi,
          (w * Real.sqrt (1 - 2 * q * Real.cos θ + q ^ 2) +
            Real.sqrt (1 - 2 * q * Real.cos θ + q ^ 2) * Real.cos θ / 2)) -
        ∫ _θ in Set.Ioo (0 : ℝ) Real.pi, w :=
      integral_sub (μ := volume.restrict (Set.Ioo 0 Real.pi)) (hi1.add hi2) hi3
    have hadd1 : ∫ θ in Set.Ioo (0 : ℝ) Real.pi,
        (w * Real.sqrt (1 - 2 * q * Real.cos θ + q ^ 2) +
          Real.sqrt (1 - 2 * q * Real.cos θ + q ^ 2) * Real.cos θ / 2) =
        (∫ θ in Set.Ioo (0 : ℝ) Real.pi, w * Real.sqrt (1 - 2 * q * Real.cos θ + q ^ 2)) +
        ∫ θ in Set.Ioo (0 : ℝ) Real.pi, Real.sqrt (1 - 2 * q * Real.cos θ + q ^ 2) * Real.cos θ / 2 :=
      integral_add (μ := volume.restrict (Set.Ioo 0 Real.pi)) hi1 hi2
    rw [hrew, hsub1, hadd1, integral_const_mul, integral_div, h1, h2] at hθ
    simp only [integral_const, Measure.real_def, Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero,
      ENNReal.toReal_ofReal Real.pi_pos.le, smul_eq_mul] at hθ
    have hs1_split : ∑' n : ℕ, cSeq n ^ 2 * q ^ (2 * n) =
        1 + cSeq 1 ^ 2 * q ^ 2 + ∑' n : ℕ, cSeq (n + 2) ^ 2 * q ^ (2 * (n + 2)) := by
      have hsp := hsum1.sum_add_tsum_nat_add 2
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        mul_zero, pow_zero, mul_one] at hsp
      rw [show cSeq 0 = 1 from rfl, one_pow] at hsp
      linarith [hsp]
    have hs2_split : ∑' n : ℕ, cSeq n * cSeq (n + 1) * q ^ (2 * n + 1) =
        cSeq 0 * cSeq 1 * q + ∑' n : ℕ, cSeq (n + 1) * cSeq (n + 2) * q ^ (2 * (n + 1) + 1) := by
      have := hsum2.sum_add_tsum_nat_add 1
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        mul_zero, pow_one] at this
      linarith
    have hc1 : cSeq 1 = -1 / 2 := by simp [cSeq, pSeq]; norm_num
    have hc0 : cSeq 0 = 1 := rfl
    have hcomb : w * (∑' n : ℕ, cSeq (n + 2) ^ 2 * q ^ (2 * (n + 2))) +
        (∑' n : ℕ, cSeq (n + 1) * cSeq (n + 2) * q ^ (2 * (n + 1) + 1)) / 2 =
        w * ∑' n : ℕ, b n * q ^ (2 * (n + 2)) := by
      have hs1' : Summable (fun n : ℕ => w * (cSeq (n + 2) ^ 2 * q ^ (2 * (n + 2)))) :=
        (hsum1.comp_injective (add_left_injective 2)).mul_left w
      have hs2' : Summable (fun n : ℕ => cSeq (n + 1) * cSeq (n + 2) * q ^ (2 * (n + 1) + 1) / 2) :=
        (hsum2.comp_injective Nat.succ_injective).div_const 2
      rw [← tsum_mul_left, ← tsum_div_const, ← hs1'.tsum_add hs2', ← tsum_mul_left]
      refine tsum_congr fun n => ?_
      dsimp only [b]
      have hqrel : q ^ (2 * (n + 1) + 1) = w * q ^ (2 * (n + 2)) := by
        have : q ^ (2 * (n + 2)) = q * q ^ (2 * (n + 1) + 1) := by
          rw [show 2 * (n + 2) = 1 + (2 * (n + 1) + 1) by omega, pow_add, pow_one]
        rw [this]; simp only [q]; field_simp [hw0.ne']
      rw [hqrel]; ring
    have hcancel : w * (cSeq 1 ^ 2 * q ^ 2) + cSeq 0 * cSeq 1 * q / 2 = 0 := by
      rw [hc0, hc1]; simp only [q]; field_simp [hw0.ne']; ring
    have hstep : Tint (2 * w) / (2 * w) ^ 2 = Real.pi * (w * ∑' n : ℕ, b n * q ^ (2 * (n + 2))) := by
      rw [hθ, hs1_split, hs2_split]
      linear_combination Real.pi * hcancel + Real.pi * hcomb
    rw [show Tint (2 * w) / (Real.pi * (2 * w) ^ 2) = (Tint (2 * w) / (2 * w) ^ 2) / Real.pi by
      field_simp [Real.pi_pos.ne', hw0.ne'], hstep, mul_div_cancel_left₀ _ Real.pi_pos.ne']
  have hb0 : b 0 = 3 / 64 := by simp [b, cSeq, pSeq]; norm_num
  have hsum_bq : Summable (fun n : ℕ => b n * q ^ (2 * (n + 2))) :=
    hsum_b.of_nonneg_of_le (fun n => mul_nonneg (hb_pos n).le (by positivity))
      fun n => mul_le_of_le_one_right (hb_pos n).le (pow_le_one₀ hq0.le hq1)
  have htail_one : ∑' n : ℕ, b (n + 1) = TstarC / (4 * Real.pi) - 3 / 64 := by
    have h1 : TstarC / (4 * Real.pi) = ∑' n : ℕ, b n := by
      have hc0 : cSeq 0 = 1 := rfl
      have hc1 : cSeq 1 = -1 / 2 := by simp [cSeq, pSeq]; norm_num
      have h1a := integral_sqrt_quad_eq_tsum (q := 1) zero_le_one le_rfl
      have h2a := integral_sqrt_quad_cos_eq_tsum (q := 1) zero_le_one le_rfl
      have hθ1 := Tint_div_sq_eq_theta (w := 1) one_pos
      rw [mul_one, Tint_two_eq] at hθ1
      have hi1 : IntegrableOn (fun θ => Real.sqrt (1 - 2 * Real.cos θ + 1)) (Set.Ioo 0 Real.pi) volume :=
        (Real.continuous_sqrt.comp (by fun_prop)).continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
      have hi2 : IntegrableOn (fun θ => Real.sqrt (1 - 2 * Real.cos θ + 1) * Real.cos θ / 2)
          (Set.Ioo 0 Real.pi) volume :=
        (((Real.continuous_sqrt.comp (by fun_prop)).mul Real.continuous_cos).div_const _).continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
      have hi3 : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.Ioo 0 Real.pi) volume :=
        integrableOn_const (hs := measure_Ioo_lt_top.ne)
      have hθ1' : TstarC / 2 ^ 2 = ∫ θ in Set.Ioo (0 : ℝ) Real.pi,
          (Real.sqrt (1 - 2 * Real.cos θ + 1) +
            Real.sqrt (1 - 2 * Real.cos θ + 1) * Real.cos θ / 2 - 1) := by
        rw [hθ1]; refine setIntegral_congr_fun measurableSet_Ioo fun θ _ => by ring
      have hsub1 : ∫ θ in Set.Ioo (0 : ℝ) Real.pi,
          (Real.sqrt (1 - 2 * Real.cos θ + 1) +
            Real.sqrt (1 - 2 * Real.cos θ + 1) * Real.cos θ / 2 - 1) =
          (∫ θ in Set.Ioo (0 : ℝ) Real.pi,
            (Real.sqrt (1 - 2 * Real.cos θ + 1) +
              Real.sqrt (1 - 2 * Real.cos θ + 1) * Real.cos θ / 2)) -
          ∫ _θ in Set.Ioo (0 : ℝ) Real.pi, (1 : ℝ) :=
        integral_sub (μ := volume.restrict (Set.Ioo 0 Real.pi)) (hi1.add hi2) hi3
      have hadd1 : ∫ θ in Set.Ioo (0 : ℝ) Real.pi,
          (Real.sqrt (1 - 2 * Real.cos θ + 1) +
            Real.sqrt (1 - 2 * Real.cos θ + 1) * Real.cos θ / 2) =
          (∫ θ in Set.Ioo (0 : ℝ) Real.pi, Real.sqrt (1 - 2 * Real.cos θ + 1)) +
          ∫ θ in Set.Ioo (0 : ℝ) Real.pi, Real.sqrt (1 - 2 * Real.cos θ + 1) * Real.cos θ / 2 :=
        integral_add (μ := volume.restrict (Set.Ioo 0 Real.pi)) hi1 hi2
      rw [hsub1, hadd1, integral_div] at hθ1'
      have h1a' : ∫ θ in Set.Ioo (0 : ℝ) Real.pi, Real.sqrt (1 - 2 * Real.cos θ + 1) =
          Real.pi * ∑' n : ℕ, cSeq n ^ 2 := by simpa using h1a
      have h2a' : ∫ θ in Set.Ioo (0 : ℝ) Real.pi, Real.sqrt (1 - 2 * Real.cos θ + 1) * Real.cos θ =
          Real.pi * ∑' n : ℕ, cSeq n * cSeq (n + 1) := by simpa using h2a
      rw [h1a', h2a'] at hθ1'
      simp only [integral_const, Measure.real_def, Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero,
        ENNReal.toReal_ofReal Real.pi_pos.le, smul_eq_mul, mul_one] at hθ1'
      have hs1_1 : Summable (fun n : ℕ => cSeq n ^ 2) := cSeq_sq_summable
      have hs2_1 : Summable (fun n : ℕ => cSeq n * cSeq (n + 1)) :=
        Summable.of_norm (cSeq_mul_succ_summable.congr fun n => by rw [Real.norm_eq_abs, abs_mul])
      have sp1 := hs1_1.sum_add_tsum_nat_add 2
      have sp2 := hs2_1.sum_add_tsum_nat_add 1
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at sp1 sp2
      have hb_eq : (∑' n : ℕ, cSeq (n + 2) ^ 2) + (∑' n : ℕ, cSeq (n + 1) * cSeq (n + 2)) / 2 =
          ∑' n : ℕ, b n := by
        have hs1' : Summable (fun n : ℕ => cSeq (n + 2) ^ 2) := hs1_1.comp_injective (add_left_injective 2)
        have hs2' : Summable (fun n : ℕ => cSeq (n + 1) * cSeq (n + 2) / 2) :=
          (hs2_1.comp_injective Nat.succ_injective).div_const 2
        rw [← tsum_div_const, ← hs1'.tsum_add hs2']
        exact tsum_congr fun n => by dsimp only [b]; ring
      rw [hc0, hc1] at sp1 sp2
      have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
      field_simp [hpi] at hθ1' ⊢
      rw [← sp1, ← sp2] at hθ1'
      linear_combination hθ1' + 4 * Real.pi * hb_eq
    have hsp := hsum_b.sum_add_tsum_nat_add 1
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at hsp
    linarith [h1, hsp, hb0]
  have hbd : ∑' n : ℕ, b n * q ^ (2 * (n + 2)) ≤ b 0 * q ^ 4 + q ^ 6 * ∑' n : ℕ, b (n + 1) := by
    have hsp := hsum_bq.sum_add_tsum_nat_add 1
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at hsp
    rw [← hsp, show (2 * 2 : ℕ) = 4 by norm_num]
    have htail_le : ∑' n : ℕ, b (n + 1) * q ^ (2 * (n + 1 + 2)) ≤ q ^ 6 * ∑' n : ℕ, b (n + 1) := by
      rw [← tsum_mul_left]
      exact (hsum_bq.comp_injective Nat.succ_injective).tsum_le_tsum
        (fun n => by
          have : q ^ (2 * (n + 1 + 2)) ≤ q ^ 6 := by
            rw [show 2 * (n + 1 + 2) = 6 + 2 * n by omega, pow_add]
            exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ hq0.le hq1)
          nlinarith [hb_pos (n + 1)])
        ((hsum_b.comp_injective Nat.succ_injective).mul_left (q ^ 6))
    linarith
  have hpi : 0 < Real.pi := Real.pi_pos
  have hmul : Tint (2 * w) = 4 * Real.pi * w ^ 3 * ∑' n : ℕ, b n * q ^ (2 * (n + 2)) := by
    have := congr_arg ((Real.pi * (2 * w) ^ 2) * ·) hser
    field_simp [hpi.ne', hw0.ne'] at this ⊢; linarith
  rw [hmul]
  calc 4 * Real.pi * w ^ 3 * ∑' n : ℕ, b n * q ^ (2 * (n + 2))
      ≤ 4 * Real.pi * w ^ 3 * (b 0 * q ^ 4 + q ^ 6 * ∑' n : ℕ, b (n + 1)) :=
        mul_le_mul_of_nonneg_left hbd (by positivity)
    _ = (3 * Real.pi / 16) * q + (TstarC - 3 * Real.pi / 16) * q ^ 3 := by
        rw [hb0, htail_one]; simp only [q]; field_simp [hpi.ne', hw0.ne']; ring

end DirichletHalfOrder
