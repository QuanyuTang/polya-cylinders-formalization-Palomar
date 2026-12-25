module

public import Mathlib
public import NeumannHalfOrder.Defs
public import NeumannHalfOrder.Cosine
public import NeumannHalfOrder.Constants
public import NeumannHalfOrder.Spectral

/-!
# Intervals and the strict Neumann half-order Riesz bound in dimension 1

This module formalizes Section 6 (`cor:interval`, `thm:half`):
* `cosFun_weak_endpoint`: Lemma `lem:endpoint` on `(0, ℓ)`.
* `interval_eigenbasis`: `NeumannEigenbasis (Ioo a b)` with eigenvalues `(π r / (b - a))²`
  (Corollary `cor:interval`).
* `interval_rieszMean_gt`: `R_{(a, b)}(L) > (b - a) L / 4` (Lemma `lem:left`).
* `components_1d`: every nonempty bounded Lipschitz open set `Ω ⊂ ℝ¹` is a finite union of
  pairwise disjoint bounded open intervals (Lemma `lem:components` for `d = 1`).
* `half_order_dim_one`: Theorem `thm:half` for `d = 1`.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Real InnerProductSpace BigOperators Topology

namespace NeumannHalfOrder

/-- Lemma `lem:endpoint`: for every `v ∈ H¹((0, ℓ))` with weak derivative `v'` and every `r ∈ ℕ`,
`∫_0^ℓ c_r'(t) v'(t) dt = ν_r ∫_0^ℓ c_r(t) v(t) dt`. -/
theorem cosFun_weak_endpoint {ℓ : ℝ} (hℓ : 0 < ℓ) {r : ℕ}
    {v v' : ℝ → ℂ}
    (hv : MemLp v 2 (volume.restrict (Set.Ioo 0 ℓ)))
    (hv' : MemLp v' 2 (volume.restrict (Set.Ioo 0 ℓ)))
    (hweak : ∀ ψ : ℝ → ℂ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ Set.Ioo 0 ℓ →
      ∫ t in Set.Ioo 0 ℓ, v t * deriv ψ t = - ∫ t in Set.Ioo 0 ℓ, v' t * ψ t) :
    ∫ t in Set.Ioo 0 ℓ, (cosFunDeriv ℓ r t : ℂ) * v' t =
      (cosEig ℓ r : ℂ) * ∫ t in Set.Ioo 0 ℓ, (cosFun ℓ r t : ℂ) * v t := by
  by_cases hr : r = 0
  · subst hr; simp [cosFunDeriv, cosEig]
  obtain ⟨β, hβ_smooth, hβ_bd, hβ_zero, hβ_one⟩ := exists_smooth_step
  set g : ℝ → ℝ := cosFunDeriv ℓ r
  set g' : ℝ → ℝ := fun t => - cosEig ℓ r * cosFun ℓ r t
  have hg_deriv : ∀ t, HasDerivAt g (g' t) t := fun t => hasDerivAt_cosFunDeriv r t
  have hg_cont : Continuous g := continuous_cosFunDeriv ℓ r
  have hg'_cont : Continuous g' := continuous_const.mul (continuous_cosFun ℓ r)
  have hg_smooth : ContDiff ℝ (⊤ : ℕ∞) g := by
    have heq : g = fun t => -Real.sqrt (2 / ℓ) * (Real.pi * (r : ℝ) / ℓ) *
        Real.sin (Real.pi * (r : ℝ) * t / ℓ) := by
      ext t; simp [g, cosFunDeriv, hr]
    rw [heq]
    exact contDiff_const.mul (Real.contDiff_sin.comp
      ((contDiff_const.mul contDiff_id).div_const ℓ))
  -- For `ε_n = ℓ / (4 (n + 2))`, let `χ_n(t) = β(t/ε_n) β((ℓ - t)/ε_n)` and `ψ_n = χ_n g`.
  let eps : ℕ → ℝ := fun n => ℓ / (4 * ((n : ℝ) + 2))
  have heps_pos : ∀ n, 0 < eps n := fun n => by positivity
  have heps_lt : ∀ n, eps n < ℓ / 4 := fun n => by
    dsimp [eps]; exact div_lt_div_of_pos_left hℓ (by positivity) (by linarith)
  have heps_tend : Tendsto eps atTop (𝓝 0) := by
    dsimp [eps]
    have : Tendsto (fun n : ℕ => 4 * ((n : ℝ) + 2)) atTop atTop :=
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop (by norm_num)
    exact tendsto_const_nhds.div_atTop this
  let χ : ℕ → ℝ → ℝ := fun n t => β (t / eps n) * β ((ℓ - t) / eps n)
  let ψ : ℕ → ℝ → ℂ := fun n t => ((χ n t * g t : ℝ) : ℂ)
  have hχ_eq_one : ∀ n t, 2 * eps n ≤ t → t ≤ ℓ - 2 * eps n → χ n t = 1 := by
    intro n t h1 h2
    have hε := heps_pos n
    simp only [χ, hβ_one (t / eps n) ((le_div_iff₀ hε).mpr (by linarith)),
      hβ_one ((ℓ - t) / eps n) ((le_div_iff₀ hε).mpr (by linarith)), mul_one]
  have hχ_zero_left : ∀ n t, t ≤ eps n → χ n t = 0 := by
    intro n t h1
    have hε := heps_pos n
    simp only [χ, hβ_zero (t / eps n) ((div_le_one hε).mpr h1), zero_mul]
  have hχ_zero_right : ∀ n t, ℓ - eps n ≤ t → χ n t = 0 := by
    intro n t h1
    have hε := heps_pos n
    simp only [χ, hβ_zero ((ℓ - t) / eps n) ((div_le_one hε).mpr (by linarith)), mul_zero]
  have hψ_id : ∀ n : ℕ,
      ∫ t in Set.Ioo 0 ℓ, (χ n t * g t : ℝ) * v' t =
        - ∫ t in Set.Ioo 0 ℓ, v t * deriv (ψ n) t := by
    intro n
    have hε := heps_pos n
    have hlt := heps_lt n
    have hχ_smooth : ContDiff ℝ (⊤ : ℕ∞) (χ n) :=
      (hβ_smooth.comp (contDiff_id.div_const _)).mul
        (hβ_smooth.comp ((contDiff_const.sub contDiff_id).div_const _))
    have hψ_smooth : ContDiff ℝ (⊤ : ℕ∞) (ψ n) :=
      Complex.ofRealCLM.contDiff.comp (hχ_smooth.mul hg_smooth)
    have hψ_tsupp : tsupport (ψ n) ⊆ Set.Ioo 0 ℓ := by
      refine (closure_minimal (fun t ht => ?_) isClosed_Icc).trans
        (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩ : Set.Icc (eps n) (ℓ - eps n) ⊆ Set.Ioo 0 ℓ)
      simp only [Function.mem_support, ψ, ne_eq, Complex.ofReal_eq_zero, mul_eq_zero, not_or] at ht
      constructor
      · by_contra h1; push Not at h1; exact ht.1 (hχ_zero_left n t h1.le)
      · by_contra h2; push Not at h2; exact ht.1 (hχ_zero_right n t h2.le)
    have hψ_supp : HasCompactSupport (ψ n) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := eps n) (b := ℓ - eps n))
        ((subset_tsupport (ψ n)).trans (by
          refine (closure_minimal (fun t ht => ?_) isClosed_Icc)
          simp only [Function.mem_support, ψ, ne_eq, Complex.ofReal_eq_zero, mul_eq_zero, not_or] at ht
          exact ⟨by by_contra h1; push Not at h1; exact ht.1 (hχ_zero_left n t h1.le),
            by by_contra h2; push Not at h2; exact ht.1 (hχ_zero_right n t h2.le)⟩))
    have hw := hweak (ψ n) hψ_smooth hψ_supp hψ_tsupp
    have heq := congr_arg Neg.neg hw
    simp only [neg_neg] at heq
    rw [heq]
    exact integral_congr_ae (Eventually.of_forall fun t => by simp [ψ, mul_comm])
  -- Pass to the limit `n → ∞` using Dominated Convergence on `(0, ℓ)`!
  -- Both `χ_n g` and `(χ_n g)' = χ_n g' + χ_n' g` are uniformly bounded on `(0, ℓ)`
  -- (since `|g(t)| ≤ 2 ε ‖g'‖_∞` on the boundary strips and `|χ_n'| ≤ 2 ‖β'‖_∞ / ε`)
  -- and converge pointwise to `g` and `g'` on `(0, ℓ)`.
  have hMβ : ∃ Mβ : ℝ, 0 ≤ Mβ ∧ ∀ t ∈ Set.Icc (1 : ℝ) 2, |deriv β t| ≤ Mβ := by
    have hd_cont : Continuous (deriv β) :=
      (hβ_smooth.continuous_deriv (by simp))
    obtain ⟨t0, _, ht0⟩ := (isCompact_Icc (a := (1 : ℝ)) (b := 2)).exists_isMaxOn
      ⟨1, le_rfl, by norm_num⟩ hd_cont.abs.continuousOn
    exact ⟨|deriv β t0|, abs_nonneg _, fun t ht => ht0 ht⟩
  obtain ⟨Mβ, hMβ_nn, hMβ⟩ := hMβ
  have hMβ_all : ∀ t : ℝ, |deriv β t| ≤ Mβ := by
    intro t
    by_cases ht1 : t < 1
    · have : deriv β =ᶠ[𝓝 t] 0 := by
        filter_upwards [gt_mem_nhds ht1] with s hs
        exact (hasDerivAt_const s (0 : ℝ) |>.congr_of_eventuallyEq
          (by filter_upwards [gt_mem_nhds hs] with u hu; exact hβ_zero u hu.le)).deriv
      simp [this.self_of_nhds, hMβ_nn]
    · by_cases ht2 : 2 < t
      · have : deriv β =ᶠ[𝓝 t] 0 := by
          filter_upwards [lt_mem_nhds ht2] with s hs
          exact (hasDerivAt_const s (1 : ℝ) |>.congr_of_eventuallyEq
            (by filter_upwards [lt_mem_nhds hs] with u hu; exact hβ_one u hu.le)).deriv
        simp [this.self_of_nhds, hMβ_nn]
      · exact hMβ t ⟨le_of_not_gt ht1, le_of_not_gt ht2⟩
  set Mg : ℝ := Real.sqrt (2 / ℓ) * (Real.pi * (r : ℝ) / ℓ)
  set Mg' : ℝ := cosEig ℓ r * Real.sqrt (2 / ℓ)
  have hMg_bd : ∀ t, |g t| ≤ Mg := fun t => by
    simp only [g, cosFunDeriv, hr, ↓reduceIte, Mg]
    rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)
  have hMg'_bd : ∀ t, |g' t| ≤ Mg' := fun t => by
    simp only [g', cosFun, hr, ↓reduceIte, Mg']
    have heig : 0 ≤ cosEig ℓ r := sq_nonneg _
    rw [abs_mul, abs_neg, abs_of_nonneg heig, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.abs_cos_le_one _)) heig
  have hg_strip_left : ∀ t : ℝ, 0 ≤ t → |g t| ≤ Mg' * t := fun t ht => by
    have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := g) (f' := g')
      (s := Set.Icc 0 t) (fun x _ => (hg_deriv x).hasDerivWithinAt)
      (fun x _ => by simpa [Real.norm_eq_abs] using hMg'_bd x) (convex_Icc 0 t)
      ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩
    simpa [g, cosFunDeriv_zero, Real.norm_eq_abs, abs_of_nonneg ht] using this
  have hg_strip_right : ∀ t : ℝ, t ≤ ℓ → |g t| ≤ Mg' * (ℓ - t) := fun t ht => by
    have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := g) (f' := g')
      (s := Set.Icc t ℓ) (fun x _ => (hg_deriv x).hasDerivWithinAt)
      (fun x _ => by simpa [Real.norm_eq_abs] using hMg'_bd x) (convex_Icc t ℓ)
      ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩
    simpa [g, cosFunDeriv_self hℓ, Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ht)] using this
  -- Apply DCT to both sides!
  have : IsFiniteMeasure (volume.restrict (Set.Ioo 0 ℓ)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioo_lt_top⟩
  have hv_int : IntegrableOn v (Set.Ioo 0 ℓ) volume :=
    hv.integrable one_le_two
  have hv'_int : IntegrableOn v' (Set.Ioo 0 ℓ) volume :=
    hv'.integrable one_le_two
  have hLHS : Tendsto (fun n : ℕ => ∫ t in Set.Ioo 0 ℓ, ((χ n t * g t : ℝ) : ℂ) * v' t)
      atTop (𝓝 (∫ t in Set.Ioo 0 ℓ, (g t : ℂ) * v' t)) := by
    refine tendsto_integral_of_dominated_convergence (fun t => Mg * ‖v' t‖) ?_ ?_ ?_ ?_
    · intro n
      refine (Continuous.aestronglyMeasurable ?_).mul hv'.aestronglyMeasurable
      exact Complex.continuous_ofReal.comp
        (((hβ_smooth.continuous.comp (continuous_id.div_const _)).mul
          (hβ_smooth.continuous.comp ((continuous_const.sub continuous_id).div_const _))).mul hg_cont)
    · exact hv'_int.norm.const_mul Mg
    · intro n
      filter_upwards with t
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
      have hχ_bd : |χ n t| ≤ 1 := by
        have h1 := hβ_bd (t / eps n); have h2 := hβ_bd ((ℓ - t) / eps n)
        rw [abs_of_nonneg (mul_nonneg h1.1 h2.1)]
        exact (mul_le_mul_of_nonneg_left h2.2 h1.1).trans (by linarith [h1.2])
      exact mul_le_mul_of_nonneg_right (by nlinarith [hMg_bd t, abs_nonneg (g t)]) (norm_nonneg _)
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      refine tendsto_const_nhds.congr' ?_
      have h1 : ∀ᶠ n in atTop, 2 * eps n ≤ t := by
        have := (heps_tend.const_mul 2).eventually (ge_mem_nhds (by linarith [ht.1] : (2 : ℝ) * 0 < t))
        exact this
      have h2 : ∀ᶠ n in atTop, t ≤ ℓ - 2 * eps n := by
        have := (heps_tend.const_mul 2).eventually (ge_mem_nhds (by linarith [ht.2] : (2 : ℝ) * 0 < ℓ - t))
        filter_upwards [this] with n hn; linarith
      filter_upwards [h1, h2] with n hn1 hn2
      simp [hχ_eq_one n t hn1 hn2]
  have hRHS : Tendsto (fun n : ℕ => - ∫ t in Set.Ioo 0 ℓ, v t * deriv (ψ n) t)
      atTop (𝓝 (- ∫ t in Set.Ioo 0 ℓ, v t * (g' t : ℂ))) := by
    refine Tendsto.neg ?_
    refine tendsto_integral_of_dominated_convergence (fun t => ((1 + 4 * Mβ) * Mg') * ‖v t‖) ?_ ?_ ?_ ?_
    · intro n
      refine hv.aestronglyMeasurable.mul ?_
      have hψ_smooth : ContDiff ℝ (⊤ : ℕ∞) (ψ n) :=
        Complex.ofRealCLM.contDiff.comp
          (((hβ_smooth.comp (contDiff_id.div_const _)).mul
            (hβ_smooth.comp ((contDiff_const.sub contDiff_id).div_const _))).mul hg_smooth)
      exact (hψ_smooth.continuous_deriv (by simp)).aestronglyMeasurable
    · exact hv_int.norm.const_mul _
    · intro n
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      rw [norm_mul, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      -- Compute `deriv (ψ n) t = (deriv (χ n) t * g t + χ n t * g' t : ℂ)`.
      have hε := heps_pos n
      have hderiv_χ : HasDerivAt (χ n)
          ((deriv β (t / eps n) * (eps n)⁻¹) * β ((ℓ - t) / eps n) +
           β (t / eps n) * (deriv β ((ℓ - t) / eps n) * (-(eps n)⁻¹))) t := by
        have hb1 : HasDerivAt (fun s => β (s / eps n)) (deriv β (t / eps n) * (eps n)⁻¹) t := by
          have h := ((hβ_smooth.differentiable (by simp) (t / eps n)).hasDerivAt).comp t
            ((hasDerivAt_id t).div_const (eps n))
          simpa [Function.comp_def, div_eq_mul_inv] using h
        have hb2 : HasDerivAt (fun s => β ((ℓ - s) / eps n))
            (deriv β ((ℓ - t) / eps n) * (-(eps n)⁻¹)) t := by
          have h := ((hβ_smooth.differentiable (by simp) ((ℓ - t) / eps n)).hasDerivAt).comp t
            (((hasDerivAt_const t ℓ).sub (hasDerivAt_id t)).div_const (eps n))
          simpa [Function.comp_def, div_eq_mul_inv] using h
        exact hb1.mul hb2
      have hderiv_ψ : deriv (ψ n) t = ((deriv (χ n) t * g t + χ n t * g' t : ℝ) : ℂ) := by
        have h := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hderiv_χ.mul (hg_deriv t)))
        change deriv (⇑Complex.ofRealCLM ∘ (χ n * g)) t = _
        rw [h.deriv, hderiv_χ.deriv]; simp [Complex.ofRealCLM_apply]
      rw [hderiv_ψ, Complex.norm_real, Real.norm_eq_abs]
      have hterm2 : |χ n t * g' t| ≤ Mg' := by
        have h1 := hβ_bd (t / eps n); have h2 := hβ_bd ((ℓ - t) / eps n)
        rw [abs_mul, abs_of_nonneg (mul_nonneg h1.1 h2.1)]
        have hχ1 : χ n t ≤ 1 := (mul_le_mul_of_nonneg_left h2.2 h1.1).trans (by linarith [h1.2])
        nlinarith [hMg'_bd t, abs_nonneg (g' t)]
      have hMg'_nn : 0 ≤ Mg' := mul_nonneg (sq_nonneg _) (Real.sqrt_nonneg _)
      have hterm1 : |deriv (χ n) t * g t| ≤ 4 * Mβ * Mg' := by
        rw [hderiv_χ.deriv, abs_mul]
        have h1_part : |(deriv β (t / eps n) * (eps n)⁻¹) * β ((ℓ - t) / eps n) * g t| ≤ 2 * Mβ * Mg' := by
          by_cases hgt : 2 * eps n < t
          · have : deriv β (t / eps n) = 0 := by
              have h2 : 2 < t / eps n := (lt_div_iff₀ hε).mpr hgt
              exact (hasDerivAt_const (t / eps n) (1 : ℝ) |>.congr_of_eventuallyEq
                (by filter_upwards [lt_mem_nhds h2] with u hu; exact hβ_one u hu.le)).deriv
            rw [this]; simp; positivity
          · push Not at hgt
            calc |(deriv β (t / eps n) * (eps n)⁻¹) * β ((ℓ - t) / eps n) * g t|
                = |deriv β (t / eps n)| * (eps n)⁻¹ * |β ((ℓ - t) / eps n)| * |g t| := by
                  simp [abs_mul, abs_of_pos hε]
              _ ≤ Mβ * (eps n)⁻¹ * 1 * (Mg' * (2 * eps n)) := by
                  gcongr
                  · exact hMβ_all _
                  · rw [abs_of_nonneg (hβ_bd _).1]; exact (hβ_bd _).2
                  · exact (hg_strip_left t ht.1.le).trans (mul_le_mul_of_nonneg_left hgt hMg'_nn)
              _ = 2 * Mβ * Mg' := by field_simp [hε.ne']
        have h2_part : |β (t / eps n) * (deriv β ((ℓ - t) / eps n) * (-(eps n)⁻¹)) * g t| ≤ 2 * Mβ * Mg' := by
          by_cases hlt' : t < ℓ - 2 * eps n
          · have : deriv β ((ℓ - t) / eps n) = 0 := by
              have h2 : 2 < (ℓ - t) / eps n := (lt_div_iff₀ hε).mpr (by linarith)
              exact (hasDerivAt_const ((ℓ - t) / eps n) (1 : ℝ) |>.congr_of_eventuallyEq
                (by filter_upwards [lt_mem_nhds h2] with u hu; exact hβ_one u hu.le)).deriv
            rw [this]; simp; positivity
          · push Not at hlt'
            calc |β (t / eps n) * (deriv β ((ℓ - t) / eps n) * (-(eps n)⁻¹)) * g t|
                = |β (t / eps n)| * |deriv β ((ℓ - t) / eps n)| * (eps n)⁻¹ * |g t| := by
                  simp only [abs_mul, abs_neg, abs_inv, abs_of_pos hε]; ring
              _ ≤ 1 * Mβ * (eps n)⁻¹ * (Mg' * (2 * eps n)) := by
                  gcongr
                  · rw [abs_of_nonneg (hβ_bd _).1]; exact (hβ_bd _).2
                  · exact hMβ_all _
                  · exact (hg_strip_right t ht.2.le).trans (mul_le_mul_of_nonneg_left (by linarith) hMg'_nn)
              _ = 2 * Mβ * Mg' := by field_simp [hε.ne']
        calc |deriv β (t / eps n) * (eps n)⁻¹ * β ((ℓ - t) / eps n) +
                β (t / eps n) * (deriv β ((ℓ - t) / eps n) * -(eps n)⁻¹)| * |g t|
            ≤ (|deriv β (t / eps n) * (eps n)⁻¹ * β ((ℓ - t) / eps n)| +
                |β (t / eps n) * (deriv β ((ℓ - t) / eps n) * -(eps n)⁻¹)|) * |g t| :=
              mul_le_mul_of_nonneg_right (abs_add_le _ _) (abs_nonneg _)
          _ = |deriv β (t / eps n) * (eps n)⁻¹ * β ((ℓ - t) / eps n) * g t| +
                |β (t / eps n) * (deriv β ((ℓ - t) / eps n) * -(eps n)⁻¹) * g t| := by
              rw [add_mul, ← abs_mul, ← abs_mul]
          _ ≤ 2 * Mβ * Mg' + 2 * Mβ * Mg' := add_le_add h1_part h2_part
          _ = 4 * Mβ * Mg' := by ring
      calc |deriv (χ n) t * g t + χ n t * g' t|
          ≤ |deriv (χ n) t * g t| + |χ n t * g' t| := abs_add_le _ _
        _ ≤ 4 * Mβ * Mg' + Mg' := add_le_add hterm1 hterm2
        _ = (1 + 4 * Mβ) * Mg' := by ring
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      refine tendsto_const_nhds.congr' ?_
      have h1 : ∀ᶠ n in atTop, 2 * eps n < t :=
        (heps_tend.const_mul 2).eventually (gt_mem_nhds (by linarith [ht.1] : (2 : ℝ) * 0 < t))
      have h2 : ∀ᶠ n in atTop, t < ℓ - 2 * eps n := by
        have := (heps_tend.const_mul 2).eventually (gt_mem_nhds (by linarith [ht.2] : (2 : ℝ) * 0 < ℓ - t))
        filter_upwards [this] with n hn; linarith
      filter_upwards [h1, h2] with n hn1 hn2
      have hlocal : ψ n =ᶠ[𝓝 t] fun s => (g s : ℂ) := by
        have hopen : IsOpen (Set.Ioo (2 * eps n) (ℓ - 2 * eps n)) := isOpen_Ioo
        filter_upwards [hopen.mem_nhds ⟨hn1, hn2⟩] with s hs
        simp [ψ, hχ_eq_one n s hs.1.le hs.2.le]
      have hd : deriv (ψ n) t = (g' t : ℂ) := by
        have := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hg_deriv t)).congr_of_eventuallyEq hlocal
        simpa [Complex.ofRealCLM_apply] using this.deriv
      rw [hd]
  have heq_lim := tendsto_nhds_unique (hLHS.congr fun n => hψ_id n) hRHS
  rw [heq_lim]
  have : - ∫ t in Set.Ioo 0 ℓ, v t * (g' t : ℂ) =
      (cosEig ℓ r : ℂ) * ∫ t in Set.Ioo 0 ℓ, (cosFun ℓ r t : ℂ) * v t := by
    rw [← integral_neg, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun t _ => ?_
    simp [g']; ring
  exact this

/-- Every nonempty bounded Lipschitz open set in `ℝ¹` is a finite union of pairwise disjoint
nonempty bounded open intervals `(a_i, b_i)`. -/
theorem components_dim_one {Ω : Set (EuclideanSpace ℝ (Fin 1))} (hne : Ω.Nonempty)
    (hL : IsBoundedLipschitzOpen 1 Ω) :
    ∃ (k : ℕ) (a b : Fin k → ℝ), 1 ≤ k ∧ (∀ i, a i < b i) ∧
      Pairwise (fun i j => Disjoint (Set.Ioo (a i) (b i)) (Set.Ioo (a j) (b j))) ∧
      Ω = ⋃ i : Fin k, {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Ioo (a i) (b i)} := by
  obtain ⟨hopen, hbdd, hcharts⟩ := hL
  let iso : ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) :=
    { toFun := fun t => WithLp.toLp 2 (fun _ : Fin 1 => t)
      invFun := fun x => x 0
      left_inv := fun _ => rfl
      right_inv := fun x => by ext i; fin_cases i; rfl
      map_add' := fun _ _ => by ext i; rfl
      map_smul' := fun _ _ => by ext i; rfl
      norm_map' := fun t => by
        have hsq : ‖WithLp.toLp 2 (fun _ : Fin 1 => t)‖ ^ 2 = ‖t‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]; simp
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq }
  let S : Set ℝ := iso ⁻¹' Ω
  have hS_ne : S.Nonempty := by obtain ⟨x, hx⟩ := hne; exact ⟨iso.symm x, by simpa [S] using hx⟩
  have hS_open : IsOpen S := hopen.preimage iso.continuous
  have hS_bdd : Bornology.IsBounded S := by
    obtain ⟨R, hR⟩ := hbdd.subset_ball 0
    refine (Metric.isBounded_iff_subset_ball 0).mpr ⟨R, fun t ht => ?_⟩
    simpa [Metric.mem_ball, dist_zero_right, iso.norm_map] using hR ht
  have hS_fr_comp : IsCompact (frontier S) :=
    hS_bdd.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  -- Each boundary point `p ∈ frontier S` is isolated in `frontier S`.
  have hfr_iso : ∀ p ∈ frontier S, ∃ r > 0, frontier S ∩ Set.Ioo (p - r) (p + r) = {p} := by
    intro p hp
    have hp_fr : iso p ∈ frontier Ω := by
      have hhe := iso.toHomeomorph.image_frontier S
      have : iso.toHomeomorph '' S = Ω := by
        ext x; constructor
        · rintro ⟨t, ht, rfl⟩; exact ht
        · intro hx; exact ⟨iso.symm x, by simpa [S] using hx, iso.apply_symm_apply x⟩
      rw [this] at hhe
      rw [← hhe]; exact ⟨p, hp, rfl⟩
    obtain ⟨e, r, M, φ, he, hr, _, hconst, hiff⟩ := hcharts (iso p) hp_fr
    have he0_sq : (e 0) ^ 2 = 1 := by
      have := EuclideanSpace.norm_sq_eq e
      rw [he, one_pow] at this
      simpa [Real.norm_eq_abs, sq_abs] using this.symm
    have he0_pm : e 0 = 1 ∨ e 0 = -1 := sq_eq_one_iff.mp he0_sq
    have hφ_const : ∀ t : ℝ, φ (iso t) = φ (iso 0) := fun t => by
      have he_ne : e 0 ≠ 0 := by rcases he0_pm with h | h <;> simp [h]
      have hshift : iso t = iso 0 + (t / e 0) • e := by
        ext i; fin_cases i; simp [iso, div_mul_cancel₀ t he_ne]
      rw [hshift, hconst]
    set c := φ (iso 0)
    have hS_ball : ∀ t ∈ Set.Ioo (p - r) (p + r), t ∈ S ↔ c < e 0 * t := by
      intro t ht
      have hmem_ball : iso t ∈ Metric.ball (iso p) r := by
        rw [Metric.mem_ball, dist_eq_norm, ← map_sub, iso.norm_map, Real.norm_eq_abs, abs_lt]
        exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hi := hiff (iso t) hmem_ball
      have hinner : inner ℝ (iso t) e = e 0 * t := by
        simp [iso, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
      rw [hφ_const t, hinner] at hi
      exact hi
    refine ⟨r, hr, Set.Subset.antisymm ?_ (by intro q hq; rw [Set.mem_singleton_iff.mp hq]; exact ⟨hp, by linarith, by linarith⟩)⟩
    intro q ⟨hq_fr, hq_Ioo⟩
    rw [Set.mem_singleton_iff]
    by_contra hne_q
    have hcl := hq_fr.1
    have hnot : q ∉ S := fun h => hq_fr.2 (by rwa [hS_open.interior_eq])
    rcases he0_pm with h1 | hm1
    · have hcq : c ≥ q := by
        by_contra hlt; push Not at hlt
        exact hnot ((hS_ball q hq_Ioo).mpr (by rw [h1, one_mul]; exact hlt))
      have hcp : c = p := by
        apply le_antisymm
        · by_contra hgt; push Not at hgt
          have hdisj : Set.Ioo (p - r) (min (p + r) c) ∩ S = ∅ := by
            ext t; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
            intro ht htS
            have := (hS_ball t ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩).mp htS
            rw [h1, one_mul] at this; linarith [ht.2.trans_le (min_le_right _ _)]
          have hopen_n : IsOpen (Set.Ioo (p - r) (min (p + r) c)) := isOpen_Ioo
          have hp_n : p ∈ Set.Ioo (p - r) (min (p + r) c) := ⟨by linarith, lt_min (by linarith) hgt⟩
          exact Set.not_nonempty_iff_eq_empty.mpr hdisj (mem_closure_iff.mp hp.1 _ hopen_n hp_n)
        · by_contra hlt; push Not at hlt
          exact hp.2 (by rw [hS_open.interior_eq]; exact (hS_ball p ⟨by linarith, by linarith⟩).mpr (by rw [h1, one_mul]; exact hlt))
      have hq_lt : q < p := lt_of_le_of_ne (by linarith) hne_q
      have hdisj : Set.Ioo (p - r) p ∩ S = ∅ := by
        ext t; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
        intro ht htS
        have := (hS_ball t ⟨ht.1, ht.2.trans (by linarith)⟩).mp htS
        rw [h1, one_mul, hcp] at this; linarith [ht.2]
      exact Set.not_nonempty_iff_eq_empty.mpr hdisj
        (mem_closure_iff.mp hcl _ isOpen_Ioo ⟨hq_Ioo.1, hq_lt⟩)
    · have hcq : c ≥ -q := by
        by_contra hlt; push Not at hlt
        exact hnot ((hS_ball q hq_Ioo).mpr (by rw [hm1, neg_one_mul]; exact hlt))
      have hcp : c = -p := by
        apply le_antisymm
        · by_contra hgt; push Not at hgt
          have hdisj : Set.Ioo (max (p - r) (-c)) (p + r) ∩ S = ∅ := by
            ext t; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
            intro ht htS
            have := (hS_ball t ⟨(le_max_left _ _).trans_lt ht.1, ht.2⟩).mp htS
            rw [hm1, neg_one_mul] at this; linarith [(le_max_right _ _).trans_lt ht.1]
          have hp_n : p ∈ Set.Ioo (max (p - r) (-c)) (p + r) := ⟨max_lt (by linarith) (by linarith), by linarith⟩
          exact Set.not_nonempty_iff_eq_empty.mpr hdisj (mem_closure_iff.mp hp.1 _ isOpen_Ioo hp_n)
        · by_contra hlt; push Not at hlt
          exact hp.2 (by rw [hS_open.interior_eq]; exact (hS_ball p ⟨by linarith, by linarith⟩).mpr (by rw [hm1, neg_one_mul]; exact hlt))
      have hq_gt : p < q := lt_of_le_of_ne (by linarith) (Ne.symm hne_q)
      have hdisj : Set.Ioo p (p + r) ∩ S = ∅ := by
        ext t; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
        intro ht htS
        have := (hS_ball t ⟨(by linarith : p - r < p).trans ht.1, ht.2⟩).mp htS
        rw [hm1, neg_one_mul, hcp] at this; linarith [ht.1]
      exact Set.not_nonempty_iff_eq_empty.mpr hdisj
        (mem_closure_iff.mp hcl _ isOpen_Ioo ⟨hq_gt, hq_Ioo.2⟩)
  -- Compactness + discreteness implies `frontier S` is finite.
  have hfr_fin : (frontier S).Finite := by
    choose r hr_pos hr_iso using fun p : frontier S => hfr_iso p.1 p.2
    obtain ⟨s, hs⟩ := hS_fr_comp.elim_finite_subcover (fun p : frontier S => Set.Ioo (p.1 - r p) (p.1 + r p))
      (fun _ => isOpen_Ioo)
      (fun x hx => Set.mem_iUnion.mpr ⟨⟨x, hx⟩, by linarith [hr_pos ⟨x, hx⟩], by linarith [hr_pos ⟨x, hx⟩]⟩)
    refine (s.finite_toSet.image Subtype.val).subset fun x hx => ?_
    obtain ⟨p, hps, hx_in⟩ := Set.mem_iUnion₂.mp (hs hx)
    have hx_eq : x = p.1 := Set.mem_singleton_iff.mp (hr_iso p ▸ ⟨hx, hx_in⟩)
    exact ⟨p, hps, hx_eq.symm⟩
  -- Sort `frontier S` into a strictly increasing list `pts`.
  let F : Finset ℝ := hfr_fin.toFinset
  let pts : List ℝ := F.sort (· ≤ ·)
  have hpts_sorted : pts.Pairwise (· < ·) := by
    have hle := F.pairwise_sort (· ≤ ·)
    have hnd := F.sort_nodup (· ≤ ·)
    exact (List.pairwise_iff_getElem.mpr fun i j hi hj hij => by
      have h1 := List.pairwise_iff_getElem.mp hle i j hi hj hij
      have h2 := (List.nodup_iff_injective_getElem.mp hnd).ne (show (⟨i, hi⟩ : Fin pts.length) ≠ ⟨j, hj⟩ from Fin.ne_of_lt hij)
      exact lt_of_le_of_ne h1 h2)
  have hpts_mem : ∀ x, x ∈ pts ↔ x ∈ frontier S := fun x => by
    simp [pts, F, Finset.mem_sort]
  -- Each adjacent open interval `(pts[i], pts[i+1])` either lies in `S` or is disjoint from `S`.
  have hno_fr_in_adj : ∀ (i : ℕ) (hi : i + 1 < pts.length),
      frontier S ∩ Set.Ioo (pts[i]'(by omega)) (pts[i + 1]'hi) = ∅ := by
    intro i hi
    ext t; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro ht_fr ht_Ioo
    have ht_in : t ∈ pts := (hpts_mem t).mpr ht_fr
    obtain ⟨j, hj, hget⟩ := List.getElem_of_mem ht_in
    rw [← hget] at ht_Ioo
    have hpw := List.pairwise_iff_getElem.mp hpts_sorted
    have h1 : i < j := by
      by_contra hle; push_neg at hle
      rcases eq_or_lt_of_le hle with rfl | hlt
      · linarith [ht_Ioo.1]
      · linarith [hpw j i hj (by omega) hlt, ht_Ioo.1]
    have h2 : j < i + 1 := by
      by_contra hge; push_neg at hge
      rcases eq_or_lt_of_le hge with rfl | hgt
      · linarith [ht_Ioo.2]
      · linarith [hpw (i + 1) j hi hj hgt, ht_Ioo.2]
    omega
  have hadj_dich : ∀ (i : ℕ) (hi : i + 1 < pts.length),
      Set.Ioo (pts[i]'(by omega)) (pts[i + 1]'hi) ⊆ S ∨
      Disjoint (Set.Ioo (pts[i]'(by omega)) (pts[i + 1]'hi)) S := by
    intro i hi
    let I := Set.Ioo (pts[i]'(by omega)) (pts[i + 1]'hi)
    by_cases hneI : (I ∩ S).Nonempty
    · left
      have hopen1 : IsOpen (I ∩ S) := isOpen_Ioo.inter hS_open
      have hopen2 : IsOpen (I ∩ (closure S)ᶜ) := isOpen_Ioo.inter isClosed_closure.isOpen_compl
      have hcover : I ⊆ (I ∩ S) ∪ (I ∩ (closure S)ᶜ) := fun t ht => by
        by_cases htc : t ∈ closure S
        · by_cases htS : t ∈ S
          · exact Or.inl ⟨ht, htS⟩
          · have hfr : t ∈ frontier S := ⟨htc, fun hi => htS (interior_subset hi)⟩
            exact absurd ⟨hfr, ht⟩ (Set.eq_empty_iff_forall_notMem.mp (hno_fr_in_adj i hi) t)
        · exact Or.inr ⟨ht, htc⟩
      have hdisj : (I ∩ (I ∩ S)) ∩ (I ∩ (I ∩ (closure S)ᶜ)) = ∅ := by
        ext t; simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false]
        rintro ⟨⟨_, _, htS⟩, _, _, htc⟩; exact htc (subset_closure htS)
      have hconn := isPreconnected_Ioo (a := pts[i]'(by omega)) (b := pts[i + 1]'hi)
      by_contra hnot_sub
      obtain ⟨t0, ht0I, ht0S⟩ := Set.not_subset.mp hnot_sub
      have ht0c : t0 ∉ closure S := fun htc =>
        Set.eq_empty_iff_forall_notMem.mp (hno_fr_in_adj i hi) t0 ⟨⟨htc, fun hi => ht0S (interior_subset hi)⟩, ht0I⟩
      have hnonempty2 : (I ∩ (I ∩ (closure S)ᶜ)).Nonempty := ⟨t0, ht0I, ht0I, ht0c⟩
      have hnonempty1 : (I ∩ (I ∩ S)).Nonempty := by obtain ⟨t1, ht1I, ht1S⟩ := hneI; exact ⟨t1, ht1I, ht1I, ht1S⟩
      obtain ⟨t, ht⟩ := hconn (I ∩ S) (I ∩ (closure S)ᶜ) hopen1 hopen2 hcover hnonempty1 hnonempty2
      exact Set.eq_empty_iff_forall_notMem.mp hdisj t ⟨⟨ht.1, ht.2.1⟩, ht.1, ht.2.2⟩
    · right
      rw [Set.not_nonempty_iff_eq_empty] at hneI
      exact Set.disjoint_iff_inter_eq_empty.mpr hneI
  -- Any `t ∈ S` lies in some adjacent interval `(pts[i], pts[i+1])` (since `S` is bounded,
  -- it cannot meet `(-∞, pts[0])` or `(pts[last], ∞)`).
  have hS_subset_union : ∀ t ∈ S, ∃ (i : ℕ) (hi : i + 1 < pts.length),
      t ∈ Set.Ioo (pts[i]'(by omega)) (pts[i + 1]'hi) := by
    intro t ht
    obtain ⟨R, hR⟩ := hS_bdd.subset_ball 0
    have hlo_exists : ∃ x ∈ frontier S, x < t := by
      let A := {x : ℝ | x < t ∧ x ∉ S}
      have hA_ne : A.Nonempty := ⟨-max R (|t| + 1) - 1, by
        constructor
        · have := neg_abs_le t; linarith [le_max_right R (|t| + 1), abs_nonneg t]
        · intro hmem; have := hR hmem; rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at this
          have hR_le := le_max_left R (|t| + 1)
          have hpos : 0 < max R (|t| + 1) + 1 := by linarith [le_max_right R (|t| + 1), abs_nonneg t]
          rw [show -max R (|t| + 1) - 1 = -(max R (|t| + 1) + 1) by ring, abs_neg, abs_of_pos hpos] at this
          linarith⟩
      have hA_bdd : BddAbove A := ⟨t, fun _ hx => hx.1.le⟩
      let x := sSup A
      have hxt : x < t := by
        obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hS_open t ht
        have hle : x ≤ t - ε := csSup_le hA_ne fun y hy => by
          by_contra hgt; push Not at hgt
          exact hy.2 (hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1]))
        linarith
      have hx_fr : x ∈ frontier S := by
        refine ⟨?_, ?_⟩
        · by_contra hnot
          have hmem_c : x ∈ (closure S)ᶜ := hnot
          obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isClosed_closure.isOpen_compl x hmem_c
          have hmemA : x + min (ε / 2) ((t - x) / 2) ∈ A :=
            ⟨by linarith [min_le_right (ε / 2) ((t - x) / 2)], fun hs => hball (by
              rw [Metric.mem_ball, Real.dist_eq, abs_lt]
              have hmin_pos : 0 < min (ε / 2) ((t - x) / 2) := lt_min (by linarith) (by linarith)
              have hmin_le : min (ε / 2) ((t - x) / 2) ≤ ε / 2 := min_le_left _ _
              constructor <;> linarith) (subset_closure hs)⟩
          have hleA : x + min (ε / 2) ((t - x) / 2) ≤ x := le_csSup hA_bdd hmemA
          linarith [lt_min (show 0 < ε / 2 by linarith) (show 0 < (t - x) / 2 by linarith)]
        · rw [hS_open.interior_eq]; intro hxS
          obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hS_open x hxS
          obtain ⟨y, hyA, hylt⟩ := exists_lt_of_lt_csSup hA_ne (by linarith : x - ε / 2 < x)
          have hy_le : y ≤ x := le_csSup hA_bdd hyA
          exact hyA.2 (hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith))
      exact ⟨x, hx_fr, hxt⟩
    have hhi_exists : ∃ x ∈ frontier S, t < x := by
      let B := {x : ℝ | t < x ∧ x ∉ S}
      have hB_ne : B.Nonempty := ⟨max R (|t| + 1) + 1, by
        constructor
        · have := le_abs_self t; linarith [le_max_right R (|t| + 1)]
        · intro hmem; have := hR hmem; rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at this
          have hR_le := le_max_left R (|t| + 1)
          have hpos : 0 < max R (|t| + 1) + 1 := by linarith [le_max_right R (|t| + 1), abs_nonneg t]
          rw [abs_of_pos hpos] at this
          linarith⟩
      have hB_bdd : BddBelow B := ⟨t, fun _ hx => hx.1.le⟩
      let x := sInf B
      have htx : t < x := by
        obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hS_open t ht
        have hge : t + ε ≤ x := le_csInf hB_ne fun y hy => by
          by_contra hlt; push Not at hlt
          exact hy.2 (hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1]))
        linarith
      have hx_fr : x ∈ frontier S := by
        refine ⟨?_, ?_⟩
        · by_contra hnot
          obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isClosed_closure.isOpen_compl x hnot
          have hmemB : x - min (ε / 2) ((x - t) / 2) ∈ B :=
            ⟨by linarith [min_le_right (ε / 2) ((x - t) / 2)], fun hs => hball (by
              rw [Metric.mem_ball, Real.dist_eq, abs_lt]
              have hmin_pos : 0 < min (ε / 2) ((x - t) / 2) := lt_min (by linarith) (by linarith)
              have hmin_le : min (ε / 2) ((x - t) / 2) ≤ ε / 2 := min_le_left _ _
              constructor <;> linarith) (subset_closure hs)⟩
          have hleB : x ≤ x - min (ε / 2) ((x - t) / 2) := csInf_le hB_bdd hmemB
          linarith [lt_min (show 0 < ε / 2 by linarith) (show 0 < (x - t) / 2 by linarith)]
        · rw [hS_open.interior_eq]; intro hxS
          obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hS_open x hxS
          obtain ⟨y, hyB, hylt⟩ := exists_lt_of_csInf_lt hB_ne (by linarith : x < x + ε / 2)
          have hy_ge : x ≤ y := csInf_le hB_bdd hyB
          exact hyB.2 (hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith))
      exact ⟨x, hx_fr, htx⟩
    -- Choose the largest index `i` with `pts[i] < t`.
    obtain ⟨xl, hxl_fr, hxl_lt⟩ := hlo_exists
    obtain ⟨xh, hxh_fr, hxh_gt⟩ := hhi_exists
    obtain ⟨il, hil, hgetl⟩ := List.getElem_of_mem ((hpts_mem xl).mpr hxl_fr)
    obtain ⟨ih, hih, hgeth⟩ := List.getElem_of_mem ((hpts_mem xh).mpr hxh_fr)
    let idxs := (Finset.range pts.length).filter fun i => ∃ h : i < pts.length, pts[i]'h < t
    have hidxs_ne : idxs.Nonempty := ⟨il, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hil, hil, hgetl ▸ hxl_lt⟩⟩
    let i := idxs.max' hidxs_ne
    have hi_mem := Finset.mem_filter.mp (Finset.max'_mem idxs hidxs_ne)
    obtain ⟨hi_lt, hpi_lt⟩ := hi_mem.2
    have hlt_ih : i < ih := by
      by_contra hge; push Not at hge
      rcases eq_or_lt_of_le hge with rfl | hgt
      · linarith [hgeth ▸ hxh_gt]
      · have := List.pairwise_iff_getElem.mp hpts_sorted ih i hih hi_lt hgt
        linarith [hgeth ▸ hxh_gt]
    have hi1_lt : i + 1 < pts.length := by omega
    refine ⟨i, hi1_lt, hpi_lt, ?_⟩
    by_contra hge; push Not at hge
    rcases eq_or_lt_of_le hge with heq | hlt'
    · have hfr : t ∈ frontier S := (hpts_mem t).mp (heq ▸ List.getElem_mem _)
      exact hfr.2 (by rwa [hS_open.interior_eq])
    · have : i + 1 ∈ idxs := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi1_lt, hi1_lt, hlt'⟩
      have : i + 1 ≤ i := Finset.le_max' idxs (i + 1) this
      omega
  -- Filter adjacent indices where `(pts[i], pts[i+1]) ⊆ S`.
  classical
  let good : Finset (Fin (pts.length - 1)) :=
    Finset.univ.filter fun j => Set.Ioo (pts[j.val]'(by omega)) (pts[j.val + 1]'(by omega)) ⊆ S
  have hgood_ne : good.Nonempty := by
    obtain ⟨t, ht⟩ := hS_ne
    obtain ⟨i, hi, hmem⟩ := hS_subset_union t ht
    refine ⟨⟨i, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    exact (hadj_dich i hi).resolve_right fun hdisj => Set.disjoint_left.mp hdisj hmem ht
  let e : Fin good.card ≃ good := (Fintype.equivFinOfCardEq (by simp)).symm
  refine ⟨good.card,
    fun r => pts[(e r).1.val]'(by have := (e r).1.isLt; omega),
    fun r => pts[(e r).1.val + 1]'(by have := (e r).1.isLt; omega),
    by exact Finset.card_pos.mpr hgood_ne,
    fun r => List.pairwise_iff_getElem.mp hpts_sorted _ _ (by have := (e r).1.isLt; omega)
      (by have := (e r).1.isLt; omega) (Nat.lt_succ_self _),
    ?_, ?_⟩
  · intro r₁ r₂ hne
    have hne_v : (e r₁).1.val ≠ (e r₂).1.val := fun h => hne (e.injective (Subtype.ext (Fin.ext h)))
    rw [Set.disjoint_left]
    intro t ht1 ht2
    have hpw := List.pairwise_iff_getElem.mp hpts_sorted
    rcases lt_or_gt_of_ne hne_v with hlt | hgt
    · have : pts[(e r₁).1.val + 1]'(by have := (e r₁).1.isLt; omega) ≤ pts[(e r₂).1.val]'(by have := (e r₂).1.isLt; omega) := by
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt hlt) with heq | hlt'
        · exact (show pts[(e r₁).1.val + 1]'(by have := (e r₁).1.isLt; omega) =
            pts[(e r₂).1.val]'(by have := (e r₂).1.isLt; omega) by congr 1).le
        · exact (hpw _ _ _ _ hlt').le
      linarith [ht1.2, ht2.1]
    · have : pts[(e r₂).1.val + 1]'(by have := (e r₂).1.isLt; omega) ≤ pts[(e r₁).1.val]'(by have := (e r₁).1.isLt; omega) := by
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt hgt) with heq | hlt'
        · exact (show pts[(e r₂).1.val + 1]'(by have := (e r₂).1.isLt; omega) =
            pts[(e r₁).1.val]'(by have := (e r₁).1.isLt; omega) by congr 1).le
        · exact (hpw _ _ _ _ hlt').le
      linarith [ht2.2, ht1.1]
  · ext x
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    constructor
    · intro hx
      have ht : x 0 ∈ S := by
        change iso (x 0) ∈ Ω
        rwa [show iso (x 0) = x by ext i; fin_cases i; rfl]
      obtain ⟨i, hi, hmem⟩ := hS_subset_union (x 0) ht
      have hsub : Set.Ioo (pts[i]'(by omega)) (pts[i + 1]'hi) ⊆ S :=
        (hadj_dich i hi).resolve_right fun hdisj => Set.disjoint_left.mp hdisj hmem ht
      have hmem_good : (⟨i, by omega⟩ : Fin (pts.length - 1)) ∈ good := by
        dsimp only [good]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub⟩
      refine ⟨e.symm ⟨⟨i, by omega⟩, hmem_good⟩, ?_⟩
      simpa [e.apply_symm_apply] using hmem
    · rintro ⟨r, hr⟩
      have hsub := (Finset.mem_filter.mp (show (e r).1 ∈ _ from (e r).2)).2
      have hmemS : x 0 ∈ S := hsub hr
      change iso (x 0) ∈ Ω at hmemS
      rwa [show iso (x 0) = x by ext i; fin_cases i; rfl] at hmemS

/-- Theorem `thm:half` in dimension `d = 1` for any nonempty finite union of disjoint bounded
open intervals in `ℝ¹`. -/
theorem half_order_dim_one_of_components {Ω : Set (EuclideanSpace ℝ (Fin 1))}
    (hcomp : ∃ (k : ℕ) (a b : Fin k → ℝ), 0 < k ∧ (∀ i, a i < b i) ∧
      Pairwise (fun i j => Disjoint (Set.Ioo (a i) (b i)) (Set.Ioo (a j) (b j))) ∧
      Ω = ⋃ i : Fin k, {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Ioo (a i) (b i)})
    {L : ℝ} (hL_pos : 0 < L) :
    ENNReal.ofReal (semiclassicalConstant (1 / 2) 1 * (volume Ω).toReal *
      L ^ (((1 : ℝ) + 1) / 2)) <
      neumannRieszMean Ω L := by
  obtain ⟨k, a, b, hk, hab, hdisj, hΩ_eq⟩ := hcomp
  let ℓ (i : Fin k) : ℝ := b i - a i
  have hℓ : ∀ i, 0 < ℓ i := fun i => sub_pos.mpr (hab i)
  let comp (i : Fin k) : Set (EuclideanSpace ℝ (Fin 1)) :=
    {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Ioo (a i) (b i)}
  have hcomp_open : ∀ i, IsOpen (comp i) := fun i =>
    isOpen_Ioo.preimage (EuclideanSpace.proj 0).continuous
  have hcomp_meas : ∀ i, MeasurableSet (comp i) := fun i => (hcomp_open i).measurableSet
  have hcomp_sub : ∀ i, comp i ⊆ Ω := fun i x hx => by
    rw [hΩ_eq]; exact Set.mem_iUnion.mpr ⟨i, hx⟩
  have hcomp_disj : Pairwise fun i j => Disjoint (comp i) (comp j) := fun i j hij =>
    Set.disjoint_left.mpr fun x h1 h2 => Set.disjoint_left.mp (hdisj hij) h1 h2
  -- Measure-preserving equivalence `ℝ ≃ᵐ EuclideanSpace ℝ (Fin 1)`.
  let e1 : ℝ ≃ᵐ EuclideanSpace ℝ (Fin 1) :=
    (MeasurableEquiv.funUnique (Fin 1) ℝ).symm.trans (MeasurableEquiv.toLp 2 (Fin 1 → ℝ))
  have hmp1 : MeasurePreserving e1 volume volume := by
    have h1 : MeasurePreserving (MeasurableEquiv.funUnique (Fin 1) ℝ).symm volume volume :=
      volume_preserving_funUnique (Fin 1) ℝ |>.symm
    have h2 : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)) volume volume :=
      (PiLp.volume_preserving_ofLp (Fin 1)).symm (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm
    exact h2.comp h1
  have hset_int_comp : ∀ (i : Fin k) (f : ℝ → ℂ),
      ∫ x in comp i, f (x 0) = ∫ t in Set.Ioo 0 (ℓ i), f (t + a i) := by
    intro i f
    have hpre : e1 ⁻¹' comp i = Set.Ioo (a i) (b i) := by
      ext t; simp [e1, comp]
    have h1 : ∫ x in comp i, f (x 0) = ∫ t in Set.Ioo (a i) (b i), f t := by
      have := hmp1.setIntegral_preimage_emb e1.measurableEmbedding (fun x => f (x 0)) (comp i)
      rw [hpre] at this
      simpa [e1] using this.symm
    rw [h1, setIntegral_congr_set Ioo_ae_eq_Ioc, setIntegral_congr_set Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le (hab i).le,
      ← intervalIntegral.integral_of_le (hℓ i).le]
    have hshift := (intervalIntegral.integral_comp_add_right f (a i) (a := 0) (b := ℓ i)).symm
    simp [ℓ] at hshift ⊢
  have hvol_comp : ∀ i, volume (comp i) = ENNReal.ofReal (ℓ i) := fun i => by
    have hpre : e1 ⁻¹' comp i = Set.Ioo (a i) (b i) := by ext t; simp [e1, comp]
    rw [← hmp1.measure_preimage_equiv (s := comp i), hpre, Real.volume_Ioo]
  have hvol_Ω : (volume Ω).toReal = ∑ i : Fin k, ℓ i := by
    have hfin : volume Ω = ∑ i : Fin k, volume (comp i) := by
      rw [hΩ_eq, measure_iUnion hcomp_disj hcomp_meas, tsum_fintype]
    rw [hfin]
    simp_rw [hvol_comp]
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => (hℓ i).le,
      ENNReal.toReal_ofReal (Finset.sum_nonneg fun i _ => (hℓ i).le)]
  -- Build the `L²(Ω)` basis functions `w (i, r)` and their derivatives `dw (i, r)`.
  have hmem_L2 : ∀ (i : Fin k) (f : ℝ → ℝ), Continuous f →
      MemLp ((comp i).indicator fun x => (f (x 0 - a i) : ℂ)) 2 (volume.restrict Ω) := by
    intro i f hf
    have hcomp_bdd : Bornology.IsBounded (comp i) := by
      refine (Metric.isBounded_iff_subset_ball 0).mpr ⟨max |a i| |b i| + 1, fun x hx => ?_⟩
      rw [Metric.mem_ball, dist_zero_right]
      have hsq : ‖x‖ ^ 2 = (x 0) ^ 2 := by rw [EuclideanSpace.norm_sq_eq]; simp
      have h0 : |x 0| ≤ max |a i| |b i| := by
        rw [abs_le]; constructor
        · linarith [hx.1, neg_abs_le (a i), le_max_left |a i| |b i|]
        · linarith [hx.2, le_abs_self (b i), le_max_right |a i| |b i|]
      have hn : ‖x‖ = |x 0| := by
        rw [← Real.sqrt_sq (norm_nonneg x), hsq, Real.sqrt_sq_eq_abs]
      linarith
    obtain ⟨t0, _, ht0⟩ := (isCompact_Icc (a := a i) (b := b i)).exists_isMaxOn
      ⟨a i, le_rfl, (hab i).le⟩ (hf.comp (continuous_id.sub continuous_const)).norm.continuousOn
    have hbd : ∀ x, ‖(comp i).indicator (fun x => (f (x 0 - a i) : ℂ)) x‖ ≤
        (comp i).indicator (fun _ => ‖f (t0 - a i)‖) x := fun x => by
      by_cases hx : x ∈ comp i
      · simp only [Set.indicator_of_mem hx, Complex.norm_real]
        exact ht0 ⟨hx.1.le, hx.2.le⟩
      · simp [hx]
    have hconst_mem : MemLp ((comp i).indicator fun _ => ‖f (t0 - a i)‖) 2 (volume.restrict Ω) :=
      memLp_indicator_const 2 (hcomp_meas i).nullMeasurableSet _ (Or.inr (lt_of_le_of_lt
        (Measure.restrict_apply_le _ _) hcomp_bdd.measure_lt_top).ne)
    refine hconst_mem.mono' ?_ (Eventually.of_forall hbd)
    exact ((Complex.continuous_ofReal.comp
      (hf.comp ((EuclideanSpace.proj 0).continuous.sub continuous_const))).aestronglyMeasurable).indicator
      (hcomp_meas i)
  let w (p : Fin k × ℕ) : L2 Ω :=
    (hmem_L2 p.1 (cosFun (ℓ p.1) p.2) (continuous_cosFun (ℓ p.1) p.2)).toLp _
  let dw (p : Fin k × ℕ) : L2 Ω :=
    (hmem_L2 p.1 (cosFunDeriv (ℓ p.1) p.2) (continuous_cosFunDeriv (ℓ p.1) p.2)).toLp _
  -- Orthonormality of `w`.
  have hw_orth : Orthonormal ℂ w := by
    rw [orthonormal_iff_ite]
    intro ⟨i, r⟩ ⟨j, s⟩
    rw [L2.inner_def]
    have hae : (fun x => inner ℂ (w (i, r) x) (w (j, s) x)) =ᵐ[volume.restrict Ω]
        fun x => ((comp i).indicator (fun x => (cosFun (ℓ i) r (x 0 - a i) : ℂ)) x) *
          ((comp j).indicator (fun x => (cosFun (ℓ j) s (x 0 - a j) : ℂ)) x) := by
      filter_upwards [MemLp.coeFn_toLp (hmem_L2 i (cosFun (ℓ i) r) (continuous_cosFun (ℓ i) r)),
        MemLp.coeFn_toLp (hmem_L2 j (cosFun (ℓ j) s) (continuous_cosFun (ℓ j) s))] with x hx1 hx2
      rw [hx1, hx2]
      by_cases hxi : x ∈ comp i
      · simp [hxi, Complex.conj_ofReal, mul_comm]
      · simp [hxi]
    rw [integral_congr_ae hae]
    by_cases hij : i = j
    · subst hij
      have heq : (fun x => ((comp i).indicator (fun x => (cosFun (ℓ i) r (x 0 - a i) : ℂ)) x) *
            ((comp i).indicator (fun x => (cosFun (ℓ i) s (x 0 - a i) : ℂ)) x)) =
          (comp i).indicator (fun x => ((cosFun (ℓ i) r (x 0 - a i) * cosFun (ℓ i) s (x 0 - a i) : ℝ) : ℂ)) := by
        ext x; by_cases hx : x ∈ comp i <;> simp [hx]
      rw [heq, setIntegral_indicator (hcomp_meas i), Set.inter_eq_self_of_subset_right (hcomp_sub i),
        hset_int_comp i (fun t => ((cosFun (ℓ i) r (t - a i) * cosFun (ℓ i) s (t - a i) : ℝ) : ℂ))]
      simp only [add_sub_cancel_right]
      have hreal : ∫ t in Set.Ioo 0 (ℓ i),
          ((cosFun (ℓ i) r t * cosFun (ℓ i) s t : ℝ) : ℂ) =
          ((∫ t in Set.Ioo 0 (ℓ i), cosFun (ℓ i) r t * cosFun (ℓ i) s t : ℝ) : ℂ) :=
        integral_ofReal
      rw [hreal, setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le (hℓ i).le,
        integral_cosFun_mul_cosFun (hℓ i) r s]
      by_cases hrs : r = s <;> simp [hrs]
    · have hzero : (fun x => ((comp i).indicator (fun x => (cosFun (ℓ i) r (x 0 - a i) : ℂ)) x) *
            ((comp j).indicator (fun x => (cosFun (ℓ j) s (x 0 - a j) : ℂ)) x)) = 0 := by
        ext x; by_cases hx : x ∈ comp i
        · have hxj : x ∉ comp j := Set.disjoint_left.mp (hcomp_disj hij) hx
          simp [hx, hxj]
        · simp [hx]
      rw [hzero]; simp [hij]
  -- Completeness: `span w` has trivial orthogonal complement.
  have hspan_top : (Submodule.span ℂ (Set.range w))ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro v hv
    have hv_zero_comp : ∀ i : Fin k, ∀ᵐ x ∂(volume.restrict (comp i)), v x = 0 := by
      intro i
      -- Pull `v|_{comp i}` back to `g : ℝ → ℂ` on `(0, ℓ i)`.
      let g : ℝ → ℂ := fun t => v (e1 (t + a i))
      have hmp_shift : MeasurePreserving (fun t : ℝ => e1 (t + a i))
          (volume.restrict (Set.Ioo 0 (ℓ i))) (volume.restrict (comp i)) := by
        have h1 : MeasurePreserving (fun t : ℝ => t + a i) volume volume :=
          measurePreserving_add_right volume (a i)
        have h2 : MeasurePreserving (fun t : ℝ => e1 (t + a i)) volume volume := hmp1.comp h1
        have hpre : (fun t : ℝ => e1 (t + a i)) ⁻¹' comp i = Set.Ioo 0 (ℓ i) := by
          ext t
          change (a i < (e1 (t + a i)).ofLp 0 ∧ (e1 (t + a i)).ofLp 0 < b i) ↔ (0 < t ∧ t < b i - a i)
          have heval : (e1 (t + a i)).ofLp 0 = t + a i := rfl
          rw [heval]
          exact ⟨fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩⟩
        rw [← hpre]
        exact h2.restrict_preimage_emb (e1.measurableEmbedding.comp (measurableEmbedding_addRight (a i))) (comp i)
      have hg_L2 : MemLp g 2 (volume.restrict (Set.Ioo 0 (ℓ i))) :=
        ((Lp.memLp v).mono_measure (Measure.restrict_mono (hcomp_sub i) le_rfl)).comp_measurePreserving hmp_shift
      have hg_orth : ∀ r : ℕ, ∫ t in Set.Ioo 0 (ℓ i), (cosFun (ℓ i) r t : ℂ) * g t = 0 := by
        intro r
        have h0 : inner ℂ (w (i, r)) v = 0 :=
          hv (w (i, r)) (Submodule.subset_span ⟨(i, r), rfl⟩)
        rw [L2.inner_def] at h0
        have hae : (fun x => inner ℂ (w (i, r) x) (v x)) =ᵐ[volume.restrict Ω]
            (comp i).indicator (fun x => (cosFun (ℓ i) r (x 0 - a i) : ℂ) * v x) := by
          filter_upwards [MemLp.coeFn_toLp (hmem_L2 i (cosFun (ℓ i) r) (continuous_cosFun (ℓ i) r))] with x hx
          rw [hx]; by_cases hxi : x ∈ comp i <;> simp [hxi, Complex.conj_ofReal, mul_comm]
        rw [integral_congr_ae hae, setIntegral_indicator (hcomp_meas i),
          Set.inter_eq_self_of_subset_right (hcomp_sub i)] at h0
        have hcomp_eq : ∫ t in Set.Ioo 0 (ℓ i), (cosFun (ℓ i) r t : ℂ) * g t =
            ∫ x in comp i, (cosFun (ℓ i) r (x 0 - a i) : ℂ) * v x := by
          have hpre' : e1 ⁻¹' comp i = Set.Ioo (a i) (b i) := by ext t; simp [e1, comp]
          have h1 := hmp1.setIntegral_preimage_emb e1.measurableEmbedding
            (fun x => (cosFun (ℓ i) r (x 0 - a i) : ℂ) * v x) (comp i)
          rw [hpre'] at h1
          rw [← h1, setIntegral_congr_set Ioo_ae_eq_Ioc, setIntegral_congr_set Ioo_ae_eq_Ioc,
            ← intervalIntegral.integral_of_le (hab i).le,
            ← intervalIntegral.integral_of_le (hℓ i).le]
          simpa [g, e1, ℓ] using (intervalIntegral.integral_comp_add_right
            (fun t => (cosFun (ℓ i) r (t - a i) : ℂ) * v (e1 t)) (a i) (a := 0) (b := ℓ i))
        rw [hcomp_eq, h0]
      have hg_ae0 : g =ᵐ[volume.restrict (Set.Ioo 0 (ℓ i))] 0 := cosFun_complete (hℓ i) hg_L2 fun r => by
        rw [intervalIntegral.integral_of_le (hℓ i).le, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
        exact hg_orth r
      let v0 := (Lp.aestronglyMeasurable v).mk v
      have hv0_ae : (v : EuclideanSpace ℝ (Fin 1) → ℂ) =ᵐ[volume.restrict (comp i)] v0 :=
        ae_restrict_of_ae_restrict_of_subset (hcomp_sub i) (Lp.aestronglyMeasurable v).ae_eq_mk
      have hv0_meas : Measurable v0 := (Lp.aestronglyMeasurable v).stronglyMeasurable_mk.measurable
      have hg0_ae : (fun t => v0 (e1 (t + a i))) =ᵐ[volume.restrict (Set.Ioo 0 (ℓ i))] 0 :=
        (hmp_shift.quasiMeasurePreserving.ae_eq_comp hv0_ae).symm.trans hg_ae0
      have hv0_eq0 : ∀ᵐ x ∂(volume.restrict (comp i)), v0 x = 0 := by
        have hmap : Measure.map (fun t : ℝ => e1 (t + a i)) (volume.restrict (Set.Ioo 0 (ℓ i))) =
            volume.restrict (comp i) := hmp_shift.map_eq
        rw [← hmap]
        exact (ae_map_iff hmp_shift.measurable.aemeasurable
          (measurableSet_eq_fun hv0_meas measurable_const)).mpr hg0_ae
      exact hv0_ae.trans hv0_eq0
    apply Lp.ext
    have hzero_ae : ((0 : L2 Ω) : EuclideanSpace ℝ (Fin 1) → ℂ) =ᵐ[volume.restrict Ω] 0 :=
      Lp.coeFn_zero ℂ 2 (volume.restrict Ω)
    have hall : ∀ i : Fin k, ∀ᵐ x ∂volume, x ∈ comp i → v x = 0 := fun i =>
      (ae_restrict_iff' (hcomp_meas i)).mp (hv_zero_comp i)
    have hv_ae0 : (v : EuclideanSpace ℝ (Fin 1) → ℂ) =ᵐ[volume.restrict Ω] 0 := by
      have hΩ_meas : MeasurableSet Ω := by rw [hΩ_eq]; exact MeasurableSet.iUnion hcomp_meas
      change ∀ᵐ x ∂(volume.restrict Ω), v x = 0
      rw [ae_restrict_iff' hΩ_meas]
      filter_upwards [ae_all_iff.mpr hall] with x hx hxΩ
      rw [hΩ_eq] at hxΩ
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hxΩ
      exact hx i hi
    exact hv_ae0.trans hzero_ae.symm
  let B : HilbertBasis (Fin k × ℕ) ℂ (L2 Ω) := HilbertBasis.mkOfOrthogonalEqBot hw_orth hspan_top
  -- Weak gradient `IsWeakGradient Ω (w p) (fun _ => dw p)`.
  have hwg : ∀ p : Fin k × ℕ, IsWeakGradient Ω (w p) (fun _ => dw p) := by
    intro ⟨i, r⟩ ψ hψ q
    fin_cases q
    have hcomp_eq : ∀ (f : L2 Ω) (g : ℝ → ℝ) (φ : EuclideanSpace ℝ (Fin 1) → ℂ),
        (f : EuclideanSpace ℝ (Fin 1) → ℂ) =ᵐ[volume.restrict Ω]
          (comp i).indicator (fun x => (g (x 0 - a i) : ℂ)) →
        ∫ x in Ω, f x * φ x = ∫ t in Set.Ioo 0 (ℓ i), (g t : ℂ) * φ (e1 (t + a i)) := by
      intro f g φ hf
      have hae : (fun x => f x * φ x) =ᵐ[volume.restrict Ω]
          (comp i).indicator (fun x => (g (x 0 - a i) : ℂ) * φ x) := by
        filter_upwards [hf] with x hx
        rw [hx]; by_cases hxi : x ∈ comp i <;> simp [hxi]
      rw [integral_congr_ae hae, setIntegral_indicator (hcomp_meas i),
        Set.inter_eq_self_of_subset_right (hcomp_sub i)]
      have hpre : e1 ⁻¹' comp i = Set.Ioo (a i) (b i) := by ext t; simp [e1, comp]
      have h1 := hmp1.setIntegral_preimage_emb e1.measurableEmbedding
        (fun x => (g (x 0 - a i) : ℂ) * φ x) (comp i)
      rw [hpre] at h1
      rw [← h1, setIntegral_congr_set Ioo_ae_eq_Ioc, setIntegral_congr_set Ioo_ae_eq_Ioc,
        ← intervalIntegral.integral_of_le (hab i).le,
        ← intervalIntegral.integral_of_le (hℓ i).le]
      simpa [e1, ℓ] using (intervalIntegral.integral_comp_add_right
        (fun t => (g (t - a i) : ℂ) * φ (e1 t)) (a i) (a := 0) (b := ℓ i)).symm
    let φ : ℝ → ℂ := fun t => ψ (e1 (t + a i))
    have hφ_deriv : ∀ t, fderiv ℝ ψ (e1 (t + a i)) (EuclideanSpace.single 0 1) = deriv φ t := by
      intro t
      have hd_e1 : HasDerivAt (fun s : ℝ => e1 (s + a i)) (EuclideanSpace.single 0 1) t := by
        have hlin : HasDerivAt (fun s : ℝ => (s + a i) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
            ((1 : ℝ) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) t :=
          ((hasDerivAt_id t).add_const (a i)).smul_const _
        have heq : (fun s : ℝ => e1 (s + a i)) = fun s => (s + a i) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
          ext s j; fin_cases j; simp [e1]
        rw [heq]; simpa using hlin
      exact (((hψ.1.differentiable (by simp)).differentiableAt.hasFDerivAt).comp_hasDerivAt t hd_e1).deriv.symm
    have hL_eq : ∫ x in Ω, w (i, r) x * fderiv ℝ ψ x (EuclideanSpace.single 0 1) =
        ∫ t in Set.Ioo 0 (ℓ i), (cosFun (ℓ i) r t : ℂ) * deriv φ t := by
      rw [hcomp_eq (w (i, r)) (cosFun (ℓ i) r) _ (MemLp.coeFn_toLp _)]
      exact setIntegral_congr_fun measurableSet_Ioo fun t _ => by rw [hφ_deriv t]
    have hR_eq : ∫ x in Ω, dw (i, r) x * ψ x =
        ∫ t in Set.Ioo 0 (ℓ i), (cosFunDeriv (ℓ i) r t : ℂ) * φ t :=
      hcomp_eq (dw (i, r)) (cosFunDeriv (ℓ i) r) ψ (MemLp.coeFn_toLp _)
    change ∫ x in Ω, w (i, r) x * fderiv ℝ ψ x (EuclideanSpace.single 0 1) =
      - ∫ x in Ω, dw (i, r) x * ψ x
    rw [hL_eq, hR_eq, setIntegral_congr_set Ioo_ae_eq_Ioc, setIntegral_congr_set Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le (hℓ i).le,
      ← intervalIntegral.integral_of_le (hℓ i).le]
    have hφ0 : φ 0 = 0 := by
      have hnot : e1 (a i) ∉ Ω := by
        rw [hΩ_eq]; simp only [Set.mem_iUnion, not_exists]
        intro j hmem
        have : a i ∈ Set.Ioo (a j) (b j) := hmem
        have hdis : Disjoint (Set.Ioo (a i) (b i)) (Set.Ioo (a j) (b j)) := by
          by_cases hij : i = j
          · subst hij; linarith [this.1]
          · exact hdisj hij
        exact by
          have : a i ∈ Set.Ioo (a j) (b j) := this
          have hmid : min (b i) (b j) > a i := lt_min (hab i) this.2
          exact Set.disjoint_left.mp hdis
            ⟨by linarith, lt_of_lt_of_le (by linarith : (a i + min (b i) (b j)) / 2 < min (b i) (b j)) (min_le_left _ _)⟩
            ⟨by linarith [this.1], lt_of_lt_of_le (by linarith : (a i + min (b i) (b j)) / 2 < min (b i) (b j)) (min_le_right _ _)⟩
      have hnot_t : e1 (a i) ∉ tsupport ψ := fun ht => hnot (hψ.2.2 ht)
      simpa [φ] using image_eq_zero_of_notMem_tsupport hnot_t
    have hφℓ : φ (ℓ i) = 0 := by
      have hnot : e1 (b i) ∉ Ω := by
        rw [hΩ_eq]; simp only [Set.mem_iUnion, not_exists]
        intro j hmem
        have hmem' : b i ∈ Set.Ioo (a j) (b j) := by simpa [e1] using hmem
        by_cases hij : i = j
        · subst hij; linarith [hmem'.2]
        · have hmid : max (a i) (a j) < b i := max_lt (hab i) hmem'.1
          exact Set.disjoint_left.mp (hdisj hij)
            ⟨lt_of_le_of_lt (le_max_left _ _) (by linarith : max (a i) (a j) < (max (a i) (a j) + b i) / 2), by linarith⟩
            ⟨lt_of_le_of_lt (le_max_right _ _) (by linarith : max (a i) (a j) < (max (a i) (a j) + b i) / 2), by linarith [hmem'.2]⟩
      have hnot_t : e1 (b i) ∉ tsupport ψ := fun ht => hnot (hψ.2.2 ht)
      simpa [φ, ℓ] using image_eq_zero_of_notMem_tsupport hnot_t
    have hφ_cd : ContDiff ℝ (⊤ : ℕ∞) φ :=
      hψ.1.comp (by
        have heq : (fun s : ℝ => e1 (s + a i)) = fun s => (s + a i) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
          ext s j; fin_cases j; simp [e1]
        rw [heq]; exact (contDiff_id.add contDiff_const).smul contDiff_const)
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      (u := fun t => (cosFun (ℓ i) r t : ℂ)) (v := φ)
      (u' := fun t => (cosFunDeriv (ℓ i) r t : ℂ)) (v' := deriv φ)
      (a := 0) (b := ℓ i)
      (fun t _ => (Complex.continuous_ofReal.comp (continuous_cosFun (ℓ i) r)).continuousAt.continuousWithinAt)
      (fun t _ => (hφ_cd.continuous.continuousAt.continuousWithinAt))
      (fun t _ => ((hasDerivAt_cosFun (ℓ := ℓ i) r t).ofReal_comp))
      (fun t _ => (hφ_cd.differentiable (by simp) t).hasDerivAt)
      ((Complex.continuous_ofReal.comp (continuous_cosFunDeriv (ℓ i) r)).intervalIntegrable _ _)
      ((hφ_cd.continuous_deriv (by simp)).intervalIntegrable _ _)
    simp only [hφ0, hφℓ, mul_zero, sub_self, zero_sub] at hibp
    -- `integral_mul_deriv_eq_deriv_mul_of_hasDerivAt` gives `∫ c * φ' = (c φ)| - ∫ c' * φ = - ∫ c' * φ`!
    simpa [sub_eq_add_neg] using hibp
  -- Enumerate `Fin k × ℕ` into `ℕ`.
  have : Infinite (Fin k × ℕ) := by
    have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
    infer_instance
  let eig_p (p : Fin k × ℕ) : ℝ := cosEig (ℓ p.1) p.2
  have heig_fin : ∀ t : ℝ, {p : Fin k × ℕ | eig_p p < t}.Finite := by
    intro t
    let M : Fin k → ℕ := fun i => Nat.ceil (ℓ i * Real.sqrt (max t 0) / Real.pi) + 1
    let N : ℕ := Finset.univ.sup M
    refine ((Finset.univ : Finset (Fin k)) ×ˢ Finset.range N).finite_toSet.subset fun ⟨i, r⟩ hr => ?_
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_univ,
      Finset.mem_range, true_and]
    change cosEig (ℓ i) r < t at hr
    have hsq : (Real.pi * (r : ℝ) / ℓ i) ^ 2 < max t 0 := hr.trans_le (le_max_left _ _)
    have hlt : Real.pi * (r : ℝ) / ℓ i < Real.sqrt (max t 0) :=
      (Real.lt_sqrt (by positivity [hℓ i])).mpr hsq
    have hr_lt : (r : ℝ) < ℓ i * Real.sqrt (max t 0) / Real.pi := by
      have hpi : 0 < Real.pi := Real.pi_pos
      have := (div_lt_iff₀ (hℓ i)).mp hlt
      exact (lt_div_iff₀ hpi).mpr (by linarith)
    have hr_nat : r < M i := lt_of_le_of_lt (Nat.le_ceil _ |> fun h => by
      exact_mod_cast (hr_lt.le.trans h)) (Nat.lt_succ_self _)
    exact lt_of_lt_of_le hr_nat (Finset.le_sup (f := M) (Finset.mem_univ i))
  obtain ⟨enum, henum_mono⟩ := exists_monotone_equiv_nat eig_p (fun _ => sq_nonneg _) heig_fin
  have heig0 : eig_p (enum 0) = 0 := by
    have hle : eig_p (enum 0) ≤ eig_p (⟨0, by omega⟩, 0) := by
      have h := henum_mono (Nat.zero_le (enum.symm (⟨0, by omega⟩, 0)))
      simpa [enum.apply_symm_apply] using h
    exact le_antisymm (hle.trans_eq (by simp [eig_p, cosEig])) (sq_nonneg _)
  have hbn_orth : Orthonormal ℂ (fun j : ℕ => B (enum j)) := by
    rw [orthonormal_iff_ite]; intro i j
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte, inner_self_eq_norm_sq_to_K, B.orthonormal.1 (enum i)]; norm_num
    · simp only [hij, ↓reduceIte]; exact B.orthonormal.2 (fun h => hij (enum.injective h))
  have hbn_bot : (Submodule.span ℂ (Set.range (fun j : ℕ => B (enum j))))ᗮ = ⊥ := by
    have hrange : Set.range (fun j : ℕ => B (enum j)) = Set.range B := by
      ext x; constructor
      · rintro ⟨j, rfl⟩; exact ⟨enum j, rfl⟩
      · rintro ⟨p, rfl⟩; exact ⟨enum.symm p, congr_arg B (enum.apply_symm_apply p)⟩
    rw [hrange, Submodule.eq_bot_iff]; intro x hx
    have h0 : ∀ p, inner ℂ (B p) x = 0 := fun p => hx (B p) (Submodule.subset_span ⟨p, rfl⟩)
    exact B.repr.injective (by
      ext p; rw [B.repr_apply_apply, map_zero, lp.coeFn_zero, Pi.zero_apply, h0 p])
  let bn : HilbertBasis ℕ ℂ (L2 Ω) := HilbertBasis.mkOfOrthogonalEqBot hbn_orth hbn_bot
  let NB : NeumannEigenbasis Ω :=
    { basis := bn
      eig := fun j => eig_p (enum j)
      eig_nonneg := fun _ => sq_nonneg _
      eig_zero := heig0
      eig_mono := henum_mono
      grad := fun j _ => dw (enum j)
      isWeakGrad := fun j => by
        simpa [bn, B, HilbertBasis.coe_mkOfOrthogonalEqBot] using hwg (enum j)
      weak_eq := fun j v hv hvg => by
        rcases hej : enum j with ⟨i, r⟩
        have hcomp_weak := hvg
        -- Restrict `v` and `hv 0` to `Ioo 0 (ℓ i)` and apply `cosFun_weak_endpoint`.
        let g : ℝ → ℂ := fun t => v (e1 (t + a i))
        let g' : ℝ → ℂ := fun t => hv 0 (e1 (t + a i))
        have hmp_shift : MeasurePreserving (fun t : ℝ => e1 (t + a i))
            (volume.restrict (Set.Ioo 0 (ℓ i))) (volume.restrict (comp i)) := by
          have h2 : MeasurePreserving (fun t : ℝ => e1 (t + a i)) volume volume :=
            hmp1.comp (measurePreserving_add_right volume (a i))
          have hpre : (fun t : ℝ => e1 (t + a i)) ⁻¹' comp i = Set.Ioo 0 (ℓ i) := by
            ext t
            change (a i < (e1 (t + a i)).ofLp 0 ∧ (e1 (t + a i)).ofLp 0 < b i) ↔ (0 < t ∧ t < b i - a i)
            have heval : (e1 (t + a i)).ofLp 0 = t + a i := rfl
            rw [heval]
            exact ⟨fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩⟩
          rw [← hpre]
          exact h2.restrict_preimage_emb (e1.measurableEmbedding.comp (measurableEmbedding_addRight (a i))) (comp i)
        have hg_L2 : MemLp g 2 (volume.restrict (Set.Ioo 0 (ℓ i))) :=
          ((Lp.memLp v).mono_measure (Measure.restrict_mono (hcomp_sub i) le_rfl)).comp_measurePreserving hmp_shift
        have hg'_L2 : MemLp g' 2 (volume.restrict (Set.Ioo 0 (ℓ i))) :=
          ((Lp.memLp (hv 0)).mono_measure (Measure.restrict_mono (hcomp_sub i) le_rfl)).comp_measurePreserving hmp_shift
        have hg_weak : ∀ ψ : ℝ → ℂ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
            tsupport ψ ⊆ Set.Ioo 0 (ℓ i) →
            ∫ t in Set.Ioo 0 (ℓ i), g t * deriv ψ t = - ∫ t in Set.Ioo 0 (ℓ i), g' t * ψ t := by
          intro ψ hψ_cd hψ_cs hψ_sub
          let Ψ : EuclideanSpace ℝ (Fin 1) → ℂ := fun x => ψ (x 0 - a i)
          have he1_cont : Continuous e1 := by
            have heq : (e1 : ℝ → EuclideanSpace ℝ (Fin 1)) = fun t => t • EuclideanSpace.single 0 1 := by
              ext t j; fin_cases j; simp [e1]
            rw [heq]; exact continuous_id.smul continuous_const
          have hΨ_test : TestFunction Ω Ψ := by
            let p0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
            let K_supp : Set (EuclideanSpace ℝ (Fin 1)) :=
              e1 '' ((fun s : ℝ => s + a i) '' tsupport ψ)
            have hK_comp : IsCompact K_supp :=
              (hψ_cs.isCompact.image (continuous_id.add continuous_const)).image he1_cont
            have hsupp_sub : Function.support Ψ ⊆ K_supp := fun x hx =>
              ⟨x 0, ⟨x 0 - a i, subset_tsupport ψ hx, by ring⟩, by ext j; fin_cases j; simp [e1]⟩
            refine ⟨hψ_cd.comp (p0.contDiff.sub contDiff_const),
              HasCompactSupport.of_support_subset_isCompact hK_comp hsupp_sub,
              (closure_minimal hsupp_sub hK_comp.isClosed).trans ?_⟩
            rintro _ ⟨t, ⟨s, hs, rfl⟩, rfl⟩
            exact hcomp_sub i (by simp [e1, comp]; have := hψ_sub hs; constructor <;> linarith [this.1, this.2])
          have hw_Ψ := hcomp_weak Ψ hΨ_test 0
          have hfd_Ψ : ∀ x, fderiv ℝ Ψ x (EuclideanSpace.single 0 1) = deriv ψ (x 0 - a i) := fun x => by
            let p0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
            have hlin : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) => y 0 - a i) p0 x :=
              p0.hasFDerivAt.sub_const (a i)
            have hcomp := ((hψ_cd.differentiable (by simp) (x 0 - a i)).hasDerivAt).hasFDerivAt.comp x hlin
            change fderiv ℝ (ψ ∘ fun y : EuclideanSpace ℝ (Fin 1) => y 0 - a i) x (EuclideanSpace.single 0 1) = _
            rw [hcomp.fderiv]; simp [p0]
          have hpull : ∀ (f : L2 Ω) (φ : ℝ → ℂ), (∀ t ∉ Set.Ioo 0 (ℓ i), φ t = 0) →
              ∫ x in Ω, f x * φ (x 0 - a i) = ∫ t in Set.Ioo 0 (ℓ i), f (e1 (t + a i)) * φ t := by
            intro f φ hzero
            have heq : ∫ x in Ω, f x * φ (x 0 - a i) = ∫ x in comp i, f x * φ (x 0 - a i) := by
              rw [← Set.inter_eq_self_of_subset_right (hcomp_sub i), ← setIntegral_indicator (hcomp_meas i)]
              refine setIntegral_congr_fun (by rw [hΩ_eq]; exact MeasurableSet.iUnion hcomp_meas) fun x _ => ?_
              by_cases hx : x ∈ comp i
              · simp [hx]
              · have hnot : x 0 - a i ∉ Set.Ioo 0 (ℓ i) := fun hm => hx ⟨by linarith [hm.1], by linarith [hm.2]⟩
                simp [hx, hzero _ hnot]
            rw [heq]
            have hpre' : e1 ⁻¹' comp i = Set.Ioo (a i) (b i) := by ext t; simp [e1, comp]
            have h1 := hmp1.setIntegral_preimage_emb e1.measurableEmbedding
              (fun x => f x * φ (x 0 - a i)) (comp i)
            rw [hpre'] at h1
            rw [← h1, setIntegral_congr_set Ioo_ae_eq_Ioc, setIntegral_congr_set Ioo_ae_eq_Ioc,
              ← intervalIntegral.integral_of_le (hab i).le,
              ← intervalIntegral.integral_of_le (hℓ i).le]
            simpa [e1, ℓ] using (intervalIntegral.integral_comp_add_right
              (fun t => f (e1 t) * φ (t - a i)) (a i) (a := 0) (b := ℓ i)).symm
          have hL_p := hpull v (deriv ψ) fun t ht => by
            have hnot : t ∉ tsupport ψ := fun h => ht (hψ_sub h)
            have heq : ψ =ᶠ[𝓝 t] 0 := by
              filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hnot] with s hs
              exact image_eq_zero_of_notMem_tsupport hs
            exact (hasDerivAt_const t (0 : ℂ) |>.congr_of_eventuallyEq heq).deriv
          have hR_p := hpull (hv 0) ψ fun t ht =>
            image_eq_zero_of_notMem_tsupport fun h => ht (hψ_sub h)
          simp_rw [hfd_Ψ] at hw_Ψ
          rw [hL_p, hR_p] at hw_Ψ
          exact hw_Ψ
        have hend := cosFun_weak_endpoint (r := r) (hℓ i) hg_L2 hg'_L2 hg_weak
        simp only [Fin.sum_univ_one]
        have hpull_inner : ∀ (f : L2 Ω) (c : ℝ → ℝ) (u : L2 Ω),
            (f : EuclideanSpace ℝ (Fin 1) → ℂ) =ᵐ[volume.restrict Ω]
              (comp i).indicator (fun x => (c (x 0 - a i) : ℂ)) →
            inner ℂ f u = ∫ t in Set.Ioo 0 (ℓ i), (c t : ℂ) * u (e1 (t + a i)) := by
          intro f c u hf
          rw [L2.inner_def]
          have hae : (fun x => inner ℂ (f x) (u x)) =ᵐ[volume.restrict Ω]
              (comp i).indicator (fun x => (c (x 0 - a i) : ℂ) * u x) := by
            filter_upwards [hf] with x hx
            rw [hx]; by_cases hxi : x ∈ comp i <;> simp [hxi, Complex.conj_ofReal, mul_comm]
          rw [integral_congr_ae hae, setIntegral_indicator (hcomp_meas i),
            Set.inter_eq_self_of_subset_right (hcomp_sub i)]
          have hpre' : e1 ⁻¹' comp i = Set.Ioo (a i) (b i) := by ext t; simp [e1, comp]
          have h1 := hmp1.setIntegral_preimage_emb e1.measurableEmbedding
            (fun x => (c (x 0 - a i) : ℂ) * u x) (comp i)
          rw [hpre'] at h1
          rw [← h1, setIntegral_congr_set Ioo_ae_eq_Ioc, setIntegral_congr_set Ioo_ae_eq_Ioc,
            ← intervalIntegral.integral_of_le (hab i).le,
            ← intervalIntegral.integral_of_le (hℓ i).le]
          simpa [e1, ℓ] using (intervalIntegral.integral_comp_add_right
            (fun t => (c (t - a i) : ℂ) * u (e1 t)) (a i) (a := 0) (b := ℓ i)).symm
        have hbn_eq : bn j = w (i, r) := by
          change bn j = _
          simp [bn, B, HilbertBasis.coe_mkOfOrthogonalEqBot, hej]
        rw [hbn_eq, hpull_inner (dw (i, r)) (cosFunDeriv (ℓ i) r) (hv 0) (MemLp.coeFn_toLp _),
          hpull_inner (w (i, r)) (cosFun (ℓ i) r) v (MemLp.coeFn_toLp _)]
        exact hend
      finite_sublevel := fun t => (heig_fin t).preimage enum.injective.injOn }
  -- Compute `neumannRieszMean Ω L = ∑ i : Fin k, ∑' r : ℕ, (L - (π r / ℓ i)²)_+^{1/2}`!
  have hmean_eq : neumannRieszMean Ω L =
      ∑ i : Fin k, ENNReal.ofReal (∑' r : ℕ, max (L - (Real.pi * (r : ℝ) / ℓ i) ^ 2) 0 ^ ((1 : ℝ) / 2)) := by
    unfold neumannRieszMean
    simp_rw [NB.neumannEigenvalue_eq]
    have hreidx : ∑' j : ℕ, (ENNReal.ofReal L - ENNReal.ofReal (eig_p (enum j))) ^ ((1 : ℝ) / 2) =
        ∑' p : Fin k × ℕ, (ENNReal.ofReal L - ENNReal.ofReal (eig_p p)) ^ ((1 : ℝ) / 2) :=
      Equiv.tsum_eq enum (fun p => (ENNReal.ofReal L - ENNReal.ofReal (eig_p p)) ^ ((1 : ℝ) / 2))
    rw [hreidx, tsum_prod', tsum_fintype]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hterm : ∀ r : ℕ,
        (ENNReal.ofReal L - ENNReal.ofReal (eig_p (i, r))) ^ ((1 : ℝ) / 2) =
          ENNReal.ofReal (max (L - (Real.pi * (r : ℝ) / ℓ i) ^ 2) 0 ^ ((1 : ℝ) / 2)) := fun r => by
      have hsq_nn : 0 ≤ eig_p (i, r) := sq_nonneg _
      rw [← ENNReal.ofReal_sub _ hsq_nn,
        ← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
      congr 1
      dsimp only [eig_p, cosEig]
      by_cases hle : L ≤ (Real.pi * (r : ℝ) / ℓ i) ^ 2
      · rw [max_eq_right (by linarith), ENNReal.ofReal_zero,
          ENNReal.ofReal_eq_zero.mpr (by linarith)]
      · rw [max_eq_left (by linarith)]
    simp_rw [hterm]
    -- Use `ENNReal.ofReal_tsum_of_nonneg` since only finitely many terms are nonzero.
    have hfin_supp : {r : ℕ | max (L - (Real.pi * (r : ℝ) / ℓ i) ^ 2) 0 ^ ((1 : ℝ) / 2) ≠ 0}.Finite := by
      refine (heig_fin L).image Prod.snd |>.subset fun r hr => ?_
      refine ⟨(i, r), ?_, rfl⟩
      by_contra hge
      exact hr (by
        have hle : L ≤ eig_p (i, r) := le_of_not_gt hge
        have : L - (Real.pi * (r : ℝ) / ℓ i) ^ 2 ≤ 0 := by dsimp [eig_p, cosEig] at hle; linarith
        simp [max_eq_right this])
    exact (ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)
      (summable_of_ne_finset_zero (s := hfin_supp.toFinset) fun r hr => by
        by_contra hne; exact hr (hfin_supp.mem_toFinset.mpr hne))).symm
  rw [hmean_eq, semiclassicalConstant_half_one, hvol_Ω,
    show (((1 : ℝ) + 1) / 2) = 1 by norm_num, Real.rpow_one,
    Finset.mul_sum, Finset.sum_mul,
    ← ENNReal.ofReal_sum_of_nonneg fun i _ => tsum_nonneg fun _ => by positivity]
  have hterm_lt : ∀ i : Fin k, 1 / 4 * ℓ i * L <
      ∑' r : ℕ, max (L - (Real.pi * (r : ℝ) / ℓ i) ^ 2) 0 ^ ((1 : ℝ) / 2) := fun i => by
    have hlt := interval_riesz_gt (hℓ i) hL_pos
    convert hlt using 1
    · ring
    · exact tsum_congr fun r => (Real.sqrt_eq_rpow _).symm
  have hsum_pos : 0 < ∑ i : Fin k, ∑' r : ℕ, max (L - (Real.pi * (r : ℝ) / ℓ i) ^ 2) 0 ^ ((1 : ℝ) / 2) :=
    lt_of_le_of_lt (Finset.sum_nonneg fun i _ => by positivity [hℓ i])
      (Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr (⟨⟨0, by omega⟩⟩ : Nonempty (Fin k)))
        fun i _ => hterm_lt i)
  exact (ENNReal.ofReal_lt_ofReal_iff hsum_pos).mpr
    (Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr (⟨⟨0, by omega⟩⟩ : Nonempty (Fin k)))
      fun i _ => hterm_lt i)

/-- Explicit Neumann eigenbasis on a bounded open interval `{x : ℝ¹ | x 0 ∈ Ioo a b}`
with eigenvalues `cosEig (b - a) r = (π r / (b - a))²`. -/
theorem interval_exists_neumannEigenbasis {a b : ℝ} (hab : a < b) :
    ∃ (e : ℕ ≃ ℕ) (NB : NeumannEigenbasis {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Ioo a b}),
      ∀ j : ℕ, NB.eig j = cosEig (b - a) (e j) := by
  let Ω : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Set.Ioo a b}
  let ℓ : ℝ := b - a
  have hℓ : 0 < ℓ := sub_pos.mpr hab
  have hΩ_open : IsOpen Ω := isOpen_Ioo.preimage (EuclideanSpace.proj 0).continuous
  have hΩ_meas : MeasurableSet Ω := hΩ_open.measurableSet
  let e1 : ℝ ≃ᵐ EuclideanSpace ℝ (Fin 1) :=
    (MeasurableEquiv.funUnique (Fin 1) ℝ).symm.trans (MeasurableEquiv.toLp 2 (Fin 1 → ℝ))
  have hmp1 : MeasurePreserving e1 volume volume :=
    ((PiLp.volume_preserving_ofLp (Fin 1)).symm (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm).comp
      ((volume_preserving_funUnique (Fin 1) ℝ).symm)
  have hpre : e1 ⁻¹' Ω = Set.Ioo a b := by ext t; simp [e1, Ω]
  have hmem_L2 : ∀ (f : ℝ → ℝ), Continuous f →
      MemLp (fun x : EuclideanSpace ℝ (Fin 1) => (f (x 0 - a) : ℂ)) 2 (volume.restrict Ω) := by
    intro f hf
    obtain ⟨t0, _, ht0⟩ := (isCompact_Icc (a := a) (b := b)).exists_isMaxOn
      ⟨a, le_rfl, hab.le⟩ (hf.comp (continuous_id.sub continuous_const)).norm.continuousOn
    haveI : IsFiniteMeasure (volume.restrict Ω) := ⟨by
      rw [Measure.restrict_apply_univ, ← hmp1.measure_preimage_equiv (s := Ω), hpre, Real.volume_Ioo]
      exact ENNReal.ofReal_lt_top⟩
    refine (memLp_const ‖f (t0 - a)‖).mono'
      (Complex.continuous_ofReal.comp (hf.comp ((EuclideanSpace.proj 0).continuous.sub continuous_const))).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hΩ_meas] with x hx
    rw [Complex.norm_real]
    exact ht0 ⟨hx.1.le, hx.2.le⟩
  let w (r : ℕ) : L2 Ω := (hmem_L2 (cosFun ℓ r) (continuous_cosFun ℓ r)).toLp _
  let dw (r : ℕ) : L2 Ω := (hmem_L2 (cosFunDeriv ℓ r) (continuous_cosFunDeriv ℓ r)).toLp _
  have hpull_inner : ∀ (f : L2 Ω) (c : ℝ → ℝ) (u : L2 Ω),
      (f : EuclideanSpace ℝ (Fin 1) → ℂ) =ᵐ[volume.restrict Ω] (fun x => (c (x 0 - a) : ℂ)) →
      inner ℂ f u = ∫ t in Set.Ioo 0 ℓ, (c t : ℂ) * u (e1 (t + a)) := by
    intro f c u hf
    rw [L2.inner_def]
    have hae : (fun x => inner ℂ (f x) (u x)) =ᵐ[volume.restrict Ω]
        fun x => (c (x 0 - a) : ℂ) * u x := by
      filter_upwards [hf] with x hx; rw [hx]; simp [Complex.conj_ofReal, mul_comm]
    rw [integral_congr_ae hae]
    have h1 := hmp1.setIntegral_preimage_emb e1.measurableEmbedding
      (fun x => (c (x 0 - a) : ℂ) * u x) Ω
    rw [hpre] at h1
    rw [← h1, setIntegral_congr_set Ioo_ae_eq_Ioc, setIntegral_congr_set Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le hab.le, ← intervalIntegral.integral_of_le hℓ.le]
    simpa [e1, ℓ] using (intervalIntegral.integral_comp_add_right
      (fun t => (c (t - a) : ℂ) * u (e1 t)) a (a := 0) (b := ℓ)).symm
  have hw_orth : Orthonormal ℂ w := by
    rw [orthonormal_iff_ite]; intro r₁ r₂
    rw [hpull_inner (w r₁) (cosFun ℓ r₁) (w r₂) (MemLp.coeFn_toLp _)]
    have hae_r2 : (fun t => (w r₂) (e1 (t + a))) =ᵐ[volume.restrict (Set.Ioo 0 ℓ)]
        fun t => (cosFun ℓ r₂ t : ℂ) := by
      have h1 : ∀ᵐ x ∂(volume.restrict Ω), (w r₂) x = (cosFun ℓ r₂ (x 0 - a) : ℂ) := MemLp.coeFn_toLp _
      have hmp_res : MeasurePreserving e1 (volume.restrict (Set.Ioo a b)) (volume.restrict Ω) := by
        rw [← hpre]; exact hmp1.restrict_preimage_emb e1.measurableEmbedding Ω
      have h2 : ∀ᵐ t ∂(volume.restrict (Set.Ioo a b)), (w r₂) (e1 t) = (cosFun ℓ r₂ (t - a) : ℂ) := by
        filter_upwards [hmp_res.quasiMeasurePreserving.ae h1] with t ht; simpa [e1] using ht
      have hshift : MeasurePreserving (fun t : ℝ => t + a) (volume.restrict (Set.Ioo 0 ℓ)) (volume.restrict (Set.Ioo a b)) := by
        have hm := measurePreserving_add_right (volume : Measure ℝ) a
        have hpre' : (fun t : ℝ => t + a) ⁻¹' Set.Ioo a b = Set.Ioo 0 ℓ := by
          ext t; exact ⟨fun ⟨h1', h2'⟩ => ⟨by linarith, by linarith⟩, fun ⟨h1', h2'⟩ => ⟨by linarith, by linarith⟩⟩
        rw [← hpre']; exact hm.restrict_preimage_emb (measurableEmbedding_addRight a) _
      filter_upwards [hshift.quasiMeasurePreserving.ae h2] with t ht; simpa using ht
    rw [integral_congr_ae (hae_r2.mono fun t ht => congrArg ((cosFun ℓ r₁ t : ℂ) * ·) ht),
      setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hℓ.le]
    have h := integral_cosFun_mul_cosFun hℓ r₁ r₂
    have heq : (fun t : ℝ => (cosFun ℓ r₁ t : ℂ) * (cosFun ℓ r₂ t : ℂ)) =
        fun t => ((cosFun ℓ r₁ t * cosFun ℓ r₂ t : ℝ) : ℂ) := by ext t; push_cast; rfl
    rw [heq, intervalIntegral.integral_ofReal, h]
    split_ifs <;> simp
  have hw_bot : (Submodule.span ℂ (Set.range w))ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro u hu
    have hu_orth : ∀ r, ∫ t in Set.Ioo 0 ℓ, (cosFun ℓ r t : ℂ) * u (e1 (t + a)) = 0 := fun r => by
      rw [← hpull_inner (w r) (cosFun ℓ r) u (MemLp.coeFn_toLp _)]
      exact hu (w r) (Submodule.subset_span ⟨r, rfl⟩)
    have hshift : MeasurePreserving (fun t : ℝ => t + a) (volume.restrict (Set.Ioo 0 ℓ)) (volume.restrict (Set.Ioo a b)) := by
      have hm := measurePreserving_add_right (volume : Measure ℝ) a
      have hpre' : (fun t : ℝ => t + a) ⁻¹' Set.Ioo a b = Set.Ioo 0 ℓ := by
        ext t; exact ⟨fun ⟨h1', h2'⟩ => ⟨by linarith, by linarith⟩, fun ⟨h1', h2'⟩ => ⟨by linarith, by linarith⟩⟩
      rw [← hpre']; exact hm.restrict_preimage_emb (measurableEmbedding_addRight a) _
    have hmp_res : MeasurePreserving e1 (volume.restrict (Set.Ioo a b)) (volume.restrict Ω) := by
      rw [← hpre]; exact hmp1.restrict_preimage_emb e1.measurableEmbedding Ω
    let g : ℝ → ℂ := fun t => u (e1 (t + a))
    have hg_L2 : MemLp g 2 (volume.restrict (Set.Ioo 0 ℓ)) :=
      (Lp.memLp u).comp_measurePreserving (hmp_res.comp hshift)
    have hg0 : g =ᵐ[volume.restrict (Set.Ioo 0 ℓ)] 0 :=
      cosFun_complete hℓ hg_L2 fun r => by
        rw [intervalIntegral.integral_of_le hℓ.le, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
        exact hu_orth r
    apply Lp.ext
    let e_inv : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ := e1.symm.trans (MeasurableEquiv.addRight (-a))
    have hpre_e : e_inv ⁻¹' Set.Ioo 0 ℓ = Ω := by
      ext x
      have hx : e_inv x = x 0 - a := by simp [e_inv, e1, sub_eq_add_neg]
      simp only [Set.mem_preimage, Set.mem_Ioo, Ω, Set.mem_ofPred_eq, hx, ℓ]
      exact ⟨fun ⟨h1', h2'⟩ => ⟨by linarith, by linarith⟩, fun ⟨h1', h2'⟩ => ⟨by linarith, by linarith⟩⟩
    have hmp_inv : MeasurePreserving e_inv (volume.restrict Ω) (volume.restrict (Set.Ioo 0 ℓ)) := by
      rw [← hpre_e]
      exact ((measurePreserving_add_right (volume : Measure ℝ) (-a)).comp hmp1.symm).restrict_preimage_emb
        e_inv.measurableEmbedding (Set.Ioo 0 ℓ)
    filter_upwards [hmp_inv.quasiMeasurePreserving.ae hg0, Lp.coeFn_zero ℂ 2 (volume.restrict Ω)] with x hx hz
    have hxeq : e1 (e_inv x + a) = x := by ext i; fin_cases i; simp [e_inv, e1]
    have hx' : (u (e1 (e_inv x + a)) : ℂ) = 0 := hx
    rw [hxeq] at hx'
    exact hx'.trans hz.symm
  let B : HilbertBasis ℕ ℂ (L2 Ω) := HilbertBasis.mkOfOrthogonalEqBot hw_orth hw_bot
  let l1 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    ((ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ).symm.trans
      (EuclideanSpace.equiv (Fin 1) ℝ).symm).toContinuousLinearMap
  have hl1_eq : ∀ t : ℝ, l1 t = e1 t := fun t => by ext i; fin_cases i; simp [l1, e1]
  have hl1_one : l1 1 = EuclideanSpace.single 0 1 := by ext i; fin_cases i; simp [l1]
  have hwg : ∀ r : ℕ, IsWeakGradient Ω (w r) (fun _ => dw r) := fun r => by
    intro ψ hψ i; fin_cases i
    change ∫ x in Ω, (w r) x * fderiv ℝ ψ x (EuclideanSpace.single 0 1) =
      - ∫ x in Ω, (dw r) x * ψ x
    have hL_ae : (fun x => (w r) x * fderiv ℝ ψ x (EuclideanSpace.single 0 1)) =ᵐ[volume.restrict Ω]
        fun x => (cosFun ℓ r (x 0 - a) : ℂ) * deriv (fun t => ψ (e1 t)) (x 0) :=
      (MemLp.coeFn_toLp _).mono fun x hx => by
        dsimp only; rw [hx]; congr 1
        have hd : DifferentiableAt ℝ ψ x := (hψ.1.differentiable (by simp)).differentiableAt
        have hde : HasDerivAt (fun t : ℝ => e1 t) (EuclideanSpace.single 0 1) (x 0) := by
          have hfn : (fun t : ℝ => e1 t) = l1 := funext fun t => (hl1_eq t).symm
          rw [hfn, ← hl1_one]
          simpa using l1.hasFDerivAt.comp_hasDerivAt (x 0) (hasDerivAt_id (x 0))
        have hxeq : e1 (x 0) = x := by ext j; fin_cases j; simp [e1]
        have hcomp := (hxeq.symm ▸ hd.hasFDerivAt).comp_hasDerivAt (x 0) hde
        have hcd : deriv (fun t => ψ (e1 t)) (x 0) = fderiv ℝ ψ (e1 (x 0)) (EuclideanSpace.single 0 1) :=
          hcomp.deriv
        rw [hxeq] at hcd; exact hcd.symm
    have hR_ae : (fun x => (dw r) x * ψ x) =ᵐ[volume.restrict Ω]
        fun x => (cosFunDeriv ℓ r (x 0 - a) : ℂ) * ψ (e1 (x 0)) :=
      (MemLp.coeFn_toLp _).mono fun x hx => by
        dsimp only; rw [hx]
        have hxeq : e1 (x 0) = x := by ext j; fin_cases j; simp [e1]
        rw [hxeq]
    rw [integral_congr_ae hL_ae, integral_congr_ae hR_ae]
    have hL_i : ∫ x in Ω, (cosFun ℓ r (x 0 - a) : ℂ) * deriv (fun t => ψ (e1 t)) (x 0) =
        ∫ t in Set.Ioo a b, (cosFun ℓ r (t - a) : ℂ) * deriv (fun s => ψ (e1 s)) t := by
      have h1 := hmp1.setIntegral_preimage_emb e1.measurableEmbedding
        (fun x => (cosFun ℓ r (x 0 - a) : ℂ) * deriv (fun t => ψ (e1 t)) (x 0)) Ω
      rw [hpre] at h1; simpa [e1] using h1.symm
    have hR_i : ∫ x in Ω, (cosFunDeriv ℓ r (x 0 - a) : ℂ) * ψ (e1 (x 0)) =
        ∫ t in Set.Ioo a b, (cosFunDeriv ℓ r (t - a) : ℂ) * ψ (e1 t) := by
      have h1 := hmp1.setIntegral_preimage_emb e1.measurableEmbedding
        (fun x => (cosFunDeriv ℓ r (x 0 - a) : ℂ) * ψ (e1 (x 0))) Ω
      rw [hpre] at h1; simpa [e1] using h1.symm
    rw [hL_i, hR_i, setIntegral_congr_set Ioo_ae_eq_Ioc, setIntegral_congr_set Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le hab.le, ← intervalIntegral.integral_of_le hab.le]
    let φ : ℝ → ℂ := fun t => ψ (e1 t)
    have hfn_e1 : (fun t : ℝ => e1 t) = l1 := funext fun t => (hl1_eq t).symm
    have hφ_cd : ContDiff ℝ 1 φ :=
      (hψ.1.of_le (by norm_cast)).comp (show ContDiff ℝ 1 (fun t : ℝ => e1 t) by rw [hfn_e1]; exact l1.contDiff)
    have he1_cont : Continuous (fun t : ℝ => e1 t) := by rw [hfn_e1]; exact l1.continuous
    have hφ_a : φ a = 0 := image_eq_zero_of_notMem_tsupport fun ht => by
      have hmem : e1 a ∈ Ω := hψ.2.2 (tsupport_comp_subset_preimage ψ he1_cont ht)
      exact (by simpa [Ω, e1] using hmem.1 : a < a).false
    have hφ_b : φ b = 0 := image_eq_zero_of_notMem_tsupport fun ht => by
      have hmem : e1 b ∈ Ω := hψ.2.2 (tsupport_comp_subset_preimage ψ he1_cont ht)
      exact (by simpa [Ω, e1] using hmem.2 : b < b).false
    have hderiv_prod : ∀ t, HasDerivAt (fun s => (cosFun ℓ r (s - a) : ℂ) * φ s)
        ((cosFunDeriv ℓ r (t - a) : ℂ) * φ t + (cosFun ℓ r (t - a) : ℂ) * deriv φ t) t := fun t => by
      have hc : HasDerivAt (fun s => (cosFun ℓ r (s - a) : ℂ)) (cosFunDeriv ℓ r (t - a) : ℂ) t := by
        have h1 : HasDerivAt (fun s => cosFun ℓ r (s - a)) (cosFunDeriv ℓ r (t - a)) t := by
          simpa [Function.comp_def] using (hasDerivAt_cosFun (ℓ := ℓ) r (t - a)).comp t ((hasDerivAt_id t).sub_const a)
        simpa [Function.comp_def] using Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t h1
      exact hc.mul (hφ_cd.differentiable (by norm_num) t).hasDerivAt
    have hint1 : IntervalIntegrable (fun t => (cosFunDeriv ℓ r (t - a) : ℂ) * φ t) volume a b :=
      ((Complex.continuous_ofReal.comp ((continuous_cosFunDeriv ℓ r).comp (continuous_id.sub continuous_const))).mul hφ_cd.continuous).intervalIntegrable a b
    have hint2 : IntervalIntegrable (fun t => (cosFun ℓ r (t - a) : ℂ) * deriv φ t) volume a b :=
      ((Complex.continuous_ofReal.comp ((continuous_cosFun ℓ r).comp (continuous_id.sub continuous_const))).mul (hφ_cd.continuous_deriv le_rfl)).intervalIntegrable a b
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => hderiv_prod t) (hint1.add hint2)
    rw [intervalIntegral.integral_add hint1 hint2, hφ_a, hφ_b] at hftc
    simp only [mul_zero, sub_self] at hftc
    exact eq_neg_of_add_eq_zero_right hftc
  have hweak : ∀ (r : ℕ) (v : L2 Ω) (hv : Fin 1 → L2 Ω), IsWeakGradient Ω v hv →
      ∑ i : Fin 1, inner ℂ (dw r) (hv i) = (cosEig ℓ r : ℂ) * inner ℂ (w r) v := by
    intro r v hv hvg
    have hshift : MeasurePreserving (fun t : ℝ => t + a) (volume.restrict (Set.Ioo 0 ℓ)) (volume.restrict (Set.Ioo a b)) := by
      have hm := measurePreserving_add_right (volume : Measure ℝ) a
      have hpre' : (fun t : ℝ => t + a) ⁻¹' Set.Ioo a b = Set.Ioo 0 ℓ := by
        ext t; exact ⟨fun ⟨h1', h2'⟩ => ⟨by linarith, by linarith⟩, fun ⟨h1', h2'⟩ => ⟨by linarith, by linarith⟩⟩
      rw [← hpre']; exact hm.restrict_preimage_emb (measurableEmbedding_addRight a) _
    have hmp_res : MeasurePreserving e1 (volume.restrict (Set.Ioo a b)) (volume.restrict Ω) := by
      rw [← hpre]; exact hmp1.restrict_preimage_emb e1.measurableEmbedding Ω
    have hend := cosFun_weak_endpoint (r := r) hℓ
      ((Lp.memLp v).comp_measurePreserving (hmp_res.comp hshift))
      ((Lp.memLp (hv 0)).comp_measurePreserving (hmp_res.comp hshift))
      (fun ψ hψ_cd hψ_supp hψ_sub => by
        let Ψ : EuclideanSpace ℝ (Fin 1) → ℂ := fun x => ψ (x 0 - a)
        let e1H : EuclideanSpace ℝ (Fin 1) ≃ₜ ℝ :=
          ((EuclideanSpace.equiv (Fin 1) ℝ).trans (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ)).toHomeomorph
        have hΨ_test : TestFunction Ω Ψ :=
          ⟨hψ_cd.comp (show ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : EuclideanSpace ℝ (Fin 1) => x 0 - a) from
              (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).contDiff.sub contDiff_const),
            hψ_supp.comp_homeomorph (e1H.trans (Homeomorph.addRight (-a))),
            fun x hx => by
              have hm : x 0 - a ∈ tsupport ψ :=
                tsupport_comp_subset_preimage ψ ((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.sub continuous_const) hx
              have hi := hψ_sub hm
              exact ⟨by linarith [hi.1], by linarith [hi.2]⟩⟩
        have hw_Ψ := hvg Ψ hΨ_test 0
        have hfd_Ψ : ∀ x, fderiv ℝ Ψ x (EuclideanSpace.single 0 1) = deriv ψ (x 0 - a) := fun x => by
          have hlin : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) => y 0 - a) (EuclideanSpace.proj (𝕜 := ℝ) 0) x :=
            (EuclideanSpace.proj (𝕜 := ℝ) 0).hasFDerivAt.sub_const a
          have hcomp := (hψ_cd.differentiable (by simp) (x 0 - a)).hasDerivAt.hasFDerivAt.comp x hlin
          change fderiv ℝ (ψ ∘ fun y : EuclideanSpace ℝ (Fin 1) => y 0 - a) x (EuclideanSpace.single 0 1) = _
          rw [hcomp.fderiv]; simp
        simp_rw [hfd_Ψ] at hw_Ψ
        have hpull : ∀ (f : L2 Ω) (φ : ℝ → ℂ),
            ∫ x in Ω, f x * φ (x 0 - a) = ∫ t in Set.Ioo 0 ℓ, f (e1 (t + a)) * φ t := fun f φ => by
          have h1 := hmp1.setIntegral_preimage_emb e1.measurableEmbedding (fun x => f x * φ (x 0 - a)) Ω
          rw [hpre] at h1
          rw [← h1, setIntegral_congr_set Ioo_ae_eq_Ioc, setIntegral_congr_set Ioo_ae_eq_Ioc,
            ← intervalIntegral.integral_of_le hab.le, ← intervalIntegral.integral_of_le hℓ.le]
          simpa [e1, ℓ] using (intervalIntegral.integral_comp_add_right
            (fun t => f (e1 t) * φ (t - a)) a (a := 0) (b := ℓ)).symm
        rw [hpull v (deriv ψ), hpull (hv 0) ψ] at hw_Ψ; exact hw_Ψ)
    simp only [Fin.sum_univ_one]
    rw [hpull_inner (dw r) (cosFunDeriv ℓ r) (hv 0) (MemLp.coeFn_toLp _),
      hpull_inner (w r) (cosFun ℓ r) v (MemLp.coeFn_toLp _)]
    exact hend
  refine ⟨Equiv.refl ℕ,
    { basis := B
      eig := cosEig ℓ
      eig_nonneg := fun _ => sq_nonneg _
      eig_zero := by simp [cosEig]
      eig_mono := fun i j hij => by
        unfold cosEig
        exact pow_le_pow_left₀ (by positivity) (by gcongr) 2
      grad := fun r _ => dw r
      isWeakGrad := fun r => by simpa [B, HilbertBasis.coe_mkOfOrthogonalEqBot] using hwg r
      weak_eq := fun r v hv hvg => by simpa [B, HilbertBasis.coe_mkOfOrthogonalEqBot] using hweak r v hv hvg
      finite_sublevel := fun t => by
        refine (Set.finite_lt_nat (Nat.ceil (ℓ * Real.sqrt (max t 0) / Real.pi) + 1)).subset fun r hr => ?_
        have hlt : (Real.pi * (r : ℝ) / ℓ) ^ 2 < max t 0 := lt_of_lt_of_le hr (le_max_left _ _)
        have h1 : Real.pi * (r : ℝ) / ℓ < Real.sqrt (max t 0) :=
          (Real.lt_sqrt (by positivity)).mpr hlt
        have h2 : (r : ℝ) < ℓ * Real.sqrt (max t 0) / Real.pi :=
          (lt_div_iff₀ Real.pi_pos).mpr (by linarith [(div_lt_iff₀ hℓ).mp h1])
        exact Nat.lt_succ_of_lt (Nat.lt_ceil.mpr h2) }, fun _ => rfl⟩

/-- Theorem `thm:half` in dimension `d = 1`: for every nonempty bounded Lipschitz open set
`Ω ⊂ ℝ¹` and every `L > 0`, `R_Ω(L) > L^{cl}_{1/2, 1} |Ω| L`. -/
theorem half_order_dim_one {Ω : Set (EuclideanSpace ℝ (Fin 1))} (hne : Ω.Nonempty)
    (hL : IsBoundedLipschitzOpen 1 Ω) {L : ℝ} (hL_pos : 0 < L) :
    ENNReal.ofReal (semiclassicalConstant (1 / 2) 1 * (volume Ω).toReal *
      L ^ (((1 : ℝ) + 1) / 2)) <
      neumannRieszMean Ω L :=
  half_order_dim_one_of_components (components_dim_one hne hL) hL_pos

end NeumannHalfOrder
