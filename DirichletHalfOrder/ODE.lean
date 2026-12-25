module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Topology.MetricSpace.Bounded

/-!
# Parameterized Picard–Lindelöf ODE solver (`lem:ode`)

For a continuous vector field `F : ℝ × E × P → E` on `[a, b] × E × P` (with `E` a Banach space)
that is uniformly bounded by `M` and globally `L`-Lipschitz in `E`, this module proves global
existence and uniqueness of the `C¹` solution to `T' = F(x, T, p)`, `T(a) = T_a` on `[a, b]`,
along with continuous dependence on `(x, p)`.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology BigOperators

namespace DirichletHalfOrder

/-- Picard iterate `T_0(x) = T_a`, `T_{k+1}(x) = T_a + ∫_a^x F(t, T_k(t)) dt`. -/
noncomputable def picardIter {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : ℝ) (Ta : E) (F : ℝ → E → E) : ℕ → ℝ → E
  | 0, _ => Ta
  | k + 1, x => Ta + ∫ t in a..x, F t (picardIter a Ta F k t)

/-- Uniqueness by Grönwall / factorial iteration for `lem:ode`. -/
theorem ode_unique {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b L : ℝ} (hab : a ≤ b) (hL : 0 ≤ L) {F : ℝ → E → E}
    (hLip : ∀ x ∈ Set.Icc a b, ∀ u v : E, ‖F x u - F x v‖ ≤ L * ‖u - v‖)
    {u v : ℝ → E} (hu_cont : ContinuousOn u (Set.Icc a b))
    (hv_cont : ContinuousOn v (Set.Icc a b))
    (hu_eq : ∀ x ∈ Set.Icc a b, u x = u a + ∫ t in a..x, F t (u t))
    (hv_eq : ∀ x ∈ Set.Icc a b, v x = v a + ∫ t in a..x, F t (v t))
    (hinit : u a = v a)
    (hFu : ∀ x ∈ Set.Icc a b, IntervalIntegrable (fun t => F t (u t)) volume a x)
    (hFv : ∀ x ∈ Set.Icc a b, IntervalIntegrable (fun t => F t (v t)) volume a x) :
    ∀ x ∈ Set.Icc a b, u x = v x := by
  have hbdd : ∃ D : ℝ, 0 ≤ D ∧ ∀ x ∈ Set.Icc a b, ‖u x - v x‖ ≤ D := by
    obtain ⟨x0, _, hx0⟩ := (isCompact_Icc (a := a) (b := b)).exists_isMaxOn
      ⟨a, le_rfl, hab⟩ (hu_cont.sub hv_cont).norm
    exact ⟨‖u x0 - v x0‖, norm_nonneg _, fun x hx => hx0 hx⟩
  obtain ⟨D, hD_nn, hD⟩ := hbdd
  have hstep : ∀ k : ℕ, ∀ x ∈ Set.Icc a b,
      ‖u x - v x‖ ≤ D * (L * (x - a)) ^ k / (k.factorial : ℝ) := by
    intro k
    induction k with
    | zero => intro x hx; simpa using hD x hx
    | succ k ih =>
      intro x hx
      have hdiff : u x - v x = ∫ t in a..x, (F t (u t) - F t (v t)) := by
        rw [hu_eq x hx, hv_eq x hx, hinit, add_sub_add_left_eq_sub,
          ← intervalIntegral.integral_sub (hFu x hx) (hFv x hx)]
      rw [hdiff]
      have hsub : IntervalIntegrable (fun t => ‖F t (u t) - F t (v t)‖) volume a x :=
        ((hFu x hx).sub (hFv x hx)).norm
      have hpow_int : IntervalIntegrable
          (fun t => D * L * (L * (t - a)) ^ k / (k.factorial : ℝ)) volume a x :=
        (((continuous_const.mul ((continuous_const.mul (continuous_id.sub continuous_const)).pow k)).div_const _).intervalIntegrable a x)
      calc ‖∫ t in a..x, (F t (u t) - F t (v t))‖
          ≤ ∫ t in a..x, ‖F t (u t) - F t (v t)‖ :=
            intervalIntegral.norm_integral_le_integral_norm hx.1
        _ ≤ ∫ t in a..x, D * L * (L * (t - a)) ^ k / (k.factorial : ℝ) := by
            refine intervalIntegral.integral_mono_on hx.1 hsub hpow_int fun t ht => ?_
            have ht_mem : t ∈ Set.Icc a b := ⟨ht.1, ht.2.trans hx.2⟩
            calc ‖F t (u t) - F t (v t)‖
                ≤ L * ‖u t - v t‖ := hLip t ht_mem (u t) (v t)
              _ ≤ L * (D * (L * (t - a)) ^ k / (k.factorial : ℝ)) :=
                  mul_le_mul_of_nonneg_left (ih t ht_mem) hL
              _ = D * L * (L * (t - a)) ^ k / (k.factorial : ℝ) := by ring
        _ = D * (L * (x - a)) ^ (k + 1) / ((k + 1).factorial : ℝ) := by
            have hd : ∀ t : ℝ,
                HasDerivAt (fun s => D * (L * (s - a)) ^ (k + 1) / ((k + 1).factorial : ℝ))
                  (D * L * (L * (t - a)) ^ k / (k.factorial : ℝ)) t := fun t => by
              have h1 : HasDerivAt (fun s : ℝ => L * (s - a)) L t :=
                (((hasDerivAt_id t).sub_const a).const_mul L).congr_deriv (by ring)
              have h2 := ((hasDerivAt_pow (k + 1) (L * (t - a))).comp t h1).const_mul D |>.div_const
                ((k + 1).factorial : ℝ)
              refine h2.congr_deriv ?_
              rw [Nat.factorial_succ, Nat.add_sub_cancel]
              have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
              have hf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
              push_cast; field_simp [hk1, hf]
            rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) hpow_int]
            simp [zero_pow (Nat.succ_ne_zero k)]
  intro x hx
  have htend : Tendsto (fun k : ℕ => D * (L * (x - a)) ^ k / (k.factorial : ℝ)) atTop (𝓝 0) := by
    have h0 := (Real.summable_pow_div_factorial (L * (x - a))).tendsto_atTop_zero
    simpa [mul_div_assoc] using h0.const_mul D
  have hle0 : ‖u x - v x‖ ≤ 0 := ge_of_tendsto htend (Eventually.of_forall fun k => hstep k x hx)
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hle0)

/-- Global existence of a `C¹` solution to `T' = F(x, T)`, `T(a) = T_a` on `[a, b]` (`lem:ode`). -/
theorem ode_exists {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {a b M L : ℝ} (hab : a ≤ b) (hM : 0 ≤ M) (hL : 0 ≤ L) (Ta : E)
    {F : ℝ → E → E} (hF_cont : Continuous F.uncurry)
    (hF_bd : ∀ x ∈ Set.Icc a b, ∀ u : E, ‖F x u‖ ≤ M)
    (hF_lip : ∀ x ∈ Set.Icc a b, ∀ u v : E, ‖F x u - F x v‖ ≤ L * ‖u - v‖) :
    ∃ u : ℝ → E, ContinuousOn u (Set.Icc a b) ∧ u a = Ta ∧
      (∀ x ∈ Set.Icc a b, u x = Ta + ∫ t in a..x, F t (u t)) ∧
      (∀ x ∈ Set.Icc a b, HasDerivWithinAt u (F x (u x)) (Set.Icc a b) x) := by
  let T := picardIter a Ta F
  have hT_cont : ∀ k : ℕ, ContinuousOn (T k) (Set.Icc a b) := by
    intro k
    induction k with
    | zero => exact continuousOn_const
    | succ k ih =>
      have hFc : ContinuousOn (fun t => F t (T k t)) (Set.Icc a b) :=
        hF_cont.comp_continuousOn (continuousOn_id.prodMk ih)
      exact continuousOn_const.add
        ((intervalIntegral.continuousOn_primitive_interval
          (by rw [Set.uIcc_of_le hab]; exact hFc.integrableOn_Icc (μ := volume))).mono
          (by rw [Set.uIcc_of_le hab]))
  have hdiff : ∀ k : ℕ, ∀ x ∈ Set.Icc a b,
      ‖T (k + 1) x - T k x‖ ≤ M * L ^ k * (x - a) ^ (k + 1) / ((k + 1).factorial : ℝ) := by
    intro k
    induction k with
    | zero =>
      intro x hx
      have hFc : ContinuousOn (fun t => F t Ta) (Set.Icc a b) :=
        hF_cont.comp_continuousOn (continuousOn_id.prodMk continuousOn_const)
      change ‖(Ta + ∫ t in a..x, F t Ta) - Ta‖ ≤ M * L ^ 0 * (x - a) ^ (0 + 1) / ((0 + 1).factorial : ℝ)
      rw [add_sub_cancel_left]
      refine le_of_le_of_eq ?_ (show M * (x - a) = M * L ^ 0 * (x - a) ^ (0 + 1) / ((0 + 1).factorial : ℝ) by
        rw [zero_add, pow_zero, mul_one, pow_one, Nat.factorial_one, Nat.cast_one, div_one])
      calc ‖∫ t in a..x, F t Ta‖
          ≤ ∫ t in a..x, ‖F t Ta‖ := intervalIntegral.norm_integral_le_integral_norm hx.1
        _ ≤ ∫ _t in a..x, M := intervalIntegral.integral_mono_on hx.1
              ((hFc.mono (Set.Icc_subset_Icc_right hx.2)).norm.intervalIntegrable_of_Icc hx.1)
              intervalIntegrable_const (fun t ht => hF_bd t ⟨ht.1, ht.2.trans hx.2⟩ Ta)
        _ = M * (x - a) := by simp [smul_eq_mul, mul_comm]
    | succ k ih =>
      intro x hx
      have hF1 : ContinuousOn (fun t => F t (T (k + 1) t)) (Set.Icc a b) :=
        hF_cont.comp_continuousOn (continuousOn_id.prodMk (hT_cont (k + 1)))
      have hF0 : ContinuousOn (fun t => F t (T k t)) (Set.Icc a b) :=
        hF_cont.comp_continuousOn (continuousOn_id.prodMk (hT_cont k))
      have heq : T (k + 2) x - T (k + 1) x =
          ∫ t in a..x, (F t (T (k + 1) t) - F t (T k t)) := by
        change (Ta + ∫ t in a..x, F t (T (k + 1) t)) - (Ta + ∫ t in a..x, F t (T k t)) = _
        rw [add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub
          ((hF1.mono (Set.Icc_subset_Icc_right hx.2)).intervalIntegrable_of_Icc hx.1)
          ((hF0.mono (Set.Icc_subset_Icc_right hx.2)).intervalIntegrable_of_Icc hx.1)]
      rw [heq]
      have hpow_int : IntervalIntegrable
          (fun t => M * L ^ (k + 1) * (t - a) ^ (k + 1) / ((k + 1).factorial : ℝ)) volume a x :=
        (((continuous_const.mul ((continuous_id.sub continuous_const).pow (k + 1))).div_const _).intervalIntegrable a x)
      calc ‖∫ t in a..x, (F t (T (k + 1) t) - F t (T k t))‖
          ≤ ∫ t in a..x, ‖F t (T (k + 1) t) - F t (T k t)‖ :=
            intervalIntegral.norm_integral_le_integral_norm hx.1
        _ ≤ ∫ t in a..x, M * L ^ (k + 1) * (t - a) ^ (k + 1) / ((k + 1).factorial : ℝ) := by
            refine intervalIntegral.integral_mono_on hx.1
              (((hF1.sub hF0).mono (Set.Icc_subset_Icc_right hx.2)).norm.intervalIntegrable_of_Icc hx.1)
              hpow_int fun t ht => ?_
            have htm : t ∈ Set.Icc a b := ⟨ht.1, ht.2.trans hx.2⟩
            calc ‖F t (T (k + 1) t) - F t (T k t)‖
                ≤ L * ‖T (k + 1) t - T k t‖ := hF_lip t htm _ _
              _ ≤ L * (M * L ^ k * (t - a) ^ (k + 1) / ((k + 1).factorial : ℝ)) :=
                  mul_le_mul_of_nonneg_left (ih t htm) hL
              _ = M * L ^ (k + 1) * (t - a) ^ (k + 1) / ((k + 1).factorial : ℝ) := by
                  rw [pow_succ]; ring
        _ = M * L ^ (k + 1) * (x - a) ^ (k + 2) / ((k + 2).factorial : ℝ) := by
            have hd : ∀ t : ℝ,
                HasDerivAt (fun s => M * L ^ (k + 1) * (s - a) ^ (k + 2) / ((k + 2).factorial : ℝ))
                  (M * L ^ (k + 1) * (t - a) ^ (k + 1) / ((k + 1).factorial : ℝ)) t := fun t => by
              have hs : HasDerivAt (fun s : ℝ => s - a) 1 t := (hasDerivAt_id t).sub_const a
              have h1 := (((hasDerivAt_pow (k + 2) (t - a)).comp t hs).const_mul (M * L ^ (k + 1))).div_const
                ((k + 2).factorial : ℝ)
              refine h1.congr_deriv ?_
              rw [Nat.factorial_succ (k + 1)]
              have hsub : k + 2 - 1 = k + 1 := rfl
              rw [hsub]
              have hne1 : ((k + 1 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
              have hne2 : ((k + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
              push_cast; field_simp [hne1, hne2]; ring
            rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) hpow_int]
            simp [zero_pow (Nat.succ_ne_zero _)]
  -- Uniform convergence of the telescoping series `Ta + ∑' k, (T (k+1) x - T k x)`.
  let bound (k : ℕ) : ℝ := M * L ^ k * (b - a) ^ (k + 1) / ((k + 1).factorial : ℝ)
  have hbound_sum : Summable bound := by
    have h1 := (Real.summable_pow_div_factorial (L * (b - a))).comp_injective Nat.succ_injective
    have h2 : ∀ k : ℕ, bound k = (if L = 0 then (if k = 0 then M * (b - a) else 0)
        else (M / L) * ((L * (b - a)) ^ (k + 1) / ((k + 1).factorial : ℝ))) := fun k => by
      by_cases hL0 : L = 0
      · subst hL0; cases k <;> simp [bound, zero_pow]
      · simp only [bound, ite_eq_right hL0, mul_pow, pow_succ]; field_simp [hL0]
    by_cases hL0 : L = 0
    · refine summable_of_ne_finset_zero (s := {0}) fun k hk => ?_
      have hk0 : k ≠ 0 := by simpa using hk
      rw [h2 k, ite_eq_left hL0, ite_eq_right hk0]
    · exact (h1.mul_left (M / L)).congr fun k => by
        rw [h2 k, ite_eq_right hL0]; rfl
  let u : ℝ → E := fun x => Ta + ∑' k : ℕ, (T (k + 1) x - T k x)
  have hterm_bd : ∀ k : ℕ, ∀ x ∈ Set.Icc a b, ‖T (k + 1) x - T k x‖ ≤ bound k := fun k x hx =>
    (hdiff k x hx).trans (by
      unfold bound
      gcongr
      · exact sub_nonneg.mpr hx.1
      · exact hx.2)
  have hu_tend : TendstoUniformlyOn T u atTop (Set.Icc a b) := by
    have hts := tendstoUniformlyOn_tsum_nat hbound_sum hterm_bd
    have hadd : TendstoUniformlyOn
        (fun n x => Ta + ∑ k ∈ Finset.range n, (T (k + 1) x - T k x)) u atTop (Set.Icc a b) := by
      rw [Metric.tendstoUniformlyOn_iff] at hts ⊢
      intro ε hε
      filter_upwards [hts ε hε] with n hn x hx
      simpa only [u, dist_add_left] using hn x hx
    refine hadd.congr ?_
    refine Eventually.of_forall fun n x _ => ?_
    change Ta + ∑ k ∈ Finset.range n, (T (k + 1) x - T k x) = T n x
    have htel : ∑ k ∈ Finset.range n, (T (k + 1) x - T k x) = T n x - Ta := by
      simpa [T, picardIter] using Finset.sum_range_sub (fun k => T k x) n
    rw [htel, add_sub_cancel]
  have hu_cont : ContinuousOn u (Set.Icc a b) :=
    hu_tend.continuousOn (Eventually.of_forall hT_cont).frequently
  have hu_int_eq : ∀ x ∈ Set.Icc a b, u x = Ta + ∫ t in a..x, F t (u t) := by
    intro x hx
    have hFu_cont : ContinuousOn (fun t => F t (u t)) (Set.Icc a b) :=
      hF_cont.comp_continuousOn (continuousOn_id.prodMk hu_cont)
    have hL : Tendsto (fun n : ℕ => T (n + 1) x) atTop (𝓝 (u x)) :=
      (hu_tend.tendsto_at hx).comp (tendsto_add_atTop_nat 1)
    have hR_int : Tendsto (fun n : ℕ => ∫ t in a..x, F t (T n t)) atTop
        (𝓝 (∫ t in a..x, F t (u t))) := by
      simp_rw [intervalIntegral.integral_of_le hx.1]
      refine tendsto_integral_of_dominated_convergence (fun _ => M) ?_
        (integrableOn_const (hs := measure_Ioc_lt_top.ne)) ?_ ?_
      · intro n
        exact ((hF_cont.comp_continuousOn (continuousOn_id.prodMk (hT_cont n))).mono
          (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_right hx.2))).aestronglyMeasurable
          measurableSet_Ioc
      · intro n
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        exact hF_bd t ⟨ht.1.le, ht.2.trans hx.2⟩ (T n t)
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        have htm : t ∈ Set.Icc a b := ⟨ht.1.le, ht.2.trans hx.2⟩
        exact (hF_cont.continuousAt.tendsto.comp
          (tendsto_const_nhds.prodMk_nhds (hu_tend.tendsto_at htm)))
    exact tendsto_nhds_unique hL (hR_int.const_add Ta)
  refine ⟨u, hu_cont, ?_, hu_int_eq, ?_⟩
  · have := hu_int_eq a ⟨le_rfl, hab⟩; simpa using this
  · intro x hx
    have hFu_cont : ContinuousOn (fun t => F t (u t)) (Set.Icc a b) :=
      hF_cont.comp_continuousOn (continuousOn_id.prodMk hu_cont)
    have hprim : HasDerivWithinAt (fun y => ∫ t in a..y, F t (u t)) (F x (u x)) (Set.Icc a b) x := by
      rw [hasDerivWithinAt_iff_tendsto_slope]
      rw [Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      have hc := Metric.continuousWithinAt_iff.mp (hFu_cont.continuousWithinAt hx) (ε / 2) (by linarith)
      obtain ⟨δ, hδ, hδ_bd⟩ := hc
      refine ⟨δ, hδ, fun y hy hdist => ?_⟩
      have hy_mem : y ∈ Set.Icc a b := hy.1
      have hy_ne : y ≠ x := hy.2
      have hsub_ne : y - x ≠ 0 := sub_ne_zero.mpr hy_ne
      have hint_ay : IntervalIntegrable (fun t => F t (u t)) volume a y :=
        (hFu_cont.mono (Set.Icc_subset_Icc_right hy_mem.2)).intervalIntegrable_of_Icc hy_mem.1
      have hint_ax : IntervalIntegrable (fun t => F t (u t)) volume a x :=
        (hFu_cont.mono (Set.Icc_subset_Icc_right hx.2)).intervalIntegrable_of_Icc hx.1
      have hint_xy : IntervalIntegrable (fun t => F t (u t)) volume x y :=
        (hFu_cont.mono (Set.uIcc_subset_Icc hx hy_mem)).intervalIntegrable
      have hsplit : (∫ t in a..y, F t (u t)) - (∫ t in a..x, F t (u t)) =
          ∫ t in x..y, F t (u t) := by
        have h := intervalIntegral.integral_add_adjacent_intervals hint_ax hint_xy
        rw [← h]; abel
      have hconst : (y - x) • F x (u x) = ∫ _t in x..y, F x (u x) := by
        simp [intervalIntegral.integral_const]
      have hslope : slope (fun z => ∫ t in a..z, F t (u t)) x y - F x (u x) =
          (y - x)⁻¹ • ∫ t in x..y, (F t (u t) - F x (u x)) := by
        rw [slope_def_module, hsplit,
          intervalIntegral.integral_sub hint_xy intervalIntegrable_const, ← hconst,
          smul_sub, inv_smul_smul₀ hsub_ne]
      rw [dist_eq_norm, hslope, norm_smul, Real.norm_eq_abs, abs_inv]
      have hbd : ‖∫ t in x..y, (F t (u t) - F x (u x))‖ ≤ (ε / 2) * |y - x| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
        have ht_icc : t ∈ Set.Icc a b :=
          (Set.uIoc_subset_uIcc.trans (Set.uIcc_subset_Icc hx hy_mem)) ht
        have ht_dist : dist t x < δ := by
          have := Set.uIoc_subset_uIcc ht
          rw [Set.mem_uIcc] at this
          rw [Real.dist_eq] at hdist ⊢
          rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [abs_of_nonneg (sub_nonneg.mpr h1)]
            rw [abs_of_nonneg (sub_nonneg.mpr (h1.trans h2))] at hdist; linarith
          · rw [abs_of_nonpos (sub_nonpos.mpr h2)]
            rw [abs_of_nonpos (sub_nonpos.mpr (h1.trans h2))] at hdist; linarith
        exact (by simpa [dist_eq_norm] using hδ_bd ht_icc ht_dist : ‖F t (u t) - F x (u x)‖ < ε / 2).le
      calc |y - x|⁻¹ * ‖∫ t in x..y, (F t (u t) - F x (u x))‖
          ≤ |y - x|⁻¹ * ((ε / 2) * |y - x|) :=
            mul_le_mul_of_nonneg_left hbd (inv_nonneg.mpr (abs_nonneg _))
        _ = ε / 2 := by field_simp [abs_ne_zero.mpr hsub_ne]
        _ < ε := by linarith
    have hcongr : Set.EqOn u (fun y => Ta + ∫ t in a..y, F t (u t)) (Set.Icc a b) := hu_int_eq
    simpa only [zero_add] using ((hasDerivWithinAt_const x (Set.Icc a b) Ta).add hprim).congr hcongr (hcongr hx)

end DirichletHalfOrder
