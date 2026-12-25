module

public import Mathlib
public import NeumannHalfOrder.Defs
public import NeumannHalfOrder.Constants
public import NeumannHalfOrder.Cosine
public import NeumannHalfOrder.DimensionOne
public import NeumannHalfOrder.Spectral

/-!
# Cylinders, product spectrum, and strict Neumann Pólya inequalities

This module formalizes Section 7 (`lem:average-weak`, `lem:geometry`, `lem:product`,
`lem:ceil`, `thm:cyl`):
* `cylinder_isBoundedLipschitzOpen`: if `Ω ⊂ ℝ^d` is a nonempty bounded Lipschitz open set and
  `ℓ > 0`, then `D = Ω × (0, ℓ) ⊂ ℝ^{d+1}` is a nonempty bounded Lipschitz open set of volume
  `ℓ |Ω|` (Lemma `lem:geometry`).
* `cylinder_eigenbasis`: product Neumann eigenbasis `w_{jr}(x, t) = e_j(x) c_r(t)` with
  eigenvalues `μ_j(Ω) + (π r / ℓ)²` (Lemma `lem:product`).
* `cylinder_count_eq_sum_ceil`:
  `N_D(L) = ∑_{j ∈ J_Ω(L)} ⌈(ℓ/π) √(L - μ_j(Ω))⌉ ≥ (ℓ/π) R_Ω(L)` (Lemma `lem:ceil`).
* `strict_neumann_polya_cylinder_count` and `strict_neumann_polya_cylinder_eigenvalue`
  (Theorem `thm:cyl`).
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Real InnerProductSpace BigOperators Topology

namespace NeumannHalfOrder

/-- Projection `ℝ^{d+1} → ℝ^d` onto the first `d` coordinates. -/
def projBase {d : ℕ} (x : EuclideanSpace ℝ (Fin (d + 1))) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i : Fin d => x i.castSucc)

/-- Inclusion `ℝ^d × ℝ ≃ₗᵢ[ℝ] ℝ^{d+1}` sending `(y, t)` to `(y_0, ..., y_{d-1}, t)`. -/
def splitLastEquiv (d : ℕ) :
    (EuclideanSpace ℝ (Fin (d + 1))) ≃ₗᵢ[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ) :=
  { toFun := fun x => WithLp.toLp 2 (projBase x, x (Fin.last d))
    invFun := fun p => WithLp.toLp 2 (Fin.snoc (fun i : Fin d => p.fst i) p.snd)
    left_inv := fun x => by
      ext i
      refine Fin.lastCases ?_ ?_ i
      · simp
      · intro j; simp [projBase]
    right_inv := fun p => by
      apply WithLp.equiv 2 (EuclideanSpace ℝ (Fin d) × ℝ) |>.injective
      ext i <;> simp [projBase]
    map_add' := fun x y => by
      apply WithLp.equiv 2 _ |>.injective
      ext i <;> simp [projBase]
    map_smul' := fun c x => by
      apply WithLp.equiv 2 _ |>.injective
      ext i <;> simp [projBase]
    norm_map' := fun x => by
      have hsq : ‖WithLp.toLp 2 (projBase x, x (Fin.last d))‖ ^ 2 = ‖x‖ ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
          Fin.sum_univ_castSucc]
        simp [projBase]
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq }

private lemma splitLastEquiv_symm_castSucc {d : ℕ} (y : EuclideanSpace ℝ (Fin d)) (t : ℝ) (i : Fin d) :
    ((splitLastEquiv d).symm (WithLp.toLp 2 (y, t))) i.castSucc = y i :=
  Fin.snoc_castSucc (α := fun _ => ℝ) t (fun k : Fin d => y k) i

private lemma splitLastEquiv_symm_last {d : ℕ} (y : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    ((splitLastEquiv d).symm (WithLp.toLp 2 (y, t))) (Fin.last d) = t :=
  Fin.snoc_last (α := fun _ => ℝ) t (fun k : Fin d => y k)

private lemma projBase_sub_norm_le {d : ℕ} (x y : EuclideanSpace ℝ (Fin (d + 1))) :
    ‖projBase x - projBase y‖ ≤ ‖x - y‖ := by
  have hsq : ‖projBase x - projBase y‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
    have hpt : ∀ i : Fin d, (projBase x - projBase y) i = (x - y) i.castSucc := fun _ => rfl
    simp_rw [hpt]
    linarith [sq_nonneg ‖(x - y) (Fin.last d)‖]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private lemma inner_lift_eq {d : ℕ} (x : EuclideanSpace ℝ (Fin (d + 1))) (e : EuclideanSpace ℝ (Fin d)) :
    inner ℝ x ((splitLastEquiv d).symm (WithLp.toLp 2 (e, 0))) = inner ℝ (projBase x) e := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  change ∑ i : Fin (d + 1), ((splitLastEquiv d).symm (WithLp.toLp 2 (e, 0))) i * x i =
    ∑ i : Fin d, e i * x i.castSucc
  rw [Fin.sum_univ_castSucc, splitLastEquiv_symm_last, zero_mul, add_zero]
  exact Finset.sum_congr rfl fun i _ => by rw [splitLastEquiv_symm_castSucc]

def cylMeasEquiv (d : ℕ) :
    EuclideanSpace ℝ (Fin (d + 1)) ≃ᵐ (EuclideanSpace ℝ (Fin d) × ℝ) where
  toFun x := (projBase x, x (Fin.last d))
  invFun p := WithLp.toLp 2 (Fin.snoc (fun i : Fin d => p.1 i) p.2)
  left_inv x := by
    ext i
    refine Fin.lastCases ?_ ?_ i
    · simp
    · intro j; simp [projBase]
  right_inv p := by
    ext i
    · simp [projBase]
    · simp
  measurable_toFun :=
    (Continuous.measurable (by
      exact (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toContinuousLinearMap.continuous.comp
        (continuous_pi fun i => (EuclideanSpace.proj (𝕜 := ℝ) i.castSucc).continuous))).prodMk
    (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last d)).continuous.measurable
  measurable_invFun := Continuous.measurable (by
    refine (WithLp.linearEquiv 2 ℝ (Fin (d + 1) → ℝ)).symm.toContinuousLinearMap.continuous.comp
      (continuous_pi fun i => ?_)
    by_cases hi : i = Fin.last d
    · subst hi; simpa using continuous_snd
    · let j : Fin d := i.castPred hi
      have heq : (fun p : EuclideanSpace ℝ (Fin d) × ℝ => Fin.snoc (α := fun _ => ℝ) (fun k : Fin d => p.1 k) p.2 i) =
          fun p => p.1 j := by
        ext p
        have hij : i = j.castSucc := (Fin.castSucc_castPred i hi).symm
        rw [hij, Fin.snoc_castSucc]
      rw [heq]; exact (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp continuous_fst)

lemma cylMeasEquiv_mp (d : ℕ) :
    MeasurePreserving (cylMeasEquiv d) volume (volume.prod volume) := by
  have h1 := PiLp.volume_preserving_ofLp (Fin (d + 1))
  have h2 := volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) (Fin.last d)
  have h3 : MeasurePreserving (Prod.swap : ℝ × (Fin d → ℝ) → (Fin d → ℝ) × ℝ)
      (volume.prod volume) (volume.prod volume) := Measure.measurePreserving_swap
  have h4 : MeasurePreserving
      (Prod.map (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) (id : ℝ → ℝ))
      (volume.prod volume) (volume.prod volume) :=
    ((PiLp.volume_preserving_ofLp (Fin d)).symm (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm).prod
      (MeasurePreserving.id volume)
  have hcomp := (h4.comp h3).comp (h2.comp h1)
  have heq : (Prod.map (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) (id : ℝ → ℝ) ∘
      Prod.swap ∘ (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) (Fin.last d)) ∘
      WithLp.ofLp) = cylMeasEquiv d := by
    funext x
    refine Prod.ext ?_ ?_
    · exact congr_arg (WithLp.toLp 2) (funext fun i => by
        dsimp only [Function.comp_apply, Prod.map_apply, Prod.swap, id_eq]
        rw [MeasurableEquiv.piFinSuccAbove_apply]
        simp [Fin.init, Fin.removeNth, Fin.succAbove_last])
    · simp [cylMeasEquiv]
  rw [← heq]; exact hcomp

private lemma norm_single_eq_one {d : ℕ} (i : Fin d) :
    ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by
  have hsq : ‖EuclideanSpace.single i (1 : ℝ)‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single i]
    · simp [PiLp.single_apply]
    · intro j _ hj; simp [PiLp.single_apply, hj]
    · intro h; exact absurd (Finset.mem_univ i) h
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by linarith)

private lemma norm_coord_le {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    |x i| ≤ ‖x‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i

lemma cylinder_nonempty {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} (hne : Ω.Nonempty)
    {ℓ : ℝ} (hℓ : 0 < ℓ) : (cylinder d Ω ℓ).Nonempty := by
  obtain ⟨y, hy⟩ := hne
  refine ⟨(splitLastEquiv d).symm (WithLp.toLp 2 (y, ℓ / 2)), ?_⟩
  refine ⟨?_, ?_⟩
  · have : projBase ((splitLastEquiv d).symm (WithLp.toLp 2 (y, ℓ / 2))) = y := by
      ext i; change Fin.snoc (α := fun _ => ℝ) (fun k : Fin d => y k) (ℓ / 2) i.castSucc = y i
      rw [Fin.snoc_castSucc]
    change projBase _ ∈ Ω; rwa [this]
  · change ((splitLastEquiv d).symm (WithLp.toLp 2 (y, ℓ / 2))) (Fin.last d) ∈ Set.Ioo 0 ℓ
    have hl : ((splitLastEquiv d).symm (WithLp.toLp 2 (y, ℓ / 2))) (Fin.last d) = ℓ / 2 := by
      change Fin.snoc (α := fun _ => ℝ) (fun k : Fin d => y k) (ℓ / 2) (Fin.last d) = ℓ / 2
      rw [Fin.snoc_last]
    rw [hl]; exact ⟨by linarith, by linarith⟩

/-- Lemma `lem:geometry`: volume of the cylinder `D = Ω × (0, ℓ)` equals `ℓ * |Ω|`. -/
theorem volume_cylinder {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    (volume (cylinder d Ω ℓ)).toReal = ℓ * (volume Ω).toReal := by
  let e := cylMeasEquiv d
  have hmp : MeasurePreserving e volume (volume.prod volume) := cylMeasEquiv_mp d
  have hpre : e ⁻¹' (Ω ×ˢ Set.Ioo 0 ℓ) = cylinder d Ω ℓ := by
    ext x
    change (projBase x ∈ Ω ∧ x (Fin.last d) ∈ Set.Ioo 0 ℓ) ↔ (projBase x ∈ Ω ∧ x (Fin.last d) ∈ Set.Ioo 0 ℓ)
    rfl
  rw [← hpre, hmp.measure_preimage_equiv, Measure.prod_prod, Real.volume_Ioo, sub_zero,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hℓ.le, mul_comm]

/-- Lemma `lem:geometry`: if `Ω ⊂ ℝ^d` is a bounded Lipschitz open set and `ℓ > 0`,
then `D = Ω × (0, ℓ) ⊂ ℝ^{d+1}` is a bounded Lipschitz open set. -/
theorem cylinder_isBoundedLipschitzOpen {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hL : IsBoundedLipschitzOpen d Ω) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    IsBoundedLipschitzOpen (d + 1) (cylinder d Ω ℓ) := by
  obtain ⟨hopen, hbdd, hcharts⟩ := hL
  refine ⟨?_, ?_, ?_⟩
  · -- Openness
    have hproj_cont : Continuous (projBase (d := d)) :=
      (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toContinuousLinearMap.continuous.comp
        (continuous_pi fun i => (EuclideanSpace.proj (𝕜 := ℝ) i.castSucc).continuous)
    have h1 : IsOpen (projBase ⁻¹' Ω) := hopen.preimage hproj_cont
    have h2 : IsOpen ((fun x : EuclideanSpace ℝ (Fin (d + 1)) => x (Fin.last d)) ⁻¹' Set.Ioo 0 ℓ) :=
      isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last d)).continuous
    exact h1.inter h2
  · -- Boundedness
    obtain ⟨R, hR⟩ := hbdd.subset_ball 0
    refine (Metric.isBounded_iff_subset_ball 0).mpr ⟨max R 0 + ℓ + 1, fun x hx => ?_⟩
    rw [Metric.mem_ball, dist_zero_right]
    have hbase : ‖projBase x‖ < R := by
      simpa [Metric.mem_ball, dist_zero_right, projBase] using hR hx.1
    have hlast : |x (Fin.last d)| ≤ ℓ := by
      rw [abs_le]; constructor <;> linarith [hx.2.1, hx.2.2]
    have hsq : ‖x‖ ^ 2 = ‖projBase x‖ ^ 2 + (x (Fin.last d)) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc, EuclideanSpace.norm_sq_eq]
      simp [projBase, Real.norm_eq_abs]
    have hbd1 : ‖projBase x‖ ≤ max R 0 := hbase.le.trans (le_max_left R 0)
    nlinarith [norm_nonneg x, norm_nonneg (projBase x), le_max_right R 0,
      abs_nonneg (x (Fin.last d)), sq_abs (x (Fin.last d))]
  · -- Lipschitz charts at every boundary point `p = (y, t) ∈ ∂(Ω × (0, ℓ))`.
    intro p hp
    -- Case split: `y ∈ ∂Ω` vs `y ∈ Ω`, and `t = 0` vs `t = ℓ` vs `t ∈ (0, ℓ)`.
    have hcl : p ∈ closure (cylinder d Ω ℓ) := hp.1
    have hproj_cont : Continuous (projBase (d := d)) :=
      (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toContinuousLinearMap.continuous.comp
        (continuous_pi fun i => (EuclideanSpace.proj (𝕜 := ℝ) i.castSucc).continuous)
    have hnot : p ∉ cylinder d Ω ℓ := by
      intro hmem
      have hopen_cyl : IsOpen (cylinder d Ω ℓ) :=
        (hopen.preimage hproj_cont).inter
          (isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last d)).continuous)
      exact hp.2 (by rwa [hopen_cyl.interior_eq])
    have hp_base_cl : projBase p ∈ closure Ω :=
      closure_mono (by rintro _ ⟨x, hx, rfl⟩; exact hx.1)
        (image_closure_subset_closure_image hproj_cont ⟨p, hcl, rfl⟩)
    have hp_last_cl : p (Fin.last d) ∈ Set.Icc 0 ℓ := by
      have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin (d + 1)) => x (Fin.last d)) :=
        (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last d)).continuous
      have : p (Fin.last d) ∈ closure (Set.Ioo 0 ℓ) :=
        closure_mono (by rintro _ ⟨x, hx, rfl⟩; exact hx.2)
          (image_closure_subset_closure_image hcont ⟨p, hcl, rfl⟩)
      rwa [closure_Ioo hℓ.ne] at this
    -- Embed a vector `e ∈ ℝ^d` into `ℝ^{d+1}` with last coordinate `0`.
    let lift : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (d + 1)) := fun y =>
      (splitLastEquiv d).symm (WithLp.toLp 2 (y, 0))
    let ed : EuclideanSpace ℝ (Fin (d + 1)) := EuclideanSpace.single (Fin.last d) 1
    -- Helper for corner chart at `(y ∈ ∂Ω, s ∈ {+1, -1})` where `s` is inward direction:
    -- `u = (lift e + s • ed) / √2`, `v = (lift e - s • ed) / √2`,
    -- `x ∈ D ↔ max(⟨x, v⟩, √2 φ(projBase x) - ⟨x, v⟩) < ⟨x, u⟩`.
    by_cases hbase : projBase p ∈ Ω
    · -- Flat endpoint chart: `t = 0` or `t = ℓ`, with `projBase p ∈ Ω`.
      obtain ⟨rΩ, hrΩ, hballΩ⟩ := Metric.isOpen_iff.mp hopen (projBase p) hbase
      have ht_end : p (Fin.last d) = 0 ∨ p (Fin.last d) = ℓ := by
        by_contra hneither; push Not at hneither
        have hmem_t : p (Fin.last d) ∈ Set.Ioo 0 ℓ :=
          ⟨lt_of_le_of_ne hp_last_cl.1 hneither.1.symm, lt_of_le_of_ne hp_last_cl.2 hneither.2⟩
        exact hnot ⟨hbase, hmem_t⟩
      rcases ht_end with ht0 | htℓ
      · refine ⟨ed, min rΩ ℓ, 0, fun _ => 0, norm_single_eq_one _,
          lt_min hrΩ hℓ, LipschitzWith.const 0, fun _ _ => rfl, fun x hx => ?_⟩
        rw [Metric.mem_ball] at hx
        have hdx : ‖projBase x - projBase p‖ < rΩ := by
          have : ‖projBase x - projBase p‖ ≤ ‖x - p‖ := by
            have hsq : ‖projBase x - projBase p‖ ^ 2 ≤ ‖x - p‖ ^ 2 := by
              rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
              simp only [projBase, PiLp.sub_apply, WithLp.ofLp_toLp]
              linarith [sq_nonneg ‖x (Fin.last d) - p (Fin.last d)‖]
            exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
          exact this.trans_lt (by simpa [dist_eq_norm] using hx.trans_le (min_le_left _ _))
        have hdt : |x (Fin.last d)| < ℓ := by
          have : |x (Fin.last d) - p (Fin.last d)| ≤ ‖x - p‖ := norm_coord_le (x - p) (Fin.last d)
          rw [ht0, sub_zero] at this
          exact this.trans_lt (by simpa [dist_eq_norm] using hx.trans_le (min_le_right _ _))
        have hxb : projBase x ∈ Ω := hballΩ (by simpa [Metric.mem_ball, dist_eq_norm] using hdx)
        have hinner : inner ℝ x ed = x (Fin.last d) := by
          simp [ed, EuclideanSpace.inner_single_right]
        rw [hinner]
        simp only [cylinder, Set.mem_setOf_eq, Set.mem_Ioo]
        exact ⟨fun h => h.2.1, fun h => ⟨hxb, h, (abs_lt.mp hdt).2⟩⟩
      · refine ⟨-ed, min rΩ ℓ, 0, fun _ => -ℓ, by rw [norm_neg]; exact norm_single_eq_one _,
          lt_min hrΩ hℓ, LipschitzWith.const (-ℓ), fun _ _ => rfl, fun x hx => ?_⟩
        rw [Metric.mem_ball] at hx
        have hdx : ‖projBase x - projBase p‖ < rΩ := by
          have : ‖projBase x - projBase p‖ ≤ ‖x - p‖ := by
            have hsq : ‖projBase x - projBase p‖ ^ 2 ≤ ‖x - p‖ ^ 2 := by
              rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
              simp only [projBase, PiLp.sub_apply, WithLp.ofLp_toLp]
              linarith [sq_nonneg ‖x (Fin.last d) - p (Fin.last d)‖]
            exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
          exact this.trans_lt (by simpa [dist_eq_norm] using hx.trans_le (min_le_left _ _))
        have hdt : |x (Fin.last d) - ℓ| < ℓ := by
          have : |x (Fin.last d) - p (Fin.last d)| ≤ ‖x - p‖ := norm_coord_le (x - p) (Fin.last d)
          rw [htℓ] at this
          exact this.trans_lt (by simpa [dist_eq_norm] using hx.trans_le (min_le_right _ _))
        have hxb : projBase x ∈ Ω := hballΩ (by simpa [Metric.mem_ball, dist_eq_norm] using hdx)
        have hinner : inner ℝ x (-ed) = -x (Fin.last d) := by
          simp [ed, inner_neg_right, EuclideanSpace.inner_single_right]
        rw [hinner]
        simp only [cylinder, Set.mem_setOf_eq, Set.mem_Ioo]
        exact ⟨fun h => by linarith [h.2.2], fun h => ⟨hxb, by linarith [(abs_lt.mp hdt).1], by linarith⟩⟩
    · -- Base boundary point: `projBase p ∈ frontier Ω`.
      have hfr : projBase p ∈ frontier Ω := ⟨hp_base_cl, fun hi => hbase (interior_subset hi)⟩
      obtain ⟨e, r, M, φ, he, hr, hlip, hconst, hiff⟩ := hcharts (projBase p) hfr
      by_cases ht_in : p (Fin.last d) ∈ Set.Ioo 0 ℓ
      · -- Side wall chart: extend `(e, φ)` along the interval.
        let ρ : ℝ := min r (min (p (Fin.last d)) (ℓ - p (Fin.last d)))
        have hρ : 0 < ρ := lt_min hr (lt_min ht_in.1 (sub_pos.mpr ht_in.2))
        refine ⟨lift e, ρ, M, fun x => φ (projBase x), ?_, hρ, ?_, ?_, ?_⟩
        · have hsq : ‖lift e‖ ^ 2 = 1 := by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
            have hsnoc_c : ∀ i : Fin d, (lift e) i.castSucc = e i := fun i => by
              change Fin.snoc (α := fun _ => ℝ) (fun k : Fin d => e k) 0 i.castSucc = e i
              rw [Fin.snoc_castSucc]
            have hsnoc_l : (lift e) (Fin.last d) = 0 := by
              change Fin.snoc (α := fun _ => ℝ) (fun k : Fin d => e k) 0 (Fin.last d) = 0
              rw [Fin.snoc_last]
            simp_rw [hsnoc_c, hsnoc_l]
            have h1 : ∑ i : Fin d, ‖e i‖ ^ 2 = ‖e‖ ^ 2 := (EuclideanSpace.norm_sq_eq e).symm
            rw [h1, he]; norm_num
          exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by linarith)
        · exact LipschitzWith.of_dist_le_mul (f := fun x => φ (projBase x)) (K := M) fun x y => by
            refine (hlip.dist_le_mul (projBase x) (projBase y)).trans ?_
            refine mul_le_mul_of_nonneg_left ?_ (NNReal.coe_nonneg M)
            rw [dist_eq_norm, dist_eq_norm]
            exact projBase_sub_norm_le x y
        · intro x s
          have hpb : projBase (x + s • lift e) = projBase x + s • e := by
            ext i; change x i.castSucc + s * ((splitLastEquiv d).symm (WithLp.toLp 2 (e, 0))) i.castSucc = x i.castSucc + s * e i
            rw [splitLastEquiv_symm_castSucc]
          change φ (projBase (x + s • lift e)) = φ (projBase x)
          rw [hpb, hconst]
        · intro x hx
          rw [Metric.mem_ball] at hx
          have hdx : projBase x ∈ Metric.ball (projBase p) r := by
            rw [Metric.mem_ball, dist_eq_norm]
            exact (projBase_sub_norm_le x p).trans_lt
              (by simpa [dist_eq_norm] using hx.trans_le (min_le_left _ _))
          have hdt1 : 0 < x (Fin.last d) := by
            have : |x (Fin.last d) - p (Fin.last d)| ≤ ‖x - p‖ := norm_coord_le (x - p) (Fin.last d)
            have hlt : |x (Fin.last d) - p (Fin.last d)| < p (Fin.last d) :=
              this.trans_lt (by simpa [dist_eq_norm] using hx.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
            linarith [(abs_lt.mp hlt).1]
          have hdt2 : x (Fin.last d) < ℓ := by
            have : |x (Fin.last d) - p (Fin.last d)| ≤ ‖x - p‖ := norm_coord_le (x - p) (Fin.last d)
            have hlt : |x (Fin.last d) - p (Fin.last d)| < ℓ - p (Fin.last d) :=
              this.trans_lt (by simpa [dist_eq_norm] using hx.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
            linarith [(abs_lt.mp hlt).2]
          have hinner : inner ℝ x (lift e) = inner ℝ (projBase x) e := inner_lift_eq x e
          rw [hinner, ← hiff (projBase x) hdx]
          simp only [cylinder, Set.mem_setOf_eq, Set.mem_Ioo]
          exact ⟨fun h => h.1, fun h => ⟨h, hdt1, hdt2⟩⟩
      · -- Corner chart: `projBase p ∈ ∂Ω` and `p_d ∈ {0, ℓ}`.
        have ht_end : p (Fin.last d) = 0 ∨ p (Fin.last d) = ℓ := by
          rcases eq_or_lt_of_le hp_last_cl.1 with h | h
          · left; exact h.symm
          · rcases eq_or_lt_of_le hp_last_cl.2 with h2 | h2
            · right; exact h2
            · exact absurd ⟨h, h2⟩ ht_in
        -- Use orthonormal rotated directions `u = (lift e + s • ed) / √2`, `v = (lift e - s • ed) / √2`.
        have hsqrt2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
        have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        have horth : inner ℝ (lift e) ed = 0 := by
          rw [EuclideanSpace.inner_single_right]; simpa using splitLastEquiv_symm_last e 0
        have hnorm_lift : ‖lift e‖ = 1 := by
          have hsq : ‖lift e‖ ^ 2 = 1 := by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
            have hsnoc_c : ∀ i : Fin d, (lift e) i.castSucc = e i := fun i => by
              change Fin.snoc (α := fun _ => ℝ) (fun k : Fin d => e k) 0 i.castSucc = e i
              rw [Fin.snoc_castSucc]
            have hsnoc_l : (lift e) (Fin.last d) = 0 := by
              change Fin.snoc (α := fun _ => ℝ) (fun k : Fin d => e k) 0 (Fin.last d) = 0
              rw [Fin.snoc_last]
            simp_rw [hsnoc_c, hsnoc_l]
            have h1 : ∑ i : Fin d, ‖e i‖ ^ 2 = ‖e‖ ^ 2 := (EuclideanSpace.norm_sq_eq e).symm
            rw [h1, he]; norm_num
          exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by linarith)
        have hnorm_ed : ‖ed‖ = 1 := norm_single_eq_one _
        let makeCorner := fun (s : ℝ) (c : ℝ) (hs : s ^ 2 = 1) =>
          let u : EuclideanSpace ℝ (Fin (d + 1)) := (Real.sqrt 2)⁻¹ • (lift e + s • ed)
          let v : EuclideanSpace ℝ (Fin (d + 1)) := (Real.sqrt 2)⁻¹ • (lift e - s • ed)
          let ψ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ := fun x =>
            max (inner ℝ x v + c) (Real.sqrt 2 * φ (projBase x) - inner ℝ x v)
          (u, v, ψ)
        -- Key algebraic identity: `max(⟨x, v⟩ + c, √2 φ - ⟨x, v⟩) < ⟨x, u⟩`
        -- iff `φ(projBase x) < ⟨projBase x, e⟩ ∧ 0 < s * x_d - c / √2`.
        have hcorner_eq : ∀ (s : ℝ) (hs : s ^ 2 = 1) (c : ℝ) (x : EuclideanSpace ℝ (Fin (d + 1))),
            let u : EuclideanSpace ℝ (Fin (d + 1)) := (Real.sqrt 2)⁻¹ • (lift e + s • ed)
            let v : EuclideanSpace ℝ (Fin (d + 1)) := (Real.sqrt 2)⁻¹ • (lift e - s • ed)
            max (inner ℝ x v + c) (Real.sqrt 2 * φ (projBase x) - inner ℝ x v) < inner ℝ x u ↔
              φ (projBase x) < inner ℝ (projBase x) e ∧ 0 < s * x (Fin.last d) - c / Real.sqrt 2 := by
          intro s hs c x u v
          have hinner_lift : inner ℝ x (lift e) = inner ℝ (projBase x) e := inner_lift_eq x e
          have hinner_ed : inner ℝ x ed = x (Fin.last d) := by
            simp [ed, EuclideanSpace.inner_single_right]
          have hu : inner ℝ x u = (inner ℝ (projBase x) e + s * x (Fin.last d)) / Real.sqrt 2 := by
            simp only [u, inner_smul_right, inner_add_right, hinner_lift, hinner_ed]; ring
          have hv : inner ℝ x v = (inner ℝ (projBase x) e - s * x (Fin.last d)) / Real.sqrt 2 := by
            simp only [v, inner_smul_right, inner_sub_right, hinner_lift, hinner_ed]; ring
          have hadd_uv : (inner ℝ (projBase x) e + s * x (Fin.last d)) / Real.sqrt 2 +
              (inner ℝ (projBase x) e - s * x (Fin.last d)) / Real.sqrt 2 =
              Real.sqrt 2 * inner ℝ (projBase x) e := by
            field_simp [hsqrt2.ne']; rw [hsq2]; ring
          have hsub_uv : (inner ℝ (projBase x) e + s * x (Fin.last d)) / Real.sqrt 2 -
              (inner ℝ (projBase x) e - s * x (Fin.last d)) / Real.sqrt 2 =
              Real.sqrt 2 * (s * x (Fin.last d)) := by
            field_simp [hsqrt2.ne']; rw [hsq2]; ring
          rw [max_lt_iff, hu, hv]
          constructor
          · rintro ⟨h1, h2⟩
            constructor
            · exact lt_of_mul_lt_mul_left (by linarith [h2, hadd_uv]) hsqrt2.le
            · have hc_lt : c < Real.sqrt 2 * (s * x (Fin.last d)) := by linarith [h1, hsub_uv]
              have h1' : c / Real.sqrt 2 < s * x (Fin.last d) :=
                (div_lt_iff₀ hsqrt2).mpr (by linarith)
              linarith
          · rintro ⟨h1, h2⟩
            constructor
            · have hc_lt : c < Real.sqrt 2 * (s * x (Fin.last d)) := by
                have := mul_lt_mul_of_pos_left h2 hsqrt2
                rw [mul_sub, mul_div_cancel₀ _ hsqrt2.ne'] at this
                linarith
              linarith [hc_lt, hsub_uv]
            · have hφ_lt : Real.sqrt 2 * φ (projBase x) < Real.sqrt 2 * inner ℝ (projBase x) e :=
                mul_lt_mul_of_pos_left h1 hsqrt2
              linarith [hφ_lt, hadd_uv]
        -- Finish both corner cases `t = 0` (`s = 1, c = 0`) and `t = ℓ` (`s = -1, c = -ℓ √2`).
        have hcorner_build : ∀ (s : ℝ) (hs : s ^ 2 = 1) (c : ℝ),
            let u : EuclideanSpace ℝ (Fin (d + 1)) := (Real.sqrt 2)⁻¹ • (lift e + s • ed)
            let v : EuclideanSpace ℝ (Fin (d + 1)) := (Real.sqrt 2)⁻¹ • (lift e - s • ed)
            let ψ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ := fun x =>
              max (inner ℝ x v + c) (Real.sqrt 2 * φ (projBase x) - inner ℝ x v)
            ‖u‖ = 1 ∧
            LipschitzWith (⟨Real.sqrt 2 * (M : ℝ) + 1, by positivity⟩ : ℝ≥0) ψ ∧
            (∀ x (α : ℝ), ψ (x + α • u) = ψ x) := by
          intro s hs c u v ψ
          have huv : inner ℝ u v = 0 := by
            simp only [u, v, inner_smul_left, inner_smul_right, inner_add_left, inner_sub_right,
              conj_trivial, real_inner_comm ed (lift e), horth,
              real_inner_self_eq_norm_sq, hnorm_lift, hnorm_ed]
            linear_combination (Real.sqrt 2)⁻¹ ^ 2 * (1 - hs)
          have hu_norm : ‖u‖ = 1 := by
            have hsq : ‖u‖ ^ 2 = 1 := by
              simp only [u, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hsqrt2), mul_pow,
                inv_pow, hsq2]
              rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, hnorm_lift, hnorm_ed,
                inner_smul_right, horth]
              simp [hs]; norm_num
            exact (sq_eq_sq₀ (norm_nonneg u) zero_le_one).mp (by linarith)
          have hv_norm : ‖v‖ = 1 := by
            have hsq : ‖v‖ ^ 2 = 1 := by
              simp only [v, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hsqrt2), mul_pow,
                inv_pow, hsq2]
              rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, hnorm_lift, hnorm_ed,
                inner_smul_right, horth]
              simp [hs]; norm_num
            exact (sq_eq_sq₀ (norm_nonneg v) zero_le_one).mp (by linarith)
          refine ⟨hu_norm, ?_, ?_⟩
          · refine LipschitzWith.of_dist_le_mul fun x y => ?_
            simp only [Real.dist_eq, dist_eq_norm, ψ]
            have hv_lip : |inner ℝ x v - inner ℝ y v| ≤ ‖x - y‖ := by
              rw [← inner_sub_left]
              exact (abs_real_inner_le_norm (x - y) v).trans_eq (by rw [hv_norm, mul_one])
            have hφ_lip : |Real.sqrt 2 * φ (projBase x) - Real.sqrt 2 * φ (projBase y)| ≤
                Real.sqrt 2 * (M : ℝ) * ‖x - y‖ := by
              rw [← mul_sub, abs_mul, abs_of_pos hsqrt2, mul_assoc]
              refine mul_le_mul_of_nonneg_left ?_ hsqrt2.le
              have h1 := hlip.dist_le_mul (projBase x) (projBase y)
              simp only [Real.dist_eq, dist_eq_norm] at h1
              refine h1.trans (mul_le_mul_of_nonneg_left ?_ (NNReal.coe_nonneg M))
              have hsq : ‖projBase x - projBase y‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
                rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
                simp only [projBase, PiLp.sub_apply, WithLp.ofLp_toLp]
                linarith [sq_nonneg ‖x (Fin.last d) - y (Fin.last d)‖]
              exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
            -- `|max a b - max a' b'| ≤ max |a - a'| |b - b'|`.
            have hmax_sub : ∀ a b a' b' : ℝ, |max a b - max a' b'| ≤ max |a - a'| |b - b'| := by
              intro a b a' b'; rw [abs_le]; constructor
              · by_cases h : a' ≤ b'
                · rw [max_eq_right h]; linarith [le_max_right a b, (abs_le.mp (le_max_right |a - a'| |b - b'|)).1]
                · rw [max_eq_left (le_of_not_ge h)]; linarith [le_max_left a b, (abs_le.mp (le_max_left |a - a'| |b - b'|)).1]
              · by_cases h : a ≤ b
                · rw [max_eq_right h]; linarith [le_max_right a' b', (abs_le.mp (le_max_right |a - a'| |b - b'|)).2]
                · rw [max_eq_left (le_of_not_ge h)]; linarith [le_max_left a' b', (abs_le.mp (le_max_left |a - a'| |b - b'|)).2]
            refine (hmax_sub _ _ _ _).trans (max_le ?_ ?_)
            · have : |(inner ℝ x v + c) - (inner ℝ y v + c)| = |inner ℝ x v - inner ℝ y v| := by ring_nf
              rw [this]
              exact hv_lip.trans (by
                have h1 : (1 : ℝ) ≤ Real.sqrt 2 * (M : ℝ) + 1 := by
                  linarith [mul_nonneg hsqrt2.le (NNReal.coe_nonneg M)]
                calc ‖x - y‖ = 1 * ‖x - y‖ := (one_mul _).symm
                  _ ≤ (Real.sqrt 2 * (M : ℝ) + 1) * ‖x - y‖ :=
                    mul_le_mul_of_nonneg_right h1 (norm_nonneg (x - y)))
            · have : |(Real.sqrt 2 * φ (projBase x) - inner ℝ x v) -
                  (Real.sqrt 2 * φ (projBase y) - inner ℝ y v)| =
                  |(Real.sqrt 2 * φ (projBase x) - Real.sqrt 2 * φ (projBase y)) -
                   (inner ℝ x v - inner ℝ y v)| := by ring_nf
              rw [this]
              have htri := abs_sub (Real.sqrt 2 * φ (projBase x) - Real.sqrt 2 * φ (projBase y))
                (inner ℝ x v - inner ℝ y v)
              change |Real.sqrt 2 * φ (projBase x) - Real.sqrt 2 * φ (projBase y) -
                  (inner ℝ x v - inner ℝ y v)| ≤ (Real.sqrt 2 * (M : ℝ) + 1) * ‖x - y‖
              linarith [htri, hφ_lip, hv_lip]
          · intro x α
            have hv_shift : inner ℝ (x + α • u) v = inner ℝ x v := by
              rw [inner_add_left, inner_smul_left, huv, mul_zero, add_zero]
            have hφ_shift : φ (projBase (x + α • u)) = φ (projBase x) := by
              have hpb : projBase (x + α • u) = projBase x + (α / Real.sqrt 2) • e := by
                ext i
                change x i.castSucc + α * ((Real.sqrt 2)⁻¹ * (((splitLastEquiv d).symm (WithLp.toLp 2 (e, 0))) i.castSucc +
                    s * (EuclideanSpace.single (Fin.last d) (1 : ℝ)) i.castSucc)) =
                  x i.castSucc + (α / Real.sqrt 2) * e i
                rw [splitLastEquiv_symm_castSucc, PiLp.single_apply, if_neg (Fin.castSucc_ne_last i)]
                ring
              rw [hpb, hconst]
            simp [ψ, hv_shift, hφ_shift]
        rcases ht_end with ht0 | htℓ
        · obtain ⟨hu_norm, hψ_lip, hψ_const⟩ := hcorner_build 1 (by norm_num) 0
          refine ⟨_, min r ℓ, _, _, hu_norm, lt_min hr hℓ, hψ_lip, hψ_const, fun x hx => ?_⟩
          rw [Metric.mem_ball] at hx
          have hdx : projBase x ∈ Metric.ball (projBase p) r := by
            rw [Metric.mem_ball, dist_eq_norm]
            have hsq : ‖projBase x - projBase p‖ ^ 2 ≤ ‖x - p‖ ^ 2 := by
              rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
              simp only [projBase, PiLp.sub_apply, WithLp.ofLp_toLp]
              linarith [sq_nonneg ‖x (Fin.last d) - p (Fin.last d)‖]
            exact ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq).trans_lt
              (by simpa [dist_eq_norm] using hx.trans_le (min_le_left _ _))
          have hdt : |x (Fin.last d)| < ℓ := by
            have : |x (Fin.last d) - p (Fin.last d)| ≤ ‖x - p‖ := norm_coord_le (x - p) (Fin.last d)
            rw [ht0, sub_zero] at this
            exact this.trans_lt (by simpa [dist_eq_norm] using hx.trans_le (min_le_right _ _))
          exact (hcorner_eq 1 (by norm_num) 0 x).trans (by
            rw [← hiff (projBase x) hdx]
            simp only [cylinder, Set.mem_ofPred_eq, Set.mem_Ioo, one_mul, zero_div, sub_zero]
            exact ⟨fun h => ⟨h.1, h.2, (abs_lt.mp hdt).2⟩, fun h => ⟨h.1, h.2.1⟩⟩) |>.symm
        · obtain ⟨hu_norm, hψ_lip, hψ_const⟩ := hcorner_build (-1) (by norm_num) (-ℓ * Real.sqrt 2)
          refine ⟨_, min r ℓ, _, _, hu_norm, lt_min hr hℓ, hψ_lip, hψ_const, fun x hx => ?_⟩
          rw [Metric.mem_ball] at hx
          have hdx : projBase x ∈ Metric.ball (projBase p) r := by
            rw [Metric.mem_ball, dist_eq_norm]
            have hsq : ‖projBase x - projBase p‖ ^ 2 ≤ ‖x - p‖ ^ 2 := by
              rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
              simp only [projBase, PiLp.sub_apply, WithLp.ofLp_toLp]
              linarith [sq_nonneg ‖x (Fin.last d) - p (Fin.last d)‖]
            exact ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq).trans_lt
              (by simpa [dist_eq_norm] using hx.trans_le (min_le_left _ _))
          have hdt : |x (Fin.last d) - ℓ| < ℓ := by
            have : |x (Fin.last d) - p (Fin.last d)| ≤ ‖x - p‖ := norm_coord_le (x - p) (Fin.last d)
            rw [htℓ] at this
            exact this.trans_lt (by simpa [dist_eq_norm] using hx.trans_le (min_le_right _ _))
          exact (hcorner_eq (-1) (by norm_num) (-ℓ * Real.sqrt 2) x).trans (by
            rw [← hiff (projBase x) hdx, mul_div_cancel_right₀ _ hsqrt2.ne']
            simp only [cylinder, Set.mem_ofPred_eq, Set.mem_Ioo]
            exact ⟨fun h => ⟨h.1, by linarith [(abs_lt.mp hdt).1], by linarith [h.2]⟩,
              fun h => ⟨h.1, by linarith [h.2.2]⟩⟩) |>.symm

/-! ### Averages of weak derivatives, product spectrum, and cylinder counting bound -/

/-- Helper: measure-preserving map `D ≃ᵐ (Ω × (0, ℓ))` induced by `splitLastEquiv`. -/
noncomputable def cylEquiv {d : ℕ} (_Ω : Set (EuclideanSpace ℝ (Fin d))) (_ℓ : ℝ) :
    EuclideanSpace ℝ (Fin (d + 1)) ≃ᵐ (EuclideanSpace ℝ (Fin d) × ℝ) :=
  cylMeasEquiv d

lemma cylEquiv_measurePreserving (d : ℕ) :
    MeasurePreserving (cylEquiv (d := d) Set.univ 0) volume (volume.prod volume) :=
  cylMeasEquiv_mp d

private lemma norm_toLp_complex_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℂ} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  have h := congr_arg Complex.re (L2.inner_def (hf.toLp f) (hf.toLp f))
  have hcomm := Complex.reCLM.integral_comp_comm (L2.integrable_inner (hf.toLp f) (hf.toLp f))
  simp only [Complex.reCLM_apply] at hcomm
  have hself : (inner ℂ (hf.toLp f) (hf.toLp f)).re = ‖hf.toLp f‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K]; norm_cast
  rw [hself, ← hcomm] at h
  rw [h]
  refine integral_congr_ae ?_
  filter_upwards [MemLp.coeFn_toLp hf] with x hx
  rw [hx, inner_self_eq_norm_sq_to_K]; norm_cast

/-- Helper: Fubini for integrating over `cylinder d Ω ℓ`. -/
lemma setIntegral_cylinder {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} {ℓ : ℝ}
    (_hΩ : MeasurableSet Ω) (f : EuclideanSpace ℝ (Fin (d + 1)) → ℂ)
    (hf : IntegrableOn f (cylinder d Ω ℓ) volume) :
    ∫ x in cylinder d Ω ℓ, f x =
      ∫ y in Ω, ∫ t in Set.Ioo 0 ℓ, f ((splitLastEquiv d).symm (WithLp.toLp 2 (y, t))) := by
  let e := cylMeasEquiv d
  have hmp : MeasurePreserving e volume (volume.prod volume) := cylMeasEquiv_mp d
  have hpre : e ⁻¹' (Ω ×ˢ Set.Ioo 0 ℓ) = cylinder d Ω ℓ := by
    ext x
    change (projBase x ∈ Ω ∧ x (Fin.last d) ∈ Set.Ioo 0 ℓ) ↔ (projBase x ∈ Ω ∧ x (Fin.last d) ∈ Set.Ioo 0 ℓ)
    rfl
  have hf_prod : IntegrableOn (fun p : EuclideanSpace ℝ (Fin d) × ℝ => f (e.symm p))
      (Ω ×ˢ Set.Ioo 0 ℓ) (volume.prod volume) := by
    have hpre' : e.symm ⁻¹' cylinder d Ω ℓ = Ω ×ˢ Set.Ioo 0 ℓ := by
      ext p; simp [← hpre]
    have h1 := (hmp.symm.integrableOn_comp_preimage e.symm.measurableEmbedding
      (f := f) (s := cylinder d Ω ℓ)).mpr hf
    rwa [hpre'] at h1
  have h1 : ∫ x in cylinder d Ω ℓ, f x =
      ∫ p in Ω ×ˢ Set.Ioo 0 ℓ, f (e.symm p) ∂(volume.prod volume) := by
    rw [← hpre]
    have := hmp.setIntegral_preimage_emb e.measurableEmbedding (fun p => f (e.symm p)) (Ω ×ˢ Set.Ioo 0 ℓ)
    simpa [e.symm_apply_apply] using this
  rw [h1, ← Measure.prod_restrict]
  exact MeasureTheory.integral_prod _ (by rwa [Measure.prod_restrict])

private lemma projBase_continuous {d : ℕ} : Continuous (projBase (d := d)) :=
  (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toContinuousLinearMap.continuous.comp
    (continuous_pi fun l => (EuclideanSpace.proj (𝕜 := ℝ) l.castSucc).continuous)

private lemma cylMeasEquiv_symm_continuous {d : ℕ} :
    Continuous ((cylMeasEquiv d).symm : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin (d + 1))) := by
  change Continuous (fun p : EuclideanSpace ℝ (Fin d) × ℝ =>
    WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (fun k : Fin d => p.1 k) p.2))
  refine (WithLp.linearEquiv 2 ℝ (Fin (d + 1) → ℝ)).symm.toContinuousLinearMap.continuous.comp
    (continuous_pi fun l => ?_)
  by_cases hl : l = Fin.last d
  · subst hl; simpa using continuous_snd
  · let j : Fin d := l.castPred hl
    have heq : (fun p : EuclideanSpace ℝ (Fin d) × ℝ =>
        Fin.snoc (α := fun _ => ℝ) (fun k : Fin d => p.1 k) p.2 l) = fun p => p.1 j := by
      ext p; rw [← Fin.castSucc_castPred l hl, Fin.snoc_castSucc (α := fun _ => ℝ)]
    rw [heq]; exact (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp continuous_fst

private lemma projBase_contDiff {d : ℕ} : ContDiff ℝ (⊤ : ℕ∞) (projBase (d := d)) :=
  (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toContinuousLinearMap.contDiff.comp
    (contDiff_pi.mpr fun l => (EuclideanSpace.proj (𝕜 := ℝ) l.castSucc).contDiff)

private noncomputable def liftBaseCLM (d : ℕ) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin (d + 1)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y => (cylMeasEquiv d).symm (y, 0)
      map_add' := fun y₁ y₂ => by
        ext l; refine Fin.lastCases ?_ ?_ l
        · change Fin.snoc (α := fun _ => ℝ) (fun k : Fin d => (y₁ + y₂) k) 0 (Fin.last d) =
            Fin.snoc (α := fun _ => ℝ) (fun k : Fin d => y₁ k) 0 (Fin.last d) +
            Fin.snoc (α := fun _ => ℝ) (fun k : Fin d => y₂ k) 0 (Fin.last d)
          rw [Fin.snoc_last (α := fun _ => ℝ), Fin.snoc_last (α := fun _ => ℝ),
            Fin.snoc_last (α := fun _ => ℝ), add_zero]
        · intro l'
          change Fin.snoc (α := fun _ => ℝ) (fun k : Fin d => (y₁ + y₂) k) 0 l'.castSucc =
            Fin.snoc (α := fun _ => ℝ) (fun k : Fin d => y₁ k) 0 l'.castSucc +
            Fin.snoc (α := fun _ => ℝ) (fun k : Fin d => y₂ k) 0 l'.castSucc
          rw [Fin.snoc_castSucc (α := fun _ => ℝ), Fin.snoc_castSucc (α := fun _ => ℝ),
            Fin.snoc_castSucc (α := fun _ => ℝ)]; rfl
      map_smul' := fun c y => by
        ext l; refine Fin.lastCases ?_ ?_ l
        · change Fin.snoc (α := fun _ => ℝ) (fun k : Fin d => (c • y) k) 0 (Fin.last d) =
            c * Fin.snoc (α := fun _ => ℝ) (fun k : Fin d => y k) 0 (Fin.last d)
          rw [Fin.snoc_last (α := fun _ => ℝ), Fin.snoc_last (α := fun _ => ℝ), mul_zero]
        · intro l'
          change Fin.snoc (α := fun _ => ℝ) (fun k : Fin d => (c • y) k) 0 l'.castSucc =
            c * Fin.snoc (α := fun _ => ℝ) (fun k : Fin d => y k) 0 l'.castSucc
          rw [Fin.snoc_castSucc (α := fun _ => ℝ), Fin.snoc_castSucc (α := fun _ => ℝ)]; rfl }

private lemma cylMeasEquiv_symm_slice {d : ℕ} (y : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    (cylMeasEquiv d).symm (y, t) = (cylMeasEquiv d).symm (0, t) + liftBaseCLM d y := by
  ext l; refine Fin.lastCases ?_ ?_ l
  · change Fin.snoc (α := fun _ => ℝ) (fun k : Fin d => y k) t (Fin.last d) =
      Fin.snoc (α := fun _ => ℝ) (fun _ : Fin d => (0 : ℝ)) t (Fin.last d) +
      Fin.snoc (α := fun _ => ℝ) (fun k : Fin d => y k) 0 (Fin.last d)
    rw [Fin.snoc_last (α := fun _ => ℝ), Fin.snoc_last (α := fun _ => ℝ),
      Fin.snoc_last (α := fun _ => ℝ), add_zero]
  · intro l'
    change Fin.snoc (α := fun _ => ℝ) (fun k : Fin d => y k) t l'.castSucc =
      Fin.snoc (α := fun _ => ℝ) (fun _ : Fin d => (0 : ℝ)) t l'.castSucc +
      Fin.snoc (α := fun _ => ℝ) (fun k : Fin d => y k) 0 l'.castSucc
    rw [Fin.snoc_castSucc (α := fun _ => ℝ), Fin.snoc_castSucc (α := fun _ => ℝ),
      Fin.snoc_castSucc (α := fun _ => ℝ), zero_add]

private lemma liftBaseCLM_single {d : ℕ} (i : Fin d) :
    liftBaseCLM d (EuclideanSpace.single i 1) = EuclideanSpace.single i.castSucc 1 := by
  ext l; refine Fin.lastCases ?_ ?_ l
  · change Fin.snoc (α := fun _ => ℝ) (fun k : Fin d => (EuclideanSpace.single i (1 : ℝ)) k) 0 (Fin.last d) =
      (EuclideanSpace.single i.castSucc (1 : ℝ)) (Fin.last d)
    rw [Fin.snoc_last (α := fun _ => ℝ), PiLp.single_apply, if_neg (Fin.castSucc_ne_last i).symm]
  · intro j
    change Fin.snoc (α := fun _ => ℝ) (fun k : Fin d => (EuclideanSpace.single i (1 : ℝ)) k) 0 j.castSucc =
      (EuclideanSpace.single i.castSucc (1 : ℝ)) j.castSucc
    rw [Fin.snoc_castSucc (α := fun _ => ℝ), PiLp.single_apply, PiLp.single_apply]
    simp [Fin.castSucc_inj]

set_option maxHeartbeats 800000 in
/-- Product eigenbasis of `D = Ω × (0, ℓ)` (Lemma `lem:product`), combined with
Lemma `lem:ceil`: for any bounded open `Ω` with a `NeumannEigenbasis Ω`, `N_D(L) ≥ (ℓ / π) R_Ω(L)`
and `D` itself admits a `NeumannEigenbasis D`. -/
theorem cylinder_count_ge_riesz_of_eigenbasis {d : ℕ} (hd : 1 ≤ d)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω)
    (B : NeumannEigenbasis Ω) {ℓ : ℝ} (hℓ : 0 < ℓ) {L : ℝ} (hL_pos : 0 < L) :
    (∃ (e : ℕ ≃ (ℕ × ℕ)) (NB : NeumannEigenbasis (cylinder d Ω ℓ)),
      ∀ k : ℕ, NB.eig k = B.eig (e k).1 + cosEig ℓ (e k).2) ∧
    ENNReal.ofReal (ℓ / Real.pi) * neumannRieszMean Ω L ≤
      (neumannCount (cylinder d Ω ℓ) (ENNReal.ofReal L) : ENNReal) := by
  set D := cylinder d Ω ℓ
  have hΩ_meas : MeasurableSet Ω := hopen.measurableSet
  have hD_open : IsOpen D := by
    have heq : D = (cylMeasEquiv d) ⁻¹' (Ω ×ˢ Set.Ioo 0 ℓ) := by
      ext x; simp [D, cylMeasEquiv, cylinder, projBase]
    rw [heq]
    refine (hopen.prod isOpen_Ioo).preimage ?_
    refine Continuous.prodMk ?_ (EuclideanSpace.proj (Fin.last d)).continuous
    exact (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).comp
      (continuous_pi fun i => (EuclideanSpace.proj i.castSucc).continuous)
  have hD_meas : MeasurableSet D := hD_open.measurableSet
  let e := cylMeasEquiv d
  have hmp : MeasurePreserving e volume (volume.prod volume) := cylMeasEquiv_mp d
  have hpre : e ⁻¹' (Ω ×ˢ Set.Ioo 0 ℓ) = D := by
    ext x; simp [e, D, cylMeasEquiv, cylinder, projBase]
  have hmp_res : MeasurePreserving e (volume.restrict D)
      ((volume.restrict Ω).prod (volume.restrict (Set.Ioo 0 ℓ))) := by
    refine ⟨e.measurable, ?_⟩
    rw [Measure.prod_restrict, ← hpre]
    have h1 := hmp.restrict_preimage_emb e.measurableEmbedding (Ω ×ˢ Set.Ioo 0 ℓ)
    exact h1.map_eq
  -- Helper: tensor product `f ⊗ g ∈ L²(D)` for `f ∈ L²(Ω)` and continuous `g` on `[0, ℓ]`.
  have htensor_mem : ∀ (f : L2 Ω) (g : ℝ → ℝ), Continuous g →
      MemLp (fun x : EuclideanSpace ℝ (Fin (d + 1)) => f (projBase x) * (g (x (Fin.last d)) : ℂ))
        2 (volume.restrict D) := by
    intro f g hg
    obtain ⟨t0, _, ht0⟩ := (isCompact_Icc (a := 0) (b := ℓ)).exists_isMaxOn
      ⟨0, le_rfl, hℓ.le⟩ hg.norm.continuousOn
    set Mg := ‖g t0‖
    have hproj_mem : MemLp (fun x => f (projBase x)) 2 (volume.restrict D) := by
      have hf_prod : MemLp (fun p : EuclideanSpace ℝ (Fin d) × ℝ => f p.1) 2
          ((volume.restrict Ω).prod (volume.restrict (Set.Ioo 0 ℓ))) := by
        haveI : IsFiniteMeasure (volume.restrict (Set.Ioo 0 ℓ)) := ⟨by simp⟩
        exact (Lp.memLp f).comp_fst _
      change MemLp (fun x => f (e x).1) 2 (volume.restrict D)
      exact hf_prod.comp_measurePreserving hmp_res
    refine (hproj_mem.norm.const_mul Mg).mono' ?_ ?_
    · refine hproj_mem.aestronglyMeasurable.mul ?_
      exact (Complex.continuous_ofReal.comp (hg.comp (EuclideanSpace.proj (Fin.last d)).continuous)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem hD_meas] with x hx
      rw [norm_mul, Complex.norm_real, mul_comm]
      exact mul_le_mul_of_nonneg_right (ht0 ⟨hx.2.1.le, hx.2.2.le⟩) (norm_nonneg _)
  -- Helper: inner product of two tensor products factors.
  have htensor_inner : ∀ (f₁ f₂ : L2 Ω) (g₁ g₂ : ℝ → ℝ) (hg₁ : Continuous g₁) (hg₂ : Continuous g₂),
      inner ℂ ((htensor_mem f₁ g₁ hg₁).toLp _) ((htensor_mem f₂ g₂ hg₂).toLp _) =
        inner ℂ f₁ f₂ * ((∫ t in Set.Ioo 0 ℓ, g₁ t * g₂ t : ℝ) : ℂ) := by
    intro f₁ f₂ g₁ g₂ hg₁ hg₂
    rw [L2.inner_def]
    have hae : (fun x => inner ℂ ((htensor_mem f₁ g₁ hg₁).toLp _ x)
        ((htensor_mem f₂ g₂ hg₂).toLp _ x)) =ᵐ[volume.restrict D]
        fun x => inner ℂ (f₁ (projBase x)) (f₂ (projBase x)) *
          ((g₁ (x (Fin.last d)) * g₂ (x (Fin.last d)) : ℝ) : ℂ) := by
      filter_upwards [MemLp.coeFn_toLp (htensor_mem f₁ g₁ hg₁),
        MemLp.coeFn_toLp (htensor_mem f₂ g₂ hg₂)] with x hx1 hx2
      rw [hx1, hx2]; simp [Complex.conj_ofReal]; ring
    rw [integral_congr_ae hae]
    have hprod_eq := hmp_res.integral_comp' (g := fun p : EuclideanSpace ℝ (Fin d) × ℝ =>
      inner ℂ (f₁ p.1) (f₂ p.1) * ((g₁ p.2 * g₂ p.2 : ℝ) : ℂ))
    have hrew : ∫ x in D, inner ℂ (f₁ (projBase x)) (f₂ (projBase x)) *
        ((g₁ (x (Fin.last d)) * g₂ (x (Fin.last d)) : ℝ) : ℂ) =
        ∫ p : EuclideanSpace ℝ (Fin d) × ℝ, inner ℂ (f₁ p.1) (f₂ p.1) *
          ((g₁ p.2 * g₂ p.2 : ℝ) : ℂ) ∂((volume.restrict Ω).prod (volume.restrict (Set.Ioo 0 ℓ))) := by
      exact hprod_eq
    rw [hrew, MeasureTheory.integral_prod_mul (f := fun y => inner ℂ (f₁ y) (f₂ y))
      (g := fun t => ((g₁ t * g₂ t : ℝ) : ℂ)), L2.inner_def]
    congr 1; exact integral_ofReal
  -- Basis functions `w (j, r) = e_j ⊗ c_r`.
  let w (p : ℕ × ℕ) : L2 D :=
    (htensor_mem (B.basis p.1) (cosFun ℓ p.2) (continuous_cosFun ℓ p.2)).toLp _
  let grad_w (p : ℕ × ℕ) (m : Fin (d + 1)) : L2 D :=
    Fin.lastCases
      ((htensor_mem (B.basis p.1) (cosFunDeriv ℓ p.2) (continuous_cosFunDeriv ℓ p.2)).toLp _)
      (fun i => (htensor_mem (B.grad p.1 i) (cosFun ℓ p.2) (continuous_cosFun ℓ p.2)).toLp _) m
  have hw_orth : Orthonormal ℂ w := by
    rw [orthonormal_iff_ite]
    intro ⟨j₁, r₁⟩ ⟨j₂, r₂⟩
    rw [htensor_inner (B.basis j₁) (B.basis j₂) (cosFun ℓ r₁) (cosFun ℓ r₂)
      (continuous_cosFun ℓ r₁) (continuous_cosFun ℓ r₂),
      setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hℓ.le,
      integral_cosFun_mul_cosFun hℓ r₁ r₂]
    by_cases hj : j₁ = j₂
    · subst hj
      by_cases hr : r₁ = r₂
      · subst hr; simp [inner_self_eq_norm_sq_to_K, B.basis.orthonormal.1 j₁]
      · simp [hr]
    · simp [hj, B.basis.orthonormal.2 hj]
  -- Helper: slice-averaging map `avgLast b v ∈ L²(Ω)` for continuous `b` and `v ∈ L²(D)`.
  have havgLast : ∀ (b : ℝ → ℝ) (hb : Continuous b) (v : L2 D),
      ∃ vb : L2 Ω, (∀ᵐ y ∂(volume.restrict Ω),
        vb y = ∫ t in Set.Ioo 0 ℓ, (b t : ℂ) * (Lp.aestronglyMeasurable v).mk v
          ((splitLastEquiv d).symm (WithLp.toLp 2 (y, t)))) ∧
      (∀ (f : L2 Ω), inner ℂ f vb = inner ℂ ((htensor_mem f b hb).toLp _) v) := by
    intro b hb v
    haveI : IsFiniteMeasure (volume.restrict (Set.Ioo 0 ℓ)) := ⟨by simp [measure_Ioo_lt_top]⟩
    haveI : IsFiniteMeasure (volume.restrict Ω) := ⟨by simp [hbdd.measure_lt_top]⟩
    let v0 := (Lp.aestronglyMeasurable v).mk v
    have hv0_meas : Measurable v0 := (Lp.aestronglyMeasurable v).stronglyMeasurable_mk.measurable
    have hv0_ae : (v : EuclideanSpace ℝ (Fin (d + 1)) → ℂ) =ᵐ[volume.restrict D] v0 :=
      (Lp.aestronglyMeasurable v).ae_eq_mk
    let vP : EuclideanSpace ℝ (Fin d) × ℝ → ℂ := fun p => v0 (e.symm p)
    have hvP_meas : Measurable vP := hv0_meas.comp e.symm.measurable
    have hvP_ae : vP =ᵐ[(volume.restrict Ω).prod (volume.restrict (Set.Ioo 0 ℓ))] fun p => v (e.symm p) :=
      (hmp_res.symm.quasiMeasurePreserving.ae_eq_comp hv0_ae).symm
    have hvP_L2 : MemLp vP 2 ((volume.restrict Ω).prod (volume.restrict (Set.Ioo 0 ℓ))) :=
      ((Lp.memLp v).comp_measurePreserving hmp_res.symm).ae_eq hvP_ae.symm
    obtain ⟨t0, _, ht0⟩ := (isCompact_Icc (a := 0) (b := ℓ)).exists_isMaxOn
      ⟨0, le_rfl, hℓ.le⟩ hb.norm.continuousOn
    set Mb := ‖b t0‖
    let fn : EuclideanSpace ℝ (Fin d) → ℂ := fun y => ∫ t in Set.Ioo 0 ℓ, (b t : ℂ) * vP (y, t)
    have hprod_int : Integrable (fun p : EuclideanSpace ℝ (Fin d) × ℝ => (b p.2 : ℂ) * vP p)
        ((volume.restrict Ω).prod (volume.restrict (Set.Ioo 0 ℓ))) := by
      exact (hvP_L2.integrable one_le_two).bdd_mul
        (Complex.continuous_ofReal.comp (hb.comp continuous_snd)).aestronglyMeasurable
        (by
          rw [Measure.prod_restrict]
          filter_upwards [ae_restrict_mem (hΩ_meas.prod measurableSet_Ioo)] with p hp
          simpa [Complex.norm_real] using ht0 ⟨hp.2.1.le, hp.2.2.le⟩)
    have hfn_meas : AEStronglyMeasurable fn (volume.restrict Ω) :=
      hprod_int.aestronglyMeasurable.integral_prod_right'
    have hfn_L2 : MemLp fn 2 (volume.restrict Ω) := by
      refine (memLp_two_iff_integrable_sq_norm hfn_meas).mpr ?_
      have hdom : Integrable (fun y => (ℓ * Mb ^ 2) * ∫ t in Set.Ioo 0 ℓ, ‖vP (y, t)‖ ^ 2)
          (volume.restrict Ω) :=
        ((hvP_L2.norm.integrable_sq).integral_prod_left).const_mul (ℓ * Mb ^ 2)
      refine hdom.mono' (hfn_meas.norm.pow 2) ?_
      filter_upwards [hprod_int.prod_right_ae, hvP_L2.norm.integrable_sq.prod_right_ae] with y hy_int hy_sq
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have hvy_meas : AEStronglyMeasurable (fun t => vP (y, t)) (volume.restrict (Set.Ioo 0 ℓ)) :=
        (hvP_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      have hvy_L2 : MemLp (fun t => vP (y, t)) 2 (volume.restrict (Set.Ioo 0 ℓ)) :=
        (memLp_two_iff_integrable_sq_norm hvy_meas).mpr hy_sq
      have hcs : ‖fn y‖ ≤ Mb * ∫ t in Set.Ioo 0 ℓ, ‖vP (y, t)‖ := by
        rw [← integral_const_mul]
        refine (norm_integral_le_integral_norm _).trans ?_
        refine integral_mono_ae hy_int.norm ((hvy_L2.integrable one_le_two).norm.const_mul Mb) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        rw [norm_mul, Complex.norm_real]
        exact mul_le_mul_of_nonneg_right (ht0 ⟨ht.1.le, ht.2.le⟩) (norm_nonneg _)
      calc ‖fn y‖ ^ 2
          ≤ (Mb * ∫ t in Set.Ioo 0 ℓ, ‖vP (y, t)‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hcs 2
        _ = Mb ^ 2 * (∫ t in Set.Ioo 0 ℓ, ‖vP (y, t)‖) ^ 2 := by ring
        _ ≤ Mb ^ 2 * (ℓ * ∫ t in Set.Ioo 0 ℓ, ‖vP (y, t)‖ ^ 2) := by
            gcongr
            let u1 := (memLp_const (1 : ℝ) (p := 2) (μ := volume.restrict (Set.Ioo 0 ℓ))).toLp (fun _ => (1 : ℝ))
            let uf := hvy_L2.norm.toLp (fun t => ‖vP (y, t)‖)
            have hcs2 := real_inner_le_norm u1 uf
            have hinner : inner ℝ u1 uf = ∫ t in Set.Ioo 0 ℓ, ‖vP (y, t)‖ := by
              rw [L2.inner_def]
              refine integral_congr_ae ?_
              filter_upwards [MemLp.coeFn_toLp (memLp_const (1 : ℝ) (p := 2) (μ := volume.restrict (Set.Ioo 0 ℓ))),
                MemLp.coeFn_toLp hvy_L2.norm] with t h1 h2
              rw [h1, h2]; simp
            have hn1 : ‖u1‖ ^ 2 = ℓ := by
              have hsq : ‖u1‖ ^ 2 = ∫ t in Set.Ioo 0 ℓ, (1 : ℝ) ^ 2 := by
                have h := L2.inner_def (𝕜 := ℝ) u1 u1
                rw [real_inner_self_eq_norm_sq] at h; rw [h]
                refine integral_congr_ae ?_
                filter_upwards [MemLp.coeFn_toLp (memLp_const (1 : ℝ) (p := 2) (μ := volume.restrict (Set.Ioo 0 ℓ)))] with t ht
                change inner ℝ (u1 t) (u1 t) = (1 : ℝ) ^ 2
                rw [ht, real_inner_self_eq_norm_sq]; norm_num
              rw [hsq]
              simp [Measure.real_def, Real.volume_Ioo, ENNReal.toReal_ofReal hℓ.le]
            have hn2 : ‖uf‖ ^ 2 = ∫ t in Set.Ioo 0 ℓ, ‖vP (y, t)‖ ^ 2 := by
              have h := L2.inner_def (𝕜 := ℝ) uf uf
              rw [real_inner_self_eq_norm_sq] at h; rw [h]
              refine integral_congr_ae ?_
              filter_upwards [MemLp.coeFn_toLp hvy_L2.norm] with t ht
              change inner ℝ (uf t) (uf t) = ‖vP (y, t)‖ ^ 2
              rw [ht, real_inner_self_eq_norm_sq]; simp
            rw [hinner] at hcs2
            calc (∫ t in Set.Ioo 0 ℓ, ‖vP (y, t)‖) ^ 2
                ≤ (‖u1‖ * ‖uf‖) ^ 2 := pow_le_pow_left₀ (integral_nonneg fun _ => norm_nonneg _) hcs2 2
              _ = ‖u1‖ ^ 2 * ‖uf‖ ^ 2 := mul_pow _ _ _
              _ = ℓ * ∫ t in Set.Ioo 0 ℓ, ‖vP (y, t)‖ ^ 2 := by rw [hn1, hn2]
        _ = (ℓ * Mb ^ 2) * ∫ t in Set.Ioo 0 ℓ, ‖vP (y, t)‖ ^ 2 := by ring
    refine ⟨hfn_L2.toLp fn, hfn_L2.coeFn_toLp, fun f => ?_⟩
    rw [L2.inner_def, L2.inner_def]
    have hae1 : (fun y => inner ℂ (f y) ((hfn_L2.toLp fn) y)) =ᵐ[volume.restrict Ω]
        fun y => ∫ t in Set.Ioo 0 ℓ, inner ℂ (f y * (b t : ℂ)) (vP (y, t)) := by
      filter_upwards [hfn_L2.coeFn_toLp, hprod_int.prod_right_ae] with y hy hy_int
      rw [hy]
      have hcomm : inner ℂ (f y) (∫ t in Set.Ioo 0 ℓ, (b t : ℂ) * vP (y, t)) =
          ∫ t in Set.Ioo 0 ℓ, inner ℂ (f y) ((b t : ℂ) * vP (y, t)) :=
        (integral_inner hy_int (f y)).symm
      rw [hcomm]
      exact setIntegral_congr_fun measurableSet_Ioo fun t _ => by
        simp [Complex.inner, Complex.conj_ofReal]; ring
    rw [integral_congr_ae hae1]
    have hprod_in : Integrable (fun p : EuclideanSpace ℝ (Fin d) × ℝ =>
        inner ℂ (f p.1 * (b p.2 : ℂ)) (vP p))
        ((volume.restrict Ω).prod (volume.restrict (Set.Ioo 0 ℓ))) := by
      have hf_b : MemLp (fun p : EuclideanSpace ℝ (Fin d) × ℝ => f p.1 * (b p.2 : ℂ)) 2
          ((volume.restrict Ω).prod (volume.restrict (Set.Ioo 0 ℓ))) := by
        have hdom : MemLp (fun p : EuclideanSpace ℝ (Fin d) × ℝ => Mb * ‖f p.1‖) 2
            ((volume.restrict Ω).prod (volume.restrict (Set.Ioo 0 ℓ))) :=
          ((Lp.memLp f).comp_fst _).norm.const_mul Mb
        refine hdom.mono' (((Lp.memLp f).comp_fst _).aestronglyMeasurable.mul
          (Complex.continuous_ofReal.comp (hb.comp continuous_snd)).aestronglyMeasurable) ?_
        rw [Measure.prod_restrict]
        filter_upwards [ae_restrict_mem (hΩ_meas.prod measurableSet_Ioo)] with p hp
        rw [norm_mul, Complex.norm_real, mul_comm]
        exact mul_le_mul_of_nonneg_right (ht0 ⟨hp.2.1.le, hp.2.2.le⟩) (norm_nonneg _)
      have hL2 := L2.integrable_inner (𝕜 := ℂ) (hf_b.toLp _) (hvP_L2.toLp _)
      refine hL2.congr ?_
      filter_upwards [MemLp.coeFn_toLp hf_b, MemLp.coeFn_toLp hvP_L2] with p h1 h2
      rw [h1, h2]
    rw [← MeasureTheory.integral_prod _ hprod_in]
    have hrew := hmp_res.integral_comp' (g := fun p => inner ℂ (f p.1 * (b p.2 : ℂ)) (vP p))
    rw [← hrew]
    refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp (htensor_mem f b hb), hv0_ae] with x hx hvx
    rw [hx, hvx, show v0 x = v0 (e.symm (e x)) from congr_arg v0 (e.symm_apply_apply x).symm]
    rfl
  -- Helper: slice-averaging map `avgFirst f v ∈ L²((0, ℓ))` for `f ∈ L²(Ω)` and `v ∈ L²(D)`.
  have havgFirst : ∀ (f : L2 Ω) (v : L2 D),
      ∃ vf : ℝ → ℂ, MemLp vf 2 (volume.restrict (Set.Ioo 0 ℓ)) ∧
      (∀ᵐ t ∂(volume.restrict (Set.Ioo 0 ℓ)),
        vf t = ∫ y in Ω, starRingEnd ℂ (f y) * (Lp.aestronglyMeasurable v).mk v
          ((splitLastEquiv d).symm (WithLp.toLp 2 (y, t)))) ∧
      (∀ (b : ℝ → ℝ) (hb : Continuous b),
        ∫ t in Set.Ioo 0 ℓ, (b t : ℂ) * vf t = inner ℂ ((htensor_mem f b hb).toLp _) v) := by
    intro f v
    haveI : IsFiniteMeasure (volume.restrict (Set.Ioo 0 ℓ)) := ⟨by simp [measure_Ioo_lt_top]⟩
    haveI : IsFiniteMeasure (volume.restrict Ω) := ⟨by simp [hbdd.measure_lt_top]⟩
    let v0 := (Lp.aestronglyMeasurable v).mk v
    have hv0_meas : Measurable v0 := (Lp.aestronglyMeasurable v).stronglyMeasurable_mk.measurable
    have hv0_ae : (v : EuclideanSpace ℝ (Fin (d + 1)) → ℂ) =ᵐ[volume.restrict D] v0 :=
      (Lp.aestronglyMeasurable v).ae_eq_mk
    let vP : EuclideanSpace ℝ (Fin d) × ℝ → ℂ := fun p => v0 (e.symm p)
    have hvP_meas : Measurable vP := hv0_meas.comp e.symm.measurable
    have hvP_ae : vP =ᵐ[(volume.restrict Ω).prod (volume.restrict (Set.Ioo 0 ℓ))] fun p => v (e.symm p) :=
      (hmp_res.symm.quasiMeasurePreserving.ae_eq_comp hv0_ae).symm
    have hvP_L2 : MemLp vP 2 ((volume.restrict Ω).prod (volume.restrict (Set.Ioo 0 ℓ))) :=
      ((Lp.memLp v).comp_measurePreserving hmp_res.symm).ae_eq hvP_ae.symm
    let vf : ℝ → ℂ := fun t => ∫ y in Ω, starRingEnd ℂ (f y) * vP (y, t)
    have hprod_int : Integrable (fun p : EuclideanSpace ℝ (Fin d) × ℝ => starRingEnd ℂ (f p.1) * vP p)
        ((volume.restrict Ω).prod (volume.restrict (Set.Ioo 0 ℓ))) := by
      have hf1 : MemLp (fun p : EuclideanSpace ℝ (Fin d) × ℝ => f p.1) 2
          ((volume.restrict Ω).prod (volume.restrict (Set.Ioo 0 ℓ))) := (Lp.memLp f).comp_fst _
      have hL2 := L2.integrable_inner (𝕜 := ℂ) (hf1.toLp _) (hvP_L2.toLp _)
      refine hL2.congr ?_
      filter_upwards [MemLp.coeFn_toLp hf1, MemLp.coeFn_toLp hvP_L2] with p h1 h2
      rw [h1, h2]; simp [mul_comm]
    have hvf_meas : AEStronglyMeasurable vf (volume.restrict (Set.Ioo 0 ℓ)) := by
      have hswap : Integrable (fun q : ℝ × EuclideanSpace ℝ (Fin d) =>
          starRingEnd ℂ (f q.2) * vP (q.2, q.1))
          ((volume.restrict (Set.Ioo 0 ℓ)).prod (volume.restrict Ω)) :=
        hprod_int.swap
      exact hswap.aestronglyMeasurable.integral_prod_right'
    have hvf_L2 : MemLp vf 2 (volume.restrict (Set.Ioo 0 ℓ)) := by
      refine (memLp_two_iff_integrable_sq_norm hvf_meas).mpr ?_
      have hdom : Integrable (fun t => ‖f‖ ^ 2 * ∫ y in Ω, ‖vP (y, t)‖ ^ 2)
          (volume.restrict (Set.Ioo 0 ℓ)) :=
        ((hvP_L2.norm.integrable_sq).integral_prod_right).const_mul (‖f‖ ^ 2)
      refine hdom.mono' (hvf_meas.norm.pow 2) ?_
      filter_upwards [hprod_int.prod_left_ae, hvP_L2.norm.integrable_sq.prod_left_ae] with t ht_int ht_sq
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have hvt_meas : AEStronglyMeasurable (fun y => vP (y, t)) (volume.restrict Ω) :=
        (hvP_meas.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      have hvt_L2 : MemLp (fun y => vP (y, t)) 2 (volume.restrict Ω) :=
        (memLp_two_iff_integrable_sq_norm hvt_meas).mpr ht_sq
      have hcs : ‖vf t‖ ≤ ‖f‖ * ‖hvt_L2.toLp (fun y => vP (y, t))‖ := by
        have heq : vf t = inner ℂ f (hvt_L2.toLp (fun y => vP (y, t))) := by
          rw [L2.inner_def]; refine integral_congr_ae ?_
          filter_upwards [MemLp.coeFn_toLp hvt_L2] with y hy
          rw [hy]; simp [Complex.inner, mul_comm]
        rw [heq]; exact norm_inner_le_norm _ _
      have hsq_t : ‖hvt_L2.toLp (fun y => vP (y, t))‖ ^ 2 = ∫ y in Ω, ‖vP (y, t)‖ ^ 2 :=
        norm_toLp_complex_sq hvt_L2
      calc ‖vf t‖ ^ 2 ≤ (‖f‖ * ‖hvt_L2.toLp (fun y => vP (y, t))‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hcs 2
        _ = ‖f‖ ^ 2 * ∫ y in Ω, ‖vP (y, t)‖ ^ 2 := by rw [mul_pow, hsq_t]
    refine ⟨vf, hvf_L2, Eventually.of_forall fun _ => rfl, fun b hb => ?_⟩
    obtain ⟨t0, _, ht0⟩ := (isCompact_Icc (a := 0) (b := ℓ)).exists_isMaxOn
      ⟨0, le_rfl, hℓ.le⟩ hb.norm.continuousOn
    have hprod_b : Integrable (fun p : EuclideanSpace ℝ (Fin d) × ℝ =>
        (b p.2 : ℂ) * (starRingEnd ℂ (f p.1) * vP p))
        ((volume.restrict Ω).prod (volume.restrict (Set.Ioo 0 ℓ))) :=
      hprod_int.bdd_mul (Complex.continuous_ofReal.comp (hb.comp continuous_snd)).aestronglyMeasurable
        (by
          rw [Measure.prod_restrict]
          filter_upwards [ae_restrict_mem (hΩ_meas.prod measurableSet_Ioo)] with p hp
          simpa [Complex.norm_real] using ht0 ⟨hp.2.1.le, hp.2.2.le⟩)
    rw [show ∫ t in Set.Ioo 0 ℓ, (b t : ℂ) * vf t =
        ∫ t in Set.Ioo 0 ℓ, ∫ y in Ω, (b t : ℂ) * (starRingEnd ℂ (f y) * vP (y, t)) from
      setIntegral_congr_fun measurableSet_Ioo fun t _ => (integral_const_mul _ _).symm,
      ← MeasureTheory.integral_prod_symm _ hprod_b, L2.inner_def]
    have hrew := hmp_res.integral_comp' (g := fun p => (b p.2 : ℂ) * (starRingEnd ℂ (f p.1) * vP p))
    rw [← hrew]
    refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp (htensor_mem f b hb), hv0_ae] with x hx hvx
    rw [hx, hvx]
    have hinv : e.symm (e x) = x := e.symm_apply_apply x
    rw [show v0 x = vP (e x) by dsimp [vP]; rw [hinv]]
    rw [RCLike.inner_apply, map_mul, Complex.conj_ofReal]
    rw [show (e x).1 = projBase x from rfl, show (e x).2 = x (Fin.last d) from rfl]
    ring
  -- Completeness: `(span w)ᗮ = ⊥` (Lemma `lem:product`).
  have hspan_top : (Submodule.span ℂ (Set.range w))ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro v hv
    haveI : IsFiniteMeasure (volume.restrict (Set.Ioo 0 ℓ)) := ⟨by simp [measure_Ioo_lt_top]⟩
    haveI : IsFiniteMeasure (volume.restrict Ω) := ⟨by simp [hbdd.measure_lt_top]⟩
    let v0 := (Lp.aestronglyMeasurable v).mk v
    have hv0_meas : Measurable v0 := (Lp.aestronglyMeasurable v).stronglyMeasurable_mk.measurable
    have hv0_ae : (v : EuclideanSpace ℝ (Fin (d + 1)) → ℂ) =ᵐ[volume.restrict D] v0 :=
      (Lp.aestronglyMeasurable v).ae_eq_mk
    let vP : EuclideanSpace ℝ (Fin d) × ℝ → ℂ := fun p => v0 (e.symm p)
    have hvP_meas : Measurable vP := hv0_meas.comp e.symm.measurable
    have hvP_ae : vP =ᵐ[(volume.restrict Ω).prod (volume.restrict (Set.Ioo 0 ℓ))] fun p => v (e.symm p) :=
      (hmp_res.symm.quasiMeasurePreserving.ae_eq_comp hv0_ae).symm
    have hvP_L2 : MemLp vP 2 ((volume.restrict Ω).prod (volume.restrict (Set.Ioo 0 ℓ))) :=
      ((Lp.memLp v).comp_measurePreserving hmp_res.symm).ae_eq hvP_ae.symm
    have hall_r : ∀ r : ℕ, ∀ᵐ y ∂(volume.restrict Ω),
        ∫ t in Set.Ioo 0 ℓ, (cosFun ℓ r t : ℂ) * vP (y, t) = 0 := by
      intro r
      obtain ⟨vb, hvb_ae, hvb_in⟩ := havgLast (cosFun ℓ r) (continuous_cosFun ℓ r) v
      have hvb0 : vb = 0 := by
        rw [← B.basis.repr.map_eq_zero_iff]
        ext j
        rw [B.basis.repr_apply_apply, hvb_in (B.basis j), hv (w (j, r)) (Submodule.subset_span ⟨(j, r), rfl⟩)]
        simp
      filter_upwards [hvb_ae, (hvb0 ▸ Lp.coeFn_zero ℂ 2 (volume.restrict Ω))] with y hy hz
      exact hy.symm.trans hz
    have hvP_zero : vP =ᵐ[(volume.restrict Ω).prod (volume.restrict (Set.Ioo 0 ℓ))] 0 := by
      change ∀ᵐ p ∂((volume.restrict Ω).prod (volume.restrict (Set.Ioo 0 ℓ))), vP p = 0
      rw [Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hvP_meas measurable_const)]
      filter_upwards [ae_all_iff.mpr hall_r, hvP_L2.norm.integrable_sq.prod_right_ae] with y hy hy_sq
      have hvy_L2 : MemLp (fun t => vP (y, t)) 2 (volume.restrict (Set.Ioo 0 ℓ)) :=
        (memLp_two_iff_integrable_sq_norm
          (hvP_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable).mpr hy_sq
      exact cosFun_complete hℓ hvy_L2 fun r => by
        rw [intervalIntegral.integral_of_le hℓ.le, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
        exact hy r
    apply Lp.ext
    filter_upwards [hv0_ae, hmp_res.quasiMeasurePreserving.ae_eq_comp hvP_zero,
      Lp.coeFn_zero ℂ 2 (volume.restrict D)] with x hx h0 hz
    rw [hx, hz]; simpa [vP] using h0
  let PB : HilbertBasis (ℕ × ℕ) ℂ (L2 D) := HilbertBasis.mkOfOrthogonalEqBot hw_orth hspan_top
  -- Weak gradient of `w (j, r)`.
  have hwg : ∀ p : ℕ × ℕ, IsWeakGradient D (w p) (grad_w p) := by
    intro ⟨j, r⟩ ψ hψ k
    haveI : IsFiniteMeasure (volume.restrict (Set.Ioo 0 ℓ)) := ⟨by simp [measure_Ioo_lt_top]⟩
    haveI : IsFiniteMeasure (volume.restrict Ω) := ⟨by simp [hbdd.measure_lt_top]⟩
    have hmul_bdd_int : ∀ (f : L2 Ω) (g : ℝ → ℂ) (φ : EuclideanSpace ℝ (Fin (d + 1)) → ℂ),
        Continuous g → Continuous φ → HasCompactSupport φ →
        Integrable (fun p : EuclideanSpace ℝ (Fin d) × ℝ => f p.1 * (g p.2 * φ (e.symm p)))
          ((volume.restrict Ω).prod (volume.restrict (Set.Ioo 0 ℓ))) := by
      intro f g φ hg hφ hφcs
      have h1 : MemLp (fun p : EuclideanSpace ℝ (Fin d) × ℝ => f p.1) 2
          ((volume.restrict Ω).prod (volume.restrict (Set.Ioo 0 ℓ))) := (Lp.memLp f).comp_fst _
      have hsymm_cont : Continuous e.symm := by
        change Continuous (fun p : EuclideanSpace ℝ (Fin d) × ℝ =>
          WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (fun i : Fin d => p.1 i) p.2))
        refine (WithLp.linearEquiv 2 ℝ (Fin (d + 1) → ℝ)).symm.toContinuousLinearMap.continuous.comp
          (continuous_pi fun i => ?_)
        by_cases hi : i = Fin.last d
        · subst hi; simpa using continuous_snd
        · let j : Fin d := i.castPred hi
          have heq : (fun p : EuclideanSpace ℝ (Fin d) × ℝ =>
              Fin.snoc (α := fun _ => ℝ) (fun k : Fin d => p.1 k) p.2 i) = fun p => p.1 j := by
            ext p; rw [← Fin.castSucc_castPred i hi, Fin.snoc_castSucc]
          rw [heq]; exact (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp continuous_fst
      have hf_cont : Continuous e := by
        change Continuous (fun x : EuclideanSpace ℝ (Fin (d + 1)) => (projBase x, x (Fin.last d)))
        exact ((WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toContinuousLinearMap.continuous.comp
          (continuous_pi fun i => (EuclideanSpace.proj (𝕜 := ℝ) i.castSucc).continuous)).prodMk
          (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last d)).continuous
      let cylH : EuclideanSpace ℝ (Fin (d + 1)) ≃ₜ (EuclideanSpace ℝ (Fin d) × ℝ) :=
        { toEquiv := e.toEquiv, continuous_toFun := hf_cont, continuous_invFun := hsymm_cont }
      have h2 : Continuous (fun p : EuclideanSpace ℝ (Fin d) × ℝ => g p.2 * φ (e.symm p)) :=
        (hg.comp continuous_snd).mul (hφ.comp hsymm_cont)
      have hcs2 : HasCompactSupport (fun p : EuclideanSpace ℝ (Fin d) × ℝ => φ (e.symm p)) :=
        hφcs.comp_homeomorph cylH.symm
      by_cases hne : (tsupport (fun p : EuclideanSpace ℝ (Fin d) × ℝ => φ (e.symm p))).Nonempty
      · obtain ⟨p0, _, hp0⟩ := hcs2.isCompact.exists_isMaxOn hne h2.norm.continuousOn
        have hint_sw : Integrable (fun p : EuclideanSpace ℝ (Fin d) × ℝ => (g p.2 * φ (e.symm p)) * f p.1)
            ((volume.restrict Ω).prod (volume.restrict (Set.Ioo 0 ℓ))) :=
          (h1.integrable one_le_two).bdd_mul h2.aestronglyMeasurable (Eventually.of_forall fun p => by
            by_cases hmem : p ∈ tsupport (fun p => φ (e.symm p))
            · exact hp0 hmem
            · rw [image_eq_zero_of_notMem_tsupport hmem, mul_zero, norm_zero]; exact norm_nonneg _)
        exact hint_sw.congr (Eventually.of_forall fun p => mul_comm _ _)
      · have hzero : (fun p : EuclideanSpace ℝ (Fin d) × ℝ => f p.1 * (g p.2 * φ (e.symm p))) = 0 := by
          ext p
          have hnot : p ∉ tsupport (fun p => φ (e.symm p)) := fun hp => hne ⟨p, hp⟩
          simp [image_eq_zero_of_notMem_tsupport hnot]
        rw [hzero]; exact integrable_zero _ _ _
    have hfd_cs : ∀ (i : Fin (d + 1)),
        Continuous (fun x => fderiv ℝ ψ x (EuclideanSpace.single i 1)) ∧
        HasCompactSupport (fun x => fderiv ℝ ψ x (EuclideanSpace.single i 1)) := fun i =>
      ⟨(hψ.1.continuous_fderiv (by simp)).clm_apply continuous_const,
        HasCompactSupport.of_support_subset_isCompact hψ.2.1.isCompact fun x hx => by
          by_contra hnot
          have heq : ψ =ᶠ[𝓝 x] 0 := by
            filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hnot] with y hy
            exact image_eq_zero_of_notMem_tsupport hy
          exact hx (by simp [(hasFDerivAt_const (0 : ℂ) _ |>.congr_of_eventuallyEq heq).fderiv])⟩
    refine Fin.lastCases ?_ ?_ k
    · -- Last coordinate `d`: integrate by parts in `t ∈ (0, ℓ)` for each fixed `y ∈ Ω`.
      have hL_ae : (fun x => w (j, r) x * fderiv ℝ ψ x (EuclideanSpace.single (Fin.last d) 1)) =ᵐ[volume.restrict D]
          fun x => B.basis j (projBase x) * (cosFun ℓ r (x (Fin.last d)) : ℂ) *
            fderiv ℝ ψ x (EuclideanSpace.single (Fin.last d) 1) := by
        filter_upwards [MemLp.coeFn_toLp (htensor_mem (B.basis j) (cosFun ℓ r) (continuous_cosFun ℓ r))] with x hx
        rw [hx]
      have hR_ae : (fun x => grad_w (j, r) (Fin.last d) x * ψ x) =ᵐ[volume.restrict D]
          fun x => B.basis j (projBase x) * (cosFunDeriv ℓ r (x (Fin.last d)) : ℂ) * ψ x := by
        dsimp only [grad_w]; rw [Fin.lastCases_last]
        filter_upwards [MemLp.coeFn_toLp (htensor_mem (B.basis j) (cosFunDeriv ℓ r) (continuous_cosFunDeriv ℓ r))] with x hx
        rw [hx]
      rw [integral_congr_ae hL_ae, integral_congr_ae hR_ae]
      have hL_int : Integrable (fun p : EuclideanSpace ℝ (Fin d) × ℝ =>
          B.basis j p.1 * ((cosFun ℓ r p.2 : ℂ) *
            fderiv ℝ ψ (e.symm p) (EuclideanSpace.single (Fin.last d) 1)))
          ((volume.restrict Ω).prod (volume.restrict (Set.Ioo 0 ℓ))) :=
        hmul_bdd_int (B.basis j) (fun t => (cosFun ℓ r t : ℂ))
          (fun x => fderiv ℝ ψ x (EuclideanSpace.single (Fin.last d) 1))
          (Complex.continuous_ofReal.comp (continuous_cosFun ℓ r))
          (hfd_cs (Fin.last d)).1 (hfd_cs (Fin.last d)).2
      have hR_int : Integrable (fun p : EuclideanSpace ℝ (Fin d) × ℝ =>
          B.basis j p.1 * ((cosFunDeriv ℓ r p.2 : ℂ) * ψ (e.symm p)))
          ((volume.restrict Ω).prod (volume.restrict (Set.Ioo 0 ℓ))) :=
        hmul_bdd_int (B.basis j) (fun t => (cosFunDeriv ℓ r t : ℂ)) ψ
          (Complex.continuous_ofReal.comp (continuous_cosFunDeriv ℓ r))
          hψ.1.continuous hψ.2.1
      have hrewL := hmp_res.integral_comp' (g := fun p =>
        B.basis j p.1 * ((cosFun ℓ r p.2 : ℂ) * fderiv ℝ ψ (e.symm p) (EuclideanSpace.single (Fin.last d) 1)))
      have hrewR := hmp_res.integral_comp' (g := fun p =>
        B.basis j p.1 * ((cosFunDeriv ℓ r p.2 : ℂ) * ψ (e.symm p)))
      rw [show ∫ x in D, B.basis j (projBase x) * (cosFun ℓ r (x (Fin.last d)) : ℂ) *
            fderiv ℝ ψ x (EuclideanSpace.single (Fin.last d) 1) =
            ∫ p, B.basis j p.1 * ((cosFun ℓ r p.2 : ℂ) *
              fderiv ℝ ψ (e.symm p) (EuclideanSpace.single (Fin.last d) 1))
              ∂((volume.restrict Ω).prod (volume.restrict (Set.Ioo 0 ℓ))) by
            rw [← hrewL]; refine integral_congr_ae (Eventually.of_forall fun x => ?_)
            change _ = B.basis j (projBase x) * ((cosFun ℓ r (x (Fin.last d)) : ℂ) *
              fderiv ℝ ψ (e.symm (e x)) (EuclideanSpace.single (Fin.last d) 1))
            rw [e.symm_apply_apply]; ring,
          show ∫ x in D, B.basis j (projBase x) * (cosFunDeriv ℓ r (x (Fin.last d)) : ℂ) * ψ x =
            ∫ p, B.basis j p.1 * ((cosFunDeriv ℓ r p.2 : ℂ) * ψ (e.symm p))
              ∂((volume.restrict Ω).prod (volume.restrict (Set.Ioo 0 ℓ))) by
            rw [← hrewR]; refine integral_congr_ae (Eventually.of_forall fun x => ?_)
            change _ = B.basis j (projBase x) * ((cosFunDeriv ℓ r (x (Fin.last d)) : ℂ) * ψ (e.symm (e x)))
            rw [e.symm_apply_apply]; ring,
          MeasureTheory.integral_prod _ hL_int,
          MeasureTheory.integral_prod _ hR_int,
          ← integral_neg]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      change (∫ t in Set.Ioo 0 ℓ, B.basis j y * ((cosFun ℓ r t : ℂ) *
          fderiv ℝ ψ (e.symm (y, t)) (EuclideanSpace.single (Fin.last d) 1))) =
        -(∫ t in Set.Ioo 0 ℓ, B.basis j y * ((cosFunDeriv ℓ r t : ℂ) * ψ (e.symm (y, t))))
      rw [integral_const_mul, integral_const_mul, ← mul_neg]; congr 1
      let φ : ℝ → ℂ := fun t => ψ (e.symm (y, t))
      have he_line : (fun s : ℝ => e.symm (y, s)) = fun s => e.symm (y, 0) + s • EuclideanSpace.single (Fin.last d) 1 := by
        ext s i; refine Fin.lastCases ?_ ?_ i <;> simp [e, cylMeasEquiv]
      have hφ_cd : ContDiff ℝ (⊤ : ℕ∞) φ := by
        have hlin : ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ => e.symm (y, s)) := by
          rw [he_line]; exact contDiff_const.add (contDiff_id.smul contDiff_const)
        exact hψ.1.comp hlin
      have hφ_d : ∀ t, fderiv ℝ ψ (e.symm (y, t)) (EuclideanSpace.single (Fin.last d) 1) = deriv φ t := fun t => by
        have hd_e : HasDerivAt (fun s : ℝ => e.symm (y, s)) (EuclideanSpace.single (Fin.last d) 1) t := by
          rw [he_line]
          simpa using ((hasDerivAt_id t).smul_const (EuclideanSpace.single (Fin.last d) (1 : ℝ))).const_add (e.symm (y, 0))
        exact ((hψ.1.differentiable (by simp)).differentiableAt.hasFDerivAt.comp_hasDerivAt t hd_e).deriv.symm
      rw [setIntegral_congr_fun measurableSet_Ioo fun t _ => by rw [hφ_d t],
        setIntegral_congr_set Ioo_ae_eq_Ioc, setIntegral_congr_set Ioo_ae_eq_Ioc,
        ← intervalIntegral.integral_of_le hℓ.le, ← intervalIntegral.integral_of_le hℓ.le]
      have hφ_not_mem : ∀ s : ℝ, s ∉ Set.Ioo 0 ℓ → φ s = 0 := fun s hs => by
        have hnot_D : e.symm (y, s) ∉ D := fun hmem => hs (by
          have h2 : (e.symm (y, s)).ofLp (Fin.last d) ∈ Set.Ioo 0 ℓ := hmem.2
          have hl : (e.symm (y, s)).ofLp (Fin.last d) = s := by
            change (Fin.snoc (α := fun _ => ℝ) (fun k : Fin d => y k) s) (Fin.last d) = s
            exact Fin.snoc_last (α := fun _ => ℝ) s (fun k : Fin d => y k)
          rwa [hl] at h2)
        exact image_eq_zero_of_notMem_tsupport (f := ψ) fun hts => hnot_D (hψ.2.2 hts)
      have hφ0 : φ 0 = 0 := hφ_not_mem 0 (by simp)
      have hφℓ : φ ℓ = 0 := hφ_not_mem ℓ (by simp)
      have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
        (u := fun t => (cosFun ℓ r t : ℂ)) (v := φ)
        (u' := fun t => (cosFunDeriv ℓ r t : ℂ)) (v' := deriv φ)
        (a := 0) (b := ℓ)
        (fun t _ => (Complex.continuous_ofReal.comp (continuous_cosFun ℓ r)).continuousAt.continuousWithinAt)
        (fun t _ => hφ_cd.continuous.continuousAt.continuousWithinAt)
        (fun t _ => (hasDerivAt_cosFun (ℓ := ℓ) r t).ofReal_comp)
        (fun t _ => (hφ_cd.differentiable (by simp) t).hasDerivAt)
        ((Complex.continuous_ofReal.comp (continuous_cosFunDeriv ℓ r)).intervalIntegrable 0 ℓ)
        ((hφ_cd.continuous_deriv (by simp)).intervalIntegrable 0 ℓ)
      simpa [hφ0, hφℓ] using hibp
    · -- Base coordinates `i.castSucc`: use `B.isWeakGrad j` on each slice `t ∈ (0, ℓ)`.
      intro i
      have hL_ae : (fun x => w (j, r) x * fderiv ℝ ψ x (EuclideanSpace.single i.castSucc 1)) =ᵐ[volume.restrict D]
          fun x => (cosFun ℓ r (x (Fin.last d)) : ℂ) *
            (B.basis j (projBase x) * fderiv ℝ ψ x (EuclideanSpace.single i.castSucc 1)) := by
        filter_upwards [MemLp.coeFn_toLp (htensor_mem (B.basis j) (cosFun ℓ r) (continuous_cosFun ℓ r))] with x hx
        rw [hx]; ring
      have hR_ae : (fun x => grad_w (j, r) i.castSucc x * ψ x) =ᵐ[volume.restrict D]
          fun x => (cosFun ℓ r (x (Fin.last d)) : ℂ) * (B.grad j i (projBase x) * ψ x) := by
        dsimp only [grad_w]; rw [Fin.lastCases_castSucc]
        filter_upwards [MemLp.coeFn_toLp (htensor_mem (B.grad j i) (cosFun ℓ r) (continuous_cosFun ℓ r))] with x hx
        rw [hx]; ring
      rw [integral_congr_ae hL_ae, integral_congr_ae hR_ae]
      have hL_int : Integrable (fun p : EuclideanSpace ℝ (Fin d) × ℝ =>
          (cosFun ℓ r p.2 : ℂ) * (B.basis j p.1 * fderiv ℝ ψ (e.symm p) (EuclideanSpace.single i.castSucc 1)))
          ((volume.restrict Ω).prod (volume.restrict (Set.Ioo 0 ℓ))) :=
        (hmul_bdd_int (B.basis j) (fun t => (cosFun ℓ r t : ℂ))
          (fun x => fderiv ℝ ψ x (EuclideanSpace.single i.castSucc 1))
          (Complex.continuous_ofReal.comp (continuous_cosFun ℓ r))
          (hfd_cs i.castSucc).1 (hfd_cs i.castSucc).2).congr (Eventually.of_forall fun _ => by ring)
      have hR_int : Integrable (fun p : EuclideanSpace ℝ (Fin d) × ℝ =>
          (cosFun ℓ r p.2 : ℂ) * (B.grad j i p.1 * ψ (e.symm p)))
          ((volume.restrict Ω).prod (volume.restrict (Set.Ioo 0 ℓ))) :=
        (hmul_bdd_int (B.grad j i) (fun t => (cosFun ℓ r t : ℂ)) ψ
          (Complex.continuous_ofReal.comp (continuous_cosFun ℓ r))
          hψ.1.continuous hψ.2.1).congr (Eventually.of_forall fun _ => by ring)
      have hrewL := hmp_res.integral_comp' (g := fun p =>
        (cosFun ℓ r p.2 : ℂ) * (B.basis j p.1 * fderiv ℝ ψ (e.symm p) (EuclideanSpace.single i.castSucc 1)))
      have hrewR := hmp_res.integral_comp' (g := fun p =>
        (cosFun ℓ r p.2 : ℂ) * (B.grad j i p.1 * ψ (e.symm p)))
      rw [show ∫ x in D, (cosFun ℓ r (x (Fin.last d)) : ℂ) *
            (B.basis j (projBase x) * fderiv ℝ ψ x (EuclideanSpace.single i.castSucc 1)) =
            ∫ p, (cosFun ℓ r p.2 : ℂ) * (B.basis j p.1 * fderiv ℝ ψ (e.symm p) (EuclideanSpace.single i.castSucc 1))
              ∂((volume.restrict Ω).prod (volume.restrict (Set.Ioo 0 ℓ))) by
            rw [← hrewL]; refine integral_congr_ae (Eventually.of_forall fun x => ?_)
            change _ = (cosFun ℓ r (x (Fin.last d)) : ℂ) *
              (B.basis j (projBase x) * fderiv ℝ ψ (e.symm (e x)) (EuclideanSpace.single i.castSucc 1))
            rw [e.symm_apply_apply],
          show ∫ x in D, (cosFun ℓ r (x (Fin.last d)) : ℂ) * (B.grad j i (projBase x) * ψ x) =
            ∫ p, (cosFun ℓ r p.2 : ℂ) * (B.grad j i p.1 * ψ (e.symm p))
              ∂((volume.restrict Ω).prod (volume.restrict (Set.Ioo 0 ℓ))) by
            rw [← hrewR]; refine integral_congr_ae (Eventually.of_forall fun x => ?_)
            change _ = (cosFun ℓ r (x (Fin.last d)) : ℂ) * (B.grad j i (projBase x) * ψ (e.symm (e x)))
            rw [e.symm_apply_apply],
          MeasureTheory.integral_prod_symm _ hL_int,
          MeasureTheory.integral_prod_symm _ hR_int,
          ← integral_neg]
      refine setIntegral_congr_fun measurableSet_Ioo fun t _ => ?_
      change (∫ y in Ω, (cosFun ℓ r t : ℂ) *
          (B.basis j y * fderiv ℝ ψ (e.symm (y, t)) (EuclideanSpace.single i.castSucc 1))) =
        -(∫ y in Ω, (cosFun ℓ r t : ℂ) * (B.grad j i y * ψ (e.symm (y, t))))
      rw [integral_const_mul, integral_const_mul, ← mul_neg]; congr 1
      let ψt : EuclideanSpace ℝ (Fin d) → ℂ := fun y => ψ (e.symm (y, t))
      have hψt_test : TestFunction Ω ψt := by
        have hproj_symm : ∀ y : EuclideanSpace ℝ (Fin d), projBase (e.symm (y, t)) = y := fun y => by
          ext l; exact Fin.snoc_castSucc (α := fun _ => ℝ) t (fun k : Fin d => y k) l
        have hsupp_sub : Function.support ψt ⊆ projBase '' tsupport ψ := fun y hy =>
          ⟨e.symm (y, t), subset_tsupport ψ hy, hproj_symm y⟩
        have hK : IsCompact (projBase '' tsupport ψ) := hψ.2.1.isCompact.image projBase_continuous
        refine ⟨hψ.1.comp (by
          have : (fun y => e.symm (y, t)) = fun y => e.symm (0, t) + liftBaseCLM d y :=
            funext fun y => cylMeasEquiv_symm_slice y t
          rw [this]; exact contDiff_const.add (liftBaseCLM d).contDiff),
          HasCompactSupport.of_support_subset_isCompact hK hsupp_sub,
          (closure_minimal hsupp_sub hK.isClosed).trans ?_⟩
        rintro _ ⟨x, hx, rfl⟩; exact (hψ.2.2 hx).1
      have hfd_t : ∀ y, fderiv ℝ ψ (e.symm (y, t)) (EuclideanSpace.single i.castSucc 1) =
          fderiv ℝ ψt y (EuclideanSpace.single i 1) := fun y => by
        have hd_e : HasFDerivAt (fun y' : EuclideanSpace ℝ (Fin d) => e.symm (y', t)) (liftBaseCLM d) y := by
          have : (fun y' => e.symm (y', t)) = fun y' => e.symm (0, t) + liftBaseCLM d y' :=
            funext fun y' => cylMeasEquiv_symm_slice y' t
          rw [this]; exact (liftBaseCLM d).hasFDerivAt.const_add (e.symm (0, t))
        have hcomp := (hψ.1.differentiable (by simp)).differentiableAt.hasFDerivAt.comp y hd_e
        change fderiv ℝ ψ (e.symm (y, t)) (EuclideanSpace.single i.castSucc 1) =
          fderiv ℝ (ψ ∘ fun y' => e.symm (y', t)) y (EuclideanSpace.single i 1)
        rw [hcomp.fderiv]
        simp [liftBaseCLM_single]
      rw [setIntegral_congr_fun hΩ_meas fun y _ => by rw [hfd_t y]]
      exact B.isWeakGrad j ψt hψt_test i
  -- Enumerate `ℕ × ℕ` into `ℕ` with `eig (j, r) = B.eig j + cosEig ℓ r`.
  let eig_p (p : ℕ × ℕ) : ℝ := B.eig p.1 + cosEig ℓ p.2
  have heig_fin : ∀ t : ℝ, {p : ℕ × ℕ | eig_p p < t}.Finite := by
    intro t
    have h1 : {j : ℕ | B.eig j < t}.Finite := B.finite_sublevel t
    let M := Nat.ceil (ℓ * Real.sqrt (max t 0) / Real.pi) + 1
    refine (h1.prod (Set.finite_Iio M)).subset fun ⟨j, r⟩ hr => ?_
    change B.eig j + cosEig ℓ r < t at hr
    have hcos_eq : cosEig ℓ r = (Real.pi * (r : ℝ) / ℓ) ^ 2 := rfl
    rw [hcos_eq] at hr
    refine ⟨by change B.eig j < t; linarith [sq_nonneg (Real.pi * (r : ℝ) / ℓ)], ?_⟩
    have hsq : (Real.pi * (r : ℝ) / ℓ) ^ 2 < max t 0 := by
      have : (Real.pi * (r : ℝ) / ℓ) ^ 2 < t := by linarith [B.eig_nonneg j]
      exact this.trans_le (le_max_left _ _)
    have hlt : Real.pi * (r : ℝ) / ℓ < Real.sqrt (max t 0) :=
      (Real.lt_sqrt (by positivity)).mpr hsq
    have hr_lt : (r : ℝ) < ℓ * Real.sqrt (max t 0) / Real.pi := by
      exact (lt_div_iff₀ Real.pi_pos).mpr (by linarith [(div_lt_iff₀ hℓ).mp hlt])
    exact lt_of_le_of_lt (by exact_mod_cast (hr_lt.le.trans (Nat.le_ceil _))) (Nat.lt_succ_self _)
  obtain ⟨enum, henum_mono⟩ := exists_monotone_equiv_nat eig_p
    (fun _ => add_nonneg (B.eig_nonneg _) (sq_nonneg _)) heig_fin
  have heig0 : eig_p (enum 0) = 0 := by
    have hle : eig_p (enum 0) ≤ eig_p (0, 0) := by
      have h := henum_mono (Nat.zero_le (enum.symm (0, 0)))
      simpa [enum.apply_symm_apply] using h
    exact le_antisymm (hle.trans_eq (by simp [eig_p, B.eig_zero, cosEig]))
      (add_nonneg (B.eig_nonneg _) (sq_nonneg _))
  -- Weak eigenvalue equation on `D` (via `lem:average-weak` and `ae_eq_zero_of_integral_test_eq_zero`).
  have hweak_D : ∀ (p : ℕ × ℕ) (v : L2 D) (hv : Fin (d + 1) → L2 D),
      IsWeakGradient D v hv →
      ∑ m : Fin (d + 1), inner ℂ (grad_w p m) (hv m) = (eig_p p : ℂ) * inner ℂ (w p) v := by
    intro ⟨j, r⟩ v hv hvg
    -- Average `v` and `hv` against `cosFun ℓ r` and `B.basis j`.
    obtain ⟨v_cr, hvcr_ae, hvcr_in⟩ := havgLast (cosFun ℓ r) (continuous_cosFun ℓ r) v
    have hgi_cr : ∀ i : Fin d, ∃ g_cr : L2 Ω,
        (∀ f : L2 Ω, inner ℂ f g_cr = inner ℂ ((htensor_mem f (cosFun ℓ r) (continuous_cosFun ℓ r)).toLp _) (hv i.castSucc)) ∧
        (∀ᵐ y ∂(volume.restrict Ω), g_cr y = ∫ t in Set.Ioo 0 ℓ, (cosFun ℓ r t : ℂ) *
          (Lp.aestronglyMeasurable (hv i.castSucc)).mk (hv i.castSucc) ((splitLastEquiv d).symm (WithLp.toLp 2 (y, t)))) := fun i => by
      obtain ⟨g_cr, h1, h2⟩ := havgLast (cosFun ℓ r) (continuous_cosFun ℓ r) (hv i.castSucc)
      exact ⟨g_cr, h2, h1⟩
    choose g_cr hgcr_in hgcr_ae using hgi_cr
    have hvcr_wg : IsWeakGradient Ω v_cr g_cr := by
      intro ψ hψ i
      haveI : IsFiniteMeasure (volume.restrict (Set.Ioo 0 ℓ)) := ⟨by simp [measure_Ioo_lt_top]⟩
      haveI : IsFiniteMeasure (volume.restrict Ω) := ⟨by simp [hbdd.measure_lt_top]⟩
      let v0 := (Lp.aestronglyMeasurable v).mk v
      let g0 := (Lp.aestronglyMeasurable (hv i.castSucc)).mk (hv i.castSucc)
      let vP : EuclideanSpace ℝ (Fin d) × ℝ → ℂ := fun p => v0 (e.symm p)
      let gP : EuclideanSpace ℝ (Fin d) × ℝ → ℂ := fun p => g0 (e.symm p)
      have hv0_ae : (v : EuclideanSpace ℝ (Fin (d + 1)) → ℂ) =ᵐ[volume.restrict D] v0 :=
        (Lp.aestronglyMeasurable v).ae_eq_mk
      have hg0_ae : (hv i.castSucc : EuclideanSpace ℝ (Fin (d + 1)) → ℂ) =ᵐ[volume.restrict D] g0 :=
        (Lp.aestronglyMeasurable (hv i.castSucc)).ae_eq_mk
      have hvP_meas : Measurable vP := (Lp.aestronglyMeasurable v).stronglyMeasurable_mk.measurable.comp e.symm.measurable
      have hgP_meas : Measurable gP := (Lp.aestronglyMeasurable (hv i.castSucc)).stronglyMeasurable_mk.measurable.comp e.symm.measurable
      have hvP_L2 : MemLp vP 2 ((volume.restrict Ω).prod (volume.restrict (Set.Ioo 0 ℓ))) :=
        ((Lp.memLp v).comp_measurePreserving hmp_res.symm).ae_eq
          (hmp_res.symm.quasiMeasurePreserving.ae_eq_comp hv0_ae)
      have hgP_L2 : MemLp gP 2 ((volume.restrict Ω).prod (volume.restrict (Set.Ioo 0 ℓ))) :=
        ((Lp.memLp (hv i.castSucc)).comp_measurePreserving hmp_res.symm).ae_eq
          (hmp_res.symm.quasiMeasurePreserving.ae_eq_comp hg0_ae)
      let dψ : EuclideanSpace ℝ (Fin d) → ℂ := fun y => fderiv ℝ ψ y (EuclideanSpace.single i 1)
      have hdψ_cont : Continuous dψ := (hψ.1.continuous_fderiv (by simp)).clm_apply continuous_const
      have hdψ_cs : HasCompactSupport dψ :=
        HasCompactSupport.of_support_subset_isCompact hψ.2.1.isCompact fun y hy => by
          by_contra hnot
          have heq : ψ =ᶠ[𝓝 y] 0 := by
            filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hnot] with y' hy'
            exact image_eq_zero_of_notMem_tsupport hy'
          exact hy (by simp [dψ, (hasFDerivAt_const (0 : ℂ) _ |>.congr_of_eventuallyEq heq).fderiv])
      have hbd : ∀ (f : EuclideanSpace ℝ (Fin d) → ℂ), Continuous f → HasCompactSupport f →
          ∃ C : ℝ, 0 ≤ C ∧ ∀ y, ‖f y‖ ≤ C := fun f hf hcs => by
        by_cases hne : (tsupport f).Nonempty
        · obtain ⟨y0, _, hy0⟩ := hcs.isCompact.exists_isMaxOn hne hf.norm.continuousOn
          refine ⟨‖f y0‖, norm_nonneg _, fun y => ?_⟩
          by_cases hm : y ∈ tsupport f
          · exact hy0 hm
          · simp [image_eq_zero_of_notMem_tsupport hm]
        · refine ⟨0, le_rfl, fun y => ?_⟩
          simp [image_eq_zero_of_notMem_tsupport (fun hy => hne ⟨y, hy⟩)]
      obtain ⟨C1, hC1_nn, hC1⟩ := hbd dψ hdψ_cont hdψ_cs
      obtain ⟨C2, hC2_nn, hC2⟩ := hbd ψ hψ.1.continuous hψ.2.1
      let F : EuclideanSpace ℝ (Fin d) × ℝ → ℂ := fun p => vP p * dψ p.1 + gP p * ψ p.1
      have hF_L2 : MemLp F 2 ((volume.restrict Ω).prod (volume.restrict (Set.Ioo 0 ℓ))) := by
        have h1 : MemLp (fun p : EuclideanSpace ℝ (Fin d) × ℝ => vP p * dψ p.1) 2
            ((volume.restrict Ω).prod (volume.restrict (Set.Ioo 0 ℓ))) :=
          (hvP_L2.norm.const_mul C1).mono'
            (hvP_L2.aestronglyMeasurable.mul (hdψ_cont.comp continuous_fst).aestronglyMeasurable)
            (Eventually.of_forall fun p => by
              rw [norm_mul, mul_comm]; exact mul_le_mul_of_nonneg_right (hC1 p.1) (norm_nonneg _))
        have h2 : MemLp (fun p : EuclideanSpace ℝ (Fin d) × ℝ => gP p * ψ p.1) 2
            ((volume.restrict Ω).prod (volume.restrict (Set.Ioo 0 ℓ))) :=
          (hgP_L2.norm.const_mul C2).mono'
            (hgP_L2.aestronglyMeasurable.mul (hψ.1.continuous.comp continuous_fst).aestronglyMeasurable)
            (Eventually.of_forall fun p => by
              rw [norm_mul, mul_comm]; exact mul_le_mul_of_nonneg_right (hC2 p.1) (norm_nonneg _))
        exact h1.add h2
      have hF_int : Integrable F ((volume.restrict Ω).prod (volume.restrict (Set.Ioo 0 ℓ))) :=
        hF_L2.integrable one_le_two
      let z : ℝ → ℂ := fun t => ∫ y in Ω, F (y, t)
      have hz_meas : AEStronglyMeasurable z (volume.restrict (Set.Ioo 0 ℓ)) :=
        hF_int.swap.aestronglyMeasurable.integral_prod_right'
      have hz_L2 : MemLp z 2 (volume.restrict (Set.Ioo 0 ℓ)) := by
        refine (memLp_two_iff_integrable_sq_norm hz_meas).mpr ?_
        have hdom : Integrable (fun t => (volume Ω).toReal * ∫ y in Ω, ‖F (y, t)‖ ^ 2)
            (volume.restrict (Set.Ioo 0 ℓ)) :=
          (hF_L2.norm.integrable_sq.integral_prod_right).const_mul _
        refine hdom.mono' (hz_meas.norm.pow 2) ?_
        filter_upwards [hF_L2.norm.integrable_sq.prod_left_ae] with t ht_sq
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have hFt_L2 : MemLp (fun y => F (y, t)) 2 (volume.restrict Ω) :=
          (memLp_two_iff_integrable_sq_norm
            (((hvP_meas.mul (hdψ_cont.measurable.comp measurable_fst)).add
              (hgP_meas.mul (hψ.1.continuous.measurable.comp measurable_fst))).comp
              (measurable_id.prodMk measurable_const)).aestronglyMeasurable).mpr ht_sq
        have h1_mem : MemLp (fun _ : EuclideanSpace ℝ (Fin d) => (1 : ℂ)) 2 (volume.restrict Ω) :=
          memLp_const 1
        have hcs : ‖z t‖ ≤ ‖h1_mem.toLp _‖ * ‖hFt_L2.toLp _‖ := by
          have heq : z t = inner ℂ (h1_mem.toLp _) (hFt_L2.toLp _) := by
            rw [L2.inner_def]; refine integral_congr_ae ?_
            filter_upwards [MemLp.coeFn_toLp h1_mem, MemLp.coeFn_toLp hFt_L2] with y h1 h2
            rw [h1, h2]; simp
          rw [heq]; exact norm_inner_le_norm _ _
        have hsq1 : ‖h1_mem.toLp _‖ ^ 2 = (volume Ω).toReal := by
          rw [norm_toLp_complex_sq h1_mem]; simp [Measure.real_def]
        have hsqF : ‖hFt_L2.toLp _‖ ^ 2 = ∫ y in Ω, ‖F (y, t)‖ ^ 2 :=
          norm_toLp_complex_sq hFt_L2
        calc ‖z t‖ ^ 2 ≤ (‖h1_mem.toLp _‖ * ‖hFt_L2.toLp _‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) hcs 2
          _ = (volume Ω).toReal * ∫ y in Ω, ‖F (y, t)‖ ^ 2 := by rw [mul_pow, hsq1, hsqF]
      -- Identify `z =ᵐ 0` on `(0, ℓ)` via `ae_eq_zero_of_integral_test_eq_zero` in dimension 1.
      let e1 : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ :=
        (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)
      let e1L : EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] ℝ :=
        { toLinearEquiv := (WithLp.linearEquiv 2 ℝ (Fin 1 → ℝ)).trans
            (LinearEquiv.funUnique (Fin 1) ℝ ℝ)
          norm_map' := fun x => by
            have hsq : ‖x‖ ^ 2 = |x 0| ^ 2 := by
              rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]; simp [Real.norm_eq_abs]
            have h1 := (sq_eq_sq₀ (norm_nonneg x) (abs_nonneg (x 0))).mp hsq
            simpa [Real.norm_eq_abs] using h1.symm }
      have hmp1 : MeasurePreserving e1 volume volume :=
        (volume_preserving_funUnique (Fin 1) ℝ).comp (PiLp.volume_preserving_ofLp (Fin 1))
      let I1 : Set (EuclideanSpace ℝ (Fin 1)) := e1 ⁻¹' Set.Ioo 0 ℓ
      have hI1_open : IsOpen I1 := isOpen_Ioo.preimage e1L.continuous
      have hI1_bdd : Bornology.IsBounded I1 := by
        rw [isBounded_iff_forall_norm_le]
        refine ⟨ℓ, fun x hx => ?_⟩
        have hmem : e1L x ∈ Set.Ioo 0 ℓ := hx
        rw [← e1L.norm_map x, Real.norm_eq_abs, abs_of_pos hmem.1]; exact hmem.2.le
      have hmp1_res : MeasurePreserving e1 (volume.restrict I1) (volume.restrict (Set.Ioo 0 ℓ)) := by
        simpa [I1] using hmp1.restrict_preimage measurableSet_Ioo
      have hz1_L2 : MemLp (fun s : EuclideanSpace ℝ (Fin 1) => z (e1 s)) 2 (volume.restrict I1) :=
        hz_L2.comp_measurePreserving hmp1_res
      have hz1_zero : hz1_L2.toLp (fun s => z (e1 s)) = 0 := by
        refine ae_eq_zero_of_integral_test_eq_zero hI1_open hI1_bdd fun η hη => ?_
        let Φ : EuclideanSpace ℝ (Fin (d + 1)) → ℂ := fun x => ψ (projBase x) * η (e1L.symm (x (Fin.last d)))
        have hproj_cd : ContDiff ℝ (⊤ : ℕ∞) (projBase (d := d)) := projBase_contDiff
        have hlast_cd : ContDiff ℝ (⊤ : ℕ∞) (fun x : EuclideanSpace ℝ (Fin (d + 1)) => e1L.symm (x (Fin.last d))) :=
          e1L.symm.contDiff.comp (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last d)).contDiff
        have hΦ_test : TestFunction D Φ := by
          refine ⟨(hψ.1.comp hproj_cd).mul (hη.1.comp hlast_cd), ?_, ?_⟩
          · have hK : IsCompact ((fun p : EuclideanSpace ℝ (Fin d) × ℝ => e.symm p) ''
                (tsupport ψ ×ˢ (e1 '' tsupport η))) :=
              (hψ.2.1.isCompact.prod (hη.2.1.isCompact.image e1L.continuous)).image
                cylMeasEquiv_symm_continuous
            refine HasCompactSupport.of_support_subset_isCompact hK fun x hx => ?_
            have h1 : ψ (projBase x) ≠ 0 := left_ne_zero_of_mul hx
            have h2 : η (e1L.symm (x (Fin.last d))) ≠ 0 := right_ne_zero_of_mul hx
            exact ⟨e x, ⟨subset_tsupport ψ h1, e1L.symm (x (Fin.last d)), subset_tsupport η h2, by
              change e1L (e1L.symm (x (Fin.last d))) = x (Fin.last d); exact e1L.apply_symm_apply _⟩,
              e.symm_apply_apply x⟩
          · have hK : IsCompact ((fun p : EuclideanSpace ℝ (Fin d) × ℝ => e.symm p) ''
                (tsupport ψ ×ˢ (e1 '' tsupport η))) :=
              (hψ.2.1.isCompact.prod (hη.2.1.isCompact.image e1L.continuous)).image
                cylMeasEquiv_symm_continuous
            have hsub_supp : Function.support Φ ⊆ (fun p : EuclideanSpace ℝ (Fin d) × ℝ => e.symm p) ''
                (tsupport ψ ×ˢ (e1 '' tsupport η)) := fun x hx =>
              ⟨e x, ⟨subset_tsupport ψ (left_ne_zero_of_mul hx), e1L.symm (x (Fin.last d)),
                subset_tsupport η (right_ne_zero_of_mul hx),
                by change e1L (e1L.symm (x (Fin.last d))) = x (Fin.last d); exact e1L.apply_symm_apply _⟩,
                e.symm_apply_apply x⟩
            refine (closure_minimal hsub_supp hK.isClosed).trans ?_
            rintro _ ⟨⟨y, t⟩, ⟨hy, s, hs, rfl⟩, rfl⟩
            refine ⟨by
                have hp : (WithLp.toLp 2 fun i : Fin d => (e.symm (y, e1 s)).ofLp i.castSucc) = y := by
                  ext l; exact Fin.snoc_castSucc (α := fun _ => ℝ) (e1 s) (fun k : Fin d => y k) l
                rw [hp]; exact hψ.2.2 hy, ?_⟩
            have hst : e1 s ∈ Set.Ioo 0 ℓ := hη.2.2 hs
            have hl : (e.symm (y, e1 s)).ofLp (Fin.last d) = e1 s :=
              Fin.snoc_last (α := fun _ => ℝ) (e1 s) (fun k : Fin d => y k)
            rw [hl]; exact hst
        have hΦ_fd : ∀ x, fderiv ℝ Φ x (EuclideanSpace.single i.castSucc 1) =
            dψ (projBase x) * η (e1L.symm (x (Fin.last d))) := fun x => by
          let projCLM : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
            LinearMap.toContinuousLinearMap
              { toFun := projBase
                map_add' := fun _ _ => rfl
                map_smul' := fun _ _ => rfl }
          have hd1 := (hψ.1.differentiable (by simp)).differentiableAt.hasFDerivAt.comp x projCLM.hasFDerivAt
          have hd2 := (hη.1.differentiable (by simp)).differentiableAt.hasFDerivAt.comp x
            (e1L.symm.toContinuousLinearMap.comp (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last d))).hasFDerivAt
          have hmul := hd1.mul hd2
          change fderiv ℝ ((ψ ∘ projCLM) * (η ∘ (e1L.symm.toContinuousLinearMap.comp (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last d))))) x
              (EuclideanSpace.single i.castSucc 1) = dψ (projBase x) * η (e1L.symm (x (Fin.last d)))
          rw [hmul.fderiv]
          have hproj_e : projCLM (EuclideanSpace.single i.castSucc (1 : ℝ)) = EuclideanSpace.single i 1 := by
            ext l
            change (EuclideanSpace.single i.castSucc (1 : ℝ) : EuclideanSpace ℝ (Fin (d + 1))) l.castSucc =
              (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin d)) l
            simp [PiLp.single_apply, Fin.castSucc_inj]
          have hlast_e : (EuclideanSpace.single i.castSucc (1 : ℝ) : EuclideanSpace ℝ (Fin (d + 1))) (Fin.last d) = 0 := by
            rw [PiLp.single_apply, if_neg (Fin.castSucc_ne_last i).symm]
          simp [dψ, hproj_e, projCLM]; exact mul_comm _ _
        have hD_eq : ∫ x in D, (v0 x * fderiv ℝ Φ x (EuclideanSpace.single i.castSucc 1) +
            g0 x * Φ x) = 0 := by
          have h1 := hvg Φ hΦ_test i.castSucc
          have hL : ∫ x in D, v0 x * fderiv ℝ Φ x (EuclideanSpace.single i.castSucc 1) =
              ∫ x in D, v x * fderiv ℝ Φ x (EuclideanSpace.single i.castSucc 1) :=
            integral_congr_ae (hv0_ae.symm.mono fun x hx => by dsimp only; rw [hx])
          have hR : ∫ x in D, g0 x * Φ x = ∫ x in D, hv i.castSucc x * Φ x :=
            integral_congr_ae (hg0_ae.symm.mono fun x hx => by dsimp only; rw [hx])
          have hI1' : IntegrableOn (fun x => v0 x * fderiv ℝ Φ x (EuclideanSpace.single i.castSucc 1)) D volume := by
            have hd_mem : MemLp (fun x => fderiv ℝ Φ x (EuclideanSpace.single i.castSucc 1)) 2 (volume.restrict D) :=
              (((hΦ_test.1.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
                (HasCompactSupport.of_support_subset_isCompact hΦ_test.2.1.isCompact fun x hx => by
                  by_contra hnot
                  have heq : Φ =ᶠ[𝓝 x] 0 := by
                    filter_upwards [(isClosed_tsupport Φ).isOpen_compl.mem_nhds hnot] with y hy
                    exact image_eq_zero_of_notMem_tsupport hy
                  exact hx (by simp [(hasFDerivAt_const (0 : ℂ) _ |>.congr_of_eventuallyEq heq).fderiv]))
                (p := 2)).mono_measure Measure.restrict_le_self
            exact ((Lp.memLp v).integrable_mul hd_mem).congr (hv0_ae.mono fun x hx => by dsimp only [Pi.mul_apply]; rw [hx])
          have hI2' : IntegrableOn (fun x => g0 x * Φ x) D volume :=
            ((Lp.memLp (hv i.castSucc)).integrable_mul
              ((hΦ_test.1.continuous.memLp_of_hasCompactSupport hΦ_test.2.1 (p := 2)).mono_measure
                Measure.restrict_le_self)).congr (hg0_ae.mono fun x hx => by dsimp only [Pi.mul_apply]; rw [hx])
          rw [integral_add hI1' hI2', hL, hR, h1, neg_add_cancel]
        have hη_bd : ∃ Cη : ℝ, 0 ≤ Cη ∧ ∀ s : EuclideanSpace ℝ (Fin 1), ‖η s‖ ≤ Cη := by
          by_cases hne : (tsupport η).Nonempty
          · obtain ⟨s0, _, hs0⟩ := hη.2.1.isCompact.exists_isMaxOn hne hη.1.continuous.norm.continuousOn
            refine ⟨‖η s0‖, norm_nonneg _, fun s => ?_⟩
            by_cases hm : s ∈ tsupport η
            · exact hs0 hm
            · rw [image_eq_zero_of_notMem_tsupport hm, norm_zero]; exact norm_nonneg _
          · exact ⟨0, le_rfl, fun s => by simp [image_eq_zero_of_notMem_tsupport (fun hs => hne ⟨s, hs⟩)]⟩
        obtain ⟨Cη, _, hCη⟩ := hη_bd
        have hFη_int : Integrable (fun p : EuclideanSpace ℝ (Fin d) × ℝ => F p * η (e1L.symm p.2))
            ((volume.restrict Ω).prod (volume.restrict (Set.Ioo 0 ℓ))) :=
          (hF_int.bdd_mul (hη.1.continuous.comp (e1L.symm.continuous.comp continuous_snd)).aestronglyMeasurable
            (Eventually.of_forall fun p => hCη _)).congr (Eventually.of_forall fun p => mul_comm _ _)
        have hrew := hmp_res.integral_comp' (g := fun p => F p * η (e1L.symm p.2))
        have hprod0 : ∫ t in Set.Ioo 0 ℓ, z t * η (e1L.symm t) = 0 := by
          calc ∫ t in Set.Ioo 0 ℓ, z t * η (e1L.symm t)
              = ∫ t in Set.Ioo 0 ℓ, ∫ y in Ω, F (y, t) * η (e1L.symm t) :=
                setIntegral_congr_fun measurableSet_Ioo fun t _ => (integral_mul_const _ _).symm
            _ = ∫ p, F p * η (e1L.symm p.2) ∂((volume.restrict Ω).prod (volume.restrict (Set.Ioo 0 ℓ))) :=
                (MeasureTheory.integral_prod_symm _ hFη_int).symm
            _ = ∫ x in D, (v0 x * fderiv ℝ Φ x (EuclideanSpace.single i.castSucc 1) + g0 x * Φ x) := by
                rw [← hrew]; refine integral_congr_ae (Eventually.of_forall fun x => ?_)
                dsimp only; rw [hΦ_fd x]
                change F (e x) * η (e1L.symm (e x).2) = _
                dsimp only [F, Φ, vP, gP]; rw [e.symm_apply_apply]
                change (v0 x * dψ (projBase x) + g0 x * ψ (projBase x)) * η (e1L.symm (x (Fin.last d))) =
                  v0 x * (dψ (projBase x) * η (e1L.symm (x (Fin.last d)))) +
                  g0 x * (ψ (projBase x) * η (e1L.symm (x (Fin.last d))))
                ring
            _ = 0 := hD_eq
        calc ∫ s in I1, hz1_L2.toLp (fun s => z (e1 s)) s * η s
            = ∫ s in I1, z (e1 s) * η (e1L.symm (e1 s)) := by
              refine integral_congr_ae ?_
              filter_upwards [MemLp.coeFn_toLp hz1_L2] with s hs
              rw [hs]; congr 2; exact (e1L.symm_apply_apply s).symm
          _ = ∫ t in Set.Ioo 0 ℓ, z t * η (e1L.symm t) :=
              hmp1_res.integral_comp' (g := fun t => z t * η (e1L.symm t))
          _ = 0 := hprod0
      have hz_ae : z =ᵐ[volume.restrict (Set.Ioo 0 ℓ)] 0 := by
        have h1 : (fun s => z (e1 s)) =ᵐ[volume.restrict I1] 0 := by
          filter_upwards [MemLp.coeFn_toLp hz1_L2,
            hz1_zero ▸ Lp.coeFn_zero ℂ 2 (volume.restrict I1)] with s h1 h2
          exact h1.symm.trans h2
        have h2 := hmp1_res.symm.quasiMeasurePreserving.ae_eq_comp h1
        filter_upwards [h2] with t ht
        simpa using ht
      -- Multiply `z =ᵐ 0` by `cosFun ℓ r` and integrate over `(0, ℓ)` via Fubini.
      obtain ⟨Cc, _, hCc⟩ := (isCompact_Icc (a := 0) (b := ℓ)).exists_isMaxOn
        ⟨0, le_rfl, hℓ.le⟩ (continuous_cosFun ℓ r).norm.continuousOn
      have hFc_int : Integrable (fun p : EuclideanSpace ℝ (Fin d) × ℝ => (cosFun ℓ r p.2 : ℂ) * F p)
          ((volume.restrict Ω).prod (volume.restrict (Set.Ioo 0 ℓ))) :=
        hF_int.bdd_mul (Complex.continuous_ofReal.comp ((continuous_cosFun ℓ r).comp continuous_snd)).aestronglyMeasurable
          (by
            rw [Measure.prod_restrict]
            filter_upwards [ae_restrict_mem (hΩ_meas.prod measurableSet_Ioo)] with p hp
            simpa [Complex.norm_real] using hCc ⟨hp.2.1.le, hp.2.2.le⟩)
      have hsum0 : ∫ y in Ω, (v_cr y * dψ y + g_cr i y * ψ y) = 0 := by
        calc ∫ y in Ω, (v_cr y * dψ y + g_cr i y * ψ y)
            = ∫ y in Ω, ∫ t in Set.Ioo 0 ℓ, (cosFun ℓ r t : ℂ) * F (y, t) := by
              refine integral_congr_ae ?_
              filter_upwards [hvcr_ae, hgcr_ae i, hF_int.prod_right_ae,
                ((Lp.memLp v).comp_measurePreserving hmp_res.symm |>.ae_eq
                  (hmp_res.symm.quasiMeasurePreserving.ae_eq_comp hv0_ae) |>.integrable one_le_two).prod_right_ae,
                ((Lp.memLp (hv i.castSucc)).comp_measurePreserving hmp_res.symm |>.ae_eq
                  (hmp_res.symm.quasiMeasurePreserving.ae_eq_comp hg0_ae) |>.integrable one_le_two).prod_right_ae]
                with y hyv hyg _ hiv hig
              rw [hyv, hyg, ← integral_mul_const, ← integral_mul_const]
              have hcv_int : Integrable (fun t => (cosFun ℓ r t : ℂ) * vP (y, t) * dψ y)
                  (volume.restrict (Set.Ioo 0 ℓ)) :=
                (hiv.bdd_mul (Complex.continuous_ofReal.comp (continuous_cosFun ℓ r)).aestronglyMeasurable
                  (by
                    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
                    simpa [Complex.norm_real] using hCc ⟨ht.1.le, ht.2.le⟩)).mul_const _
              have hcg_int : Integrable (fun t => (cosFun ℓ r t : ℂ) * gP (y, t) * ψ y)
                  (volume.restrict (Set.Ioo 0 ℓ)) :=
                (hig.bdd_mul (Complex.continuous_ofReal.comp (continuous_cosFun ℓ r)).aestronglyMeasurable
                  (by
                    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
                    simpa [Complex.norm_real] using hCc ⟨ht.1.le, ht.2.le⟩)).mul_const _
              have hcv_eq : (∫ t in Set.Ioo 0 ℓ, (cosFun ℓ r t : ℂ) * v0 (e.symm (y, t)) * dψ y) =
                  ∫ t in Set.Ioo 0 ℓ, (cosFun ℓ r t : ℂ) * vP (y, t) * dψ y := rfl
              have hcg_eq : (∫ t in Set.Ioo 0 ℓ, (cosFun ℓ r t : ℂ) * g0 (e.symm (y, t)) * ψ y) =
                  ∫ t in Set.Ioo 0 ℓ, (cosFun ℓ r t : ℂ) * gP (y, t) * ψ y := rfl
              change (∫ t in Set.Ioo 0 ℓ, (cosFun ℓ r t : ℂ) * v0 (e.symm (y, t)) * dψ y) +
                  (∫ t in Set.Ioo 0 ℓ, (cosFun ℓ r t : ℂ) * g0 (e.symm (y, t)) * ψ y) = _
              rw [hcv_eq, hcg_eq, ← integral_add hcv_int hcg_int]
              refine integral_congr_ae (Eventually.of_forall fun t => ?_)
              dsimp only [F, vP, gP]; ring
          _ = ∫ p, (cosFun ℓ r p.2 : ℂ) * F p ∂((volume.restrict Ω).prod (volume.restrict (Set.Ioo 0 ℓ))) :=
              (MeasureTheory.integral_prod _ hFc_int).symm
          _ = ∫ t in Set.Ioo 0 ℓ, ∫ y in Ω, (cosFun ℓ r t : ℂ) * F (y, t) :=
              MeasureTheory.integral_prod_symm _ hFc_int
          _ = ∫ t in Set.Ioo 0 ℓ, (cosFun ℓ r t : ℂ) * z t :=
              setIntegral_congr_fun measurableSet_Ioo fun t _ => integral_const_mul _ _
          _ = 0 := by
              refine (integral_congr_ae ?_).trans (integral_zero _ _)
              filter_upwards [hz_ae] with t ht; simp [ht]
      have hIv : IntegrableOn (fun y => v_cr y * dψ y) Ω volume :=
        (Lp.memLp v_cr).integrable_mul
          ((hdψ_cont.memLp_of_hasCompactSupport hdψ_cs (p := 2)).mono_measure Measure.restrict_le_self)
      have hIg : IntegrableOn (fun y => g_cr i y * ψ y) Ω volume :=
        (Lp.memLp (g_cr i)).integrable_mul
          ((hψ.1.continuous.memLp_of_hasCompactSupport hψ.2.1 (p := 2)).mono_measure Measure.restrict_le_self)
      rw [integral_add hIv hIg] at hsum0
      exact eq_neg_of_add_eq_zero_left hsum0
    obtain ⟨v_ej, hvej_L2, hvej_ae, hvej_in⟩ := havgFirst (B.basis j) v
    obtain ⟨gd_ej, hgdej_L2, hgdej_ae, hgdej_in⟩ := havgFirst (B.basis j) (hv (Fin.last d))
    have hvej_weak : ∀ ψ : ℝ → ℂ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
        tsupport ψ ⊆ Set.Ioo 0 ℓ →
        ∫ t in Set.Ioo 0 ℓ, v_ej t * deriv ψ t = -∫ t in Set.Ioo 0 ℓ, gd_ej t * ψ t := by
      intro ψ hψ_cd hψ_cs hψ_sub
      haveI : IsFiniteMeasure (volume.restrict (Set.Ioo 0 ℓ)) := ⟨by simp [measure_Ioo_lt_top]⟩
      haveI : IsFiniteMeasure (volume.restrict Ω) := ⟨by simp [hbdd.measure_lt_top]⟩
      let v0 := (Lp.aestronglyMeasurable v).mk v
      let g0 := (Lp.aestronglyMeasurable (hv (Fin.last d))).mk (hv (Fin.last d))
      let vP : EuclideanSpace ℝ (Fin d) × ℝ → ℂ := fun p => v0 (e.symm p)
      let gP : EuclideanSpace ℝ (Fin d) × ℝ → ℂ := fun p => g0 (e.symm p)
      have hv0_ae : (v : EuclideanSpace ℝ (Fin (d + 1)) → ℂ) =ᵐ[volume.restrict D] v0 :=
        (Lp.aestronglyMeasurable v).ae_eq_mk
      have hg0_ae : (hv (Fin.last d) : EuclideanSpace ℝ (Fin (d + 1)) → ℂ) =ᵐ[volume.restrict D] g0 :=
        (Lp.aestronglyMeasurable (hv (Fin.last d))).ae_eq_mk
      have hvP_meas : Measurable vP := (Lp.aestronglyMeasurable v).stronglyMeasurable_mk.measurable.comp e.symm.measurable
      have hgP_meas : Measurable gP := (Lp.aestronglyMeasurable (hv (Fin.last d))).stronglyMeasurable_mk.measurable.comp e.symm.measurable
      have hvP_L2 : MemLp vP 2 ((volume.restrict Ω).prod (volume.restrict (Set.Ioo 0 ℓ))) :=
        ((Lp.memLp v).comp_measurePreserving hmp_res.symm).ae_eq
          (hmp_res.symm.quasiMeasurePreserving.ae_eq_comp hv0_ae)
      have hgP_L2 : MemLp gP 2 ((volume.restrict Ω).prod (volume.restrict (Set.Ioo 0 ℓ))) :=
        ((Lp.memLp (hv (Fin.last d))).comp_measurePreserving hmp_res.symm).ae_eq
          (hmp_res.symm.quasiMeasurePreserving.ae_eq_comp hg0_ae)
      have hdψ_cont : Continuous (deriv ψ) := hψ_cd.continuous_deriv (by simp)
      have hbd : ∀ (f : ℝ → ℂ), Continuous f → ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Set.Ioo 0 ℓ, ‖f t‖ ≤ C :=
        fun f hf => by
          obtain ⟨t0, _, ht0⟩ := (isCompact_Icc (a := 0) (b := ℓ)).exists_isMaxOn
            ⟨0, le_rfl, hℓ.le⟩ hf.norm.continuousOn
          exact ⟨‖f t0‖, norm_nonneg _, fun t ht => ht0 ⟨ht.1.le, ht.2.le⟩⟩
      obtain ⟨C1, _, hC1⟩ := hbd (deriv ψ) hdψ_cont
      obtain ⟨C2, _, hC2⟩ := hbd ψ hψ_cd.continuous
      let F : EuclideanSpace ℝ (Fin d) × ℝ → ℂ := fun p => vP p * deriv ψ p.2 + gP p * ψ p.2
      have hF_L2 : MemLp F 2 ((volume.restrict Ω).prod (volume.restrict (Set.Ioo 0 ℓ))) := by
        have h1 : MemLp (fun p : EuclideanSpace ℝ (Fin d) × ℝ => vP p * deriv ψ p.2) 2
            ((volume.restrict Ω).prod (volume.restrict (Set.Ioo 0 ℓ))) :=
          (hvP_L2.norm.const_mul C1).mono'
            (hvP_L2.aestronglyMeasurable.mul (hdψ_cont.comp continuous_snd).aestronglyMeasurable)
            (by
              rw [Measure.prod_restrict]
              filter_upwards [ae_restrict_mem (hΩ_meas.prod measurableSet_Ioo)] with p hp
              rw [norm_mul, mul_comm]; exact mul_le_mul_of_nonneg_right (hC1 p.2 hp.2) (norm_nonneg _))
        have h2 : MemLp (fun p : EuclideanSpace ℝ (Fin d) × ℝ => gP p * ψ p.2) 2
            ((volume.restrict Ω).prod (volume.restrict (Set.Ioo 0 ℓ))) :=
          (hgP_L2.norm.const_mul C2).mono'
            (hgP_L2.aestronglyMeasurable.mul (hψ_cd.continuous.comp continuous_snd).aestronglyMeasurable)
            (by
              rw [Measure.prod_restrict]
              filter_upwards [ae_restrict_mem (hΩ_meas.prod measurableSet_Ioo)] with p hp
              rw [norm_mul, mul_comm]; exact mul_le_mul_of_nonneg_right (hC2 p.2 hp.2) (norm_nonneg _))
        exact h1.add h2
      have hF_int : Integrable F ((volume.restrict Ω).prod (volume.restrict (Set.Ioo 0 ℓ))) :=
        hF_L2.integrable one_le_two
      let z : EuclideanSpace ℝ (Fin d) → ℂ := fun y => ∫ t in Set.Ioo 0 ℓ, F (y, t)
      have hz_meas : AEStronglyMeasurable z (volume.restrict Ω) :=
        hF_int.aestronglyMeasurable.integral_prod_right'
      have hz_L2 : MemLp z 2 (volume.restrict Ω) := by
        refine (memLp_two_iff_integrable_sq_norm hz_meas).mpr ?_
        have hdom : Integrable (fun y => ℓ * ∫ t in Set.Ioo 0 ℓ, ‖F (y, t)‖ ^ 2)
            (volume.restrict Ω) :=
          (hF_L2.norm.integrable_sq.integral_prod_left).const_mul ℓ
        refine hdom.mono' (hz_meas.norm.pow 2) ?_
        filter_upwards [hF_L2.norm.integrable_sq.prod_right_ae] with y hy_sq
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have hFy_L2 : MemLp (fun t => F (y, t)) 2 (volume.restrict (Set.Ioo 0 ℓ)) :=
          (memLp_two_iff_integrable_sq_norm
            (((hvP_meas.mul (hdψ_cont.measurable.comp measurable_snd)).add
              (hgP_meas.mul (hψ_cd.continuous.measurable.comp measurable_snd))).comp
              (measurable_const.prodMk measurable_id)).aestronglyMeasurable).mpr hy_sq
        have h1_mem : MemLp (fun _ : ℝ => (1 : ℂ)) 2 (volume.restrict (Set.Ioo 0 ℓ)) := memLp_const 1
        have hcs : ‖z y‖ ≤ ‖h1_mem.toLp _‖ * ‖hFy_L2.toLp _‖ := by
          have heq : z y = inner ℂ (h1_mem.toLp _) (hFy_L2.toLp _) := by
            rw [L2.inner_def]; refine integral_congr_ae ?_
            filter_upwards [MemLp.coeFn_toLp h1_mem, MemLp.coeFn_toLp hFy_L2] with t h1 h2
            rw [h1, h2]; simp
          rw [heq]; exact norm_inner_le_norm _ _
        have hsq1 : ‖h1_mem.toLp _‖ ^ 2 = ℓ := by
          rw [norm_toLp_complex_sq h1_mem]; simp [Measure.real_def, hℓ.le]
        have hsqF : ‖hFy_L2.toLp _‖ ^ 2 = ∫ t in Set.Ioo 0 ℓ, ‖F (y, t)‖ ^ 2 :=
          norm_toLp_complex_sq hFy_L2
        calc ‖z y‖ ^ 2 ≤ (‖h1_mem.toLp _‖ * ‖hFy_L2.toLp _‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) hcs 2
          _ = ℓ * ∫ t in Set.Ioo 0 ℓ, ‖F (y, t)‖ ^ 2 := by rw [mul_pow, hsq1, hsqF]
      have hz_zero : hz_L2.toLp z = 0 := by
        refine ae_eq_zero_of_integral_test_eq_zero hopen hbdd fun η hη => ?_
        let Φ : EuclideanSpace ℝ (Fin (d + 1)) → ℂ := fun x => η (projBase x) * ψ (x (Fin.last d))
        have hproj_cd : ContDiff ℝ (⊤ : ℕ∞) (projBase (d := d)) :=
          (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toContinuousLinearMap.contDiff.comp
            (contDiff_pi.mpr fun l => (EuclideanSpace.proj (𝕜 := ℝ) l.castSucc).contDiff)
        have hlast_cd : ContDiff ℝ (⊤ : ℕ∞) (fun x : EuclideanSpace ℝ (Fin (d + 1)) => x (Fin.last d)) :=
          (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last d)).contDiff
        have he_symm_cont : Continuous (e.symm : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin (d + 1))) := by
          change Continuous (fun p : EuclideanSpace ℝ (Fin d) × ℝ =>
            WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (fun k : Fin d => p.1 k) p.2))
          refine (WithLp.linearEquiv 2 ℝ (Fin (d + 1) → ℝ)).symm.toContinuousLinearMap.continuous.comp
            (continuous_pi fun l => ?_)
          by_cases hl : l = Fin.last d
          · subst hl; simpa using continuous_snd
          · let j : Fin d := l.castPred hl
            have heq : (fun p : EuclideanSpace ℝ (Fin d) × ℝ =>
                Fin.snoc (α := fun _ => ℝ) (fun k : Fin d => p.1 k) p.2 l) = fun p => p.1 j := by
              ext p; rw [← Fin.castSucc_castPred l hl, Fin.snoc_castSucc (α := fun _ => ℝ)]
            rw [heq]; exact (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp continuous_fst
        have hΦ_test : TestFunction D Φ := by
          refine ⟨(hη.1.comp hproj_cd).mul (hψ_cd.comp hlast_cd), ?_, ?_⟩
          · have hK : IsCompact ((fun p : EuclideanSpace ℝ (Fin d) × ℝ => e.symm p) ''
                (tsupport η ×ˢ tsupport ψ)) :=
              (hη.2.1.isCompact.prod hψ_cs.isCompact).image he_symm_cont
            refine HasCompactSupport.of_support_subset_isCompact hK fun x hx =>
              ⟨e x, ⟨subset_tsupport η (left_ne_zero_of_mul hx), subset_tsupport ψ (right_ne_zero_of_mul hx)⟩,
                e.symm_apply_apply x⟩
          · have hK : IsCompact ((fun p : EuclideanSpace ℝ (Fin d) × ℝ => e.symm p) ''
                (tsupport η ×ˢ tsupport ψ)) :=
              (hη.2.1.isCompact.prod hψ_cs.isCompact).image he_symm_cont
            have hsub_supp : Function.support Φ ⊆ (fun p : EuclideanSpace ℝ (Fin d) × ℝ => e.symm p) ''
                (tsupport η ×ˢ tsupport ψ) := fun x hx =>
              ⟨e x, ⟨subset_tsupport η (left_ne_zero_of_mul hx), subset_tsupport ψ (right_ne_zero_of_mul hx)⟩,
                e.symm_apply_apply x⟩
            refine (closure_minimal hsub_supp hK.isClosed).trans ?_
            rintro _ ⟨⟨y, t⟩, ⟨hy, ht⟩, rfl⟩
            change projBase (e.symm (y, t)) ∈ Ω ∧ (e.symm (y, t)).ofLp (Fin.last d) ∈ Set.Ioo 0 ℓ
            exact ⟨by
                have hp : projBase (e.symm (y, t)) = y := by
                  ext l; exact Fin.snoc_castSucc (α := fun _ => ℝ) t (fun k : Fin d => y k) l
                rw [hp]; exact hη.2.2 hy,
              by
                have hl : (e.symm (y, t)).ofLp (Fin.last d) = t :=
                  Fin.snoc_last (α := fun _ => ℝ) t (fun k : Fin d => y k)
                rw [hl]; exact hψ_sub ht⟩
        have hΦ_fd : ∀ x, fderiv ℝ Φ x (EuclideanSpace.single (Fin.last d) 1) =
            η (projBase x) * deriv ψ (x (Fin.last d)) := fun x => by
          have hd_e : HasDerivAt (fun s : ℝ => x + s • EuclideanSpace.single (Fin.last d) 1)
              (EuclideanSpace.single (Fin.last d) 1) 0 := by
            simpa using ((hasDerivAt_id (0 : ℝ)).smul_const _).const_add x
          have hcomp := (hΦ_test.1.differentiable (by simp)).differentiableAt.hasFDerivAt.comp_hasDerivAt 0 hd_e
          change HasDerivAt (fun s : ℝ => Φ (x + s • EuclideanSpace.single (Fin.last d) 1)) _ 0 at hcomp
          have heq : (fun s : ℝ => Φ (x + s • EuclideanSpace.single (Fin.last d) 1)) =
              fun s => η (projBase x) * ψ (x (Fin.last d) + s) := by
            ext s
            have hp : projBase (x + s • EuclideanSpace.single (Fin.last d) 1) = projBase x := by
              ext l; simp [projBase, Fin.castSucc_ne_last]
            simp [Φ, hp]
          have h1 : HasDerivAt (fun s : ℝ => η (projBase x) * ψ (x (Fin.last d) + s))
              (η (projBase x) * deriv ψ (x (Fin.last d))) 0 := by
            have hd_ψ : HasDerivAt ψ (deriv ψ (x (Fin.last d) + 0)) (x (Fin.last d) + 0) :=
              (hψ_cd.differentiable (by simp) (x (Fin.last d) + 0)).hasDerivAt
            have hd_in : HasDerivAt (fun s : ℝ => x (Fin.last d) + s) 1 0 :=
              (hasDerivAt_id (0 : ℝ)).const_add (x (Fin.last d))
            have hcomp' := hd_ψ.scomp 0 hd_in
            simpa [smul_eq_mul] using hcomp'.const_mul (η (projBase x))
          rw [heq] at hcomp
          simpa using hcomp.unique h1
        have hD_eq : ∫ x in D, (v0 x * fderiv ℝ Φ x (EuclideanSpace.single (Fin.last d) 1) +
            g0 x * Φ x) = 0 := by
          have h1 := hvg Φ hΦ_test (Fin.last d)
          have hL : ∫ x in D, v0 x * fderiv ℝ Φ x (EuclideanSpace.single (Fin.last d) 1) =
              ∫ x in D, v x * fderiv ℝ Φ x (EuclideanSpace.single (Fin.last d) 1) :=
            integral_congr_ae (hv0_ae.symm.mono fun x hx => by dsimp only; rw [hx])
          have hR : ∫ x in D, g0 x * Φ x = ∫ x in D, hv (Fin.last d) x * Φ x :=
            integral_congr_ae (hg0_ae.symm.mono fun x hx => by dsimp only; rw [hx])
          have hI1' : IntegrableOn (fun x => v0 x * fderiv ℝ Φ x (EuclideanSpace.single (Fin.last d) 1)) D volume := by
            have hd_mem : MemLp (fun x => fderiv ℝ Φ x (EuclideanSpace.single (Fin.last d) 1)) 2 (volume.restrict D) :=
              (((hΦ_test.1.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
                (HasCompactSupport.of_support_subset_isCompact hΦ_test.2.1.isCompact fun x hx => by
                  by_contra hnot
                  have heq : Φ =ᶠ[𝓝 x] 0 := by
                    filter_upwards [(isClosed_tsupport Φ).isOpen_compl.mem_nhds hnot] with y hy
                    exact image_eq_zero_of_notMem_tsupport hy
                  exact hx (by simp [(hasFDerivAt_const (0 : ℂ) _ |>.congr_of_eventuallyEq heq).fderiv]))
                (p := 2)).mono_measure Measure.restrict_le_self
            exact ((Lp.memLp v).integrable_mul hd_mem).congr (hv0_ae.mono fun x hx => by dsimp only [Pi.mul_apply]; rw [hx])
          have hI2' : IntegrableOn (fun x => g0 x * Φ x) D volume :=
            ((Lp.memLp (hv (Fin.last d))).integrable_mul
              ((hΦ_test.1.continuous.memLp_of_hasCompactSupport hΦ_test.2.1 (p := 2)).mono_measure
                Measure.restrict_le_self)).congr (hg0_ae.mono fun x hx => by dsimp only [Pi.mul_apply]; rw [hx])
          rw [integral_add hI1' hI2', hL, hR, h1, neg_add_cancel]
        have hη_bd : ∃ Cη : ℝ, ∀ y, ‖η y‖ ≤ Cη := by
          by_cases hne : (tsupport η).Nonempty
          · obtain ⟨y0, _, hy0⟩ := hη.2.1.isCompact.exists_isMaxOn hne hη.1.continuous.norm.continuousOn
            refine ⟨‖η y0‖, fun y => ?_⟩
            by_cases hm : y ∈ tsupport η
            · exact hy0 hm
            · rw [image_eq_zero_of_notMem_tsupport hm, norm_zero]; exact norm_nonneg _
          · exact ⟨0, fun y => by simp [image_eq_zero_of_notMem_tsupport (fun hy => hne ⟨y, hy⟩)]⟩
        obtain ⟨Cη, hCη⟩ := hη_bd
        have hFη_int : Integrable (fun p : EuclideanSpace ℝ (Fin d) × ℝ => F p * η p.1)
            ((volume.restrict Ω).prod (volume.restrict (Set.Ioo 0 ℓ))) :=
          (hF_int.bdd_mul (hη.1.continuous.comp continuous_fst).aestronglyMeasurable
            (Eventually.of_forall fun p => hCη p.1)).congr (Eventually.of_forall fun p => mul_comm _ _)
        have hrew := hmp_res.integral_comp' (g := fun p => F p * η p.1)
        calc ∫ y in Ω, hz_L2.toLp z y * η y
            = ∫ y in Ω, z y * η y := integral_congr_ae ((MemLp.coeFn_toLp hz_L2).mono fun y hy => by dsimp only; rw [hy])
          _ = ∫ y in Ω, ∫ t in Set.Ioo 0 ℓ, F (y, t) * η y :=
              integral_congr_ae (Eventually.of_forall fun y => (integral_mul_const _ _).symm)
          _ = ∫ p, F p * η p.1 ∂((volume.restrict Ω).prod (volume.restrict (Set.Ioo 0 ℓ))) :=
              (MeasureTheory.integral_prod _ hFη_int).symm
          _ = ∫ x in D, (v0 x * fderiv ℝ Φ x (EuclideanSpace.single (Fin.last d) 1) + g0 x * Φ x) := by
              rw [← hrew]; refine integral_congr_ae (Eventually.of_forall fun x => ?_)
              dsimp only; rw [hΦ_fd x]
              change F (e x) * η (projBase x) = _
              dsimp only [F, Φ, vP, gP]
              rw [e.symm_apply_apply]
              change (v0 x * deriv ψ (x (Fin.last d)) + g0 x * ψ (x (Fin.last d))) * η (projBase x) =
                v0 x * (η (projBase x) * deriv ψ (x (Fin.last d))) +
                g0 x * (η (projBase x) * ψ (x (Fin.last d)))
              ring
          _ = 0 := hD_eq
      have hz_ae : z =ᵐ[volume.restrict Ω] 0 := by
        filter_upwards [MemLp.coeFn_toLp hz_L2,
          hz_zero ▸ Lp.coeFn_zero ℂ 2 (volume.restrict Ω)] with y h1 h2
        exact h1.symm.trans h2
      -- Multiply `z =ᵐ 0` by `conj (B.basis j)` and integrate over `Ω` via Fubini.
      have hFb_int : Integrable (fun p : EuclideanSpace ℝ (Fin d) × ℝ => starRingEnd ℂ (B.basis j p.1) * F p)
          ((volume.restrict Ω).prod (volume.restrict (Set.Ioo 0 ℓ))) := by
        have hb1 : MemLp (fun p : EuclideanSpace ℝ (Fin d) × ℝ => B.basis j p.1) 2
            ((volume.restrict Ω).prod (volume.restrict (Set.Ioo 0 ℓ))) := (Lp.memLp (B.basis j)).comp_fst _
        refine (L2.integrable_inner (𝕜 := ℂ) (hb1.toLp _) (hF_L2.toLp _)).congr ?_
        filter_upwards [MemLp.coeFn_toLp hb1, MemLp.coeFn_toLp hF_L2] with p h1 h2
        rw [h1, h2]; simp [mul_comm]
      have hsum0 : ∫ t in Set.Ioo 0 ℓ, (v_ej t * deriv ψ t + gd_ej t * ψ t) = 0 := by
        calc ∫ t in Set.Ioo 0 ℓ, (v_ej t * deriv ψ t + gd_ej t * ψ t)
            = ∫ t in Set.Ioo 0 ℓ, ∫ y in Ω, starRingEnd ℂ (B.basis j y) * F (y, t) := by
              refine integral_congr_ae ?_
              have hb1 : MemLp (fun p : EuclideanSpace ℝ (Fin d) × ℝ => B.basis j p.1) 2
                  ((volume.restrict Ω).prod (volume.restrict (Set.Ioo 0 ℓ))) := (Lp.memLp (B.basis j)).comp_fst _
              have hvb : Integrable (fun p : EuclideanSpace ℝ (Fin d) × ℝ => starRingEnd ℂ (B.basis j p.1) * vP p)
                  ((volume.restrict Ω).prod (volume.restrict (Set.Ioo 0 ℓ))) := by
                refine (L2.integrable_inner (𝕜 := ℂ) (hb1.toLp _) (hvP_L2.toLp _)).congr ?_
                filter_upwards [MemLp.coeFn_toLp hb1, MemLp.coeFn_toLp hvP_L2] with p h1 h2
                rw [h1, h2]; simp [mul_comm]
              have hgb : Integrable (fun p : EuclideanSpace ℝ (Fin d) × ℝ => starRingEnd ℂ (B.basis j p.1) * gP p)
                  ((volume.restrict Ω).prod (volume.restrict (Set.Ioo 0 ℓ))) := by
                refine (L2.integrable_inner (𝕜 := ℂ) (hb1.toLp _) (hgP_L2.toLp _)).congr ?_
                filter_upwards [MemLp.coeFn_toLp hb1, MemLp.coeFn_toLp hgP_L2] with p h1 h2
                rw [h1, h2]; simp [mul_comm]
              filter_upwards [hvej_ae, hgdej_ae, hvb.prod_left_ae, hgb.prod_left_ae]
                with t hvt hgt hvi hgi
              rw [hvt, hgt, ← integral_mul_const, ← integral_mul_const]
              change (∫ y in Ω, starRingEnd ℂ (B.basis j y) * v0 (e.symm (y, t)) * deriv ψ t) +
                  (∫ y in Ω, starRingEnd ℂ (B.basis j y) * g0 (e.symm (y, t)) * ψ t) = _
              rw [← integral_add (hvi.mul_const _) (hgi.mul_const _)]
              refine integral_congr_ae (Eventually.of_forall fun y => ?_)
              dsimp only [F, vP, gP]; ring
          _ = ∫ p, starRingEnd ℂ (B.basis j p.1) * F p
                ∂((volume.restrict Ω).prod (volume.restrict (Set.Ioo 0 ℓ))) :=
              (MeasureTheory.integral_prod_symm _ hFb_int).symm
          _ = ∫ y in Ω, ∫ t in Set.Ioo 0 ℓ, starRingEnd ℂ (B.basis j y) * F (y, t) :=
              MeasureTheory.integral_prod _ hFb_int
          _ = ∫ y in Ω, starRingEnd ℂ (B.basis j y) * z y :=
              integral_congr_ae (Eventually.of_forall fun y => integral_const_mul _ _)
          _ = 0 := by
              refine (integral_congr_ae ?_).trans (integral_zero _ _)
              filter_upwards [hz_ae] with y hy; simp [hy]
      have hIv : Integrable (fun t => v_ej t * deriv ψ t) (volume.restrict (Set.Ioo 0 ℓ)) :=
        (hvej_L2.integrable one_le_two).bdd_mul hdψ_cont.aestronglyMeasurable
          (by
            filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
            exact hC1 t ht) |> fun h => by simpa [mul_comm] using h
      have hIg : Integrable (fun t => gd_ej t * ψ t) (volume.restrict (Set.Ioo 0 ℓ)) :=
        (hgdej_L2.integrable one_le_two).bdd_mul hψ_cd.continuous.aestronglyMeasurable
          (by
            filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
            exact hC2 t ht) |> fun h => by simpa [mul_comm] using h
      rw [integral_add hIv hIg] at hsum0
      exact eq_neg_of_add_eq_zero_left hsum0
    rw [Fin.sum_univ_castSucc]
    have hbase_sum : ∑ i : Fin d, inner ℂ (grad_w (j, r) i.castSucc) (hv i.castSucc) =
        (B.eig j : ℂ) * inner ℂ (w (j, r)) v := by
      have hterm : ∀ i : Fin d, inner ℂ (grad_w (j, r) i.castSucc) (hv i.castSucc) =
          inner ℂ (B.grad j i) (g_cr i) := fun i => by
        dsimp only [grad_w]; rw [Fin.lastCases_castSucc]
        exact (hgcr_in i (B.grad j i)).symm
      simp_rw [hterm]
      rw [B.weak_eq j v_cr g_cr hvcr_wg, hvcr_in (B.basis j)]
    have hlast_eq : inner ℂ (grad_w (j, r) (Fin.last d)) (hv (Fin.last d)) =
        (cosEig ℓ r : ℂ) * inner ℂ (w (j, r)) v := by
      have h1 : inner ℂ (grad_w (j, r) (Fin.last d)) (hv (Fin.last d)) =
          ∫ t in Set.Ioo 0 ℓ, (cosFunDeriv ℓ r t : ℂ) * gd_ej t := by
        dsimp only [grad_w]; rw [Fin.lastCases_last]
        exact (hgdej_in (cosFunDeriv ℓ r) (continuous_cosFunDeriv ℓ r)).symm
      have h2 : inner ℂ (w (j, r)) v = ∫ t in Set.Ioo 0 ℓ, (cosFun ℓ r t : ℂ) * v_ej t :=
        (hvej_in (cosFun ℓ r) (continuous_cosFun ℓ r)).symm
      rw [h1, h2]
      exact cosFun_weak_endpoint (r := r) hℓ hvej_L2 hgdej_L2 hvej_weak
    rw [hbase_sum, hlast_eq, ← add_mul]; push_cast [eig_p]; rfl
  have hbn_orth : Orthonormal ℂ (fun n : ℕ => PB (enum n)) := by
    rw [orthonormal_iff_ite]; intro i j
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte, inner_self_eq_norm_sq_to_K, PB.orthonormal.1 (enum i)]; norm_num
    · simp only [hij, ↓reduceIte]; exact PB.orthonormal.2 (fun h => hij (enum.injective h))
  have hbn_bot : (Submodule.span ℂ (Set.range (fun n : ℕ => PB (enum n))))ᗮ = ⊥ := by
    have hrange : Set.range (fun n : ℕ => PB (enum n)) = Set.range PB := by
      ext x; constructor
      · rintro ⟨n, rfl⟩; exact ⟨enum n, rfl⟩
      · rintro ⟨p, rfl⟩; exact ⟨enum.symm p, congr_arg PB (enum.apply_symm_apply p)⟩
    rw [hrange, Submodule.eq_bot_iff]; intro x hx
    have h0 : ∀ p, inner ℂ (PB p) x = 0 := fun p => hx (PB p) (Submodule.subset_span ⟨p, rfl⟩)
    exact PB.repr.injective (by
      ext p; rw [PB.repr_apply_apply, map_zero, lp.coeFn_zero, Pi.zero_apply, h0 p])
  let bn : HilbertBasis ℕ ℂ (L2 D) := HilbertBasis.mkOfOrthogonalEqBot hbn_orth hbn_bot
  let NB : NeumannEigenbasis D :=
    { basis := bn
      eig := fun n => eig_p (enum n)
      eig_nonneg := fun _ => add_nonneg (B.eig_nonneg _) (sq_nonneg _)
      eig_zero := heig0
      eig_mono := henum_mono
      grad := fun n => grad_w (enum n)
      isWeakGrad := fun n => by
        simpa [bn, PB, HilbertBasis.coe_mkOfOrthogonalEqBot] using hwg (enum n)
      weak_eq := fun n v hv hvg => by
        simpa [bn, PB, HilbertBasis.coe_mkOfOrthogonalEqBot] using hweak_D (enum n) v hv hvg
      finite_sublevel := fun t => (heig_fin t).preimage enum.injective.injOn }
  -- Lemma `lem:ceil`: `N_D(L) = ∑_{j : μ_j < L} ⌈(ℓ/π) √(L - μ_j)⌉ ≥ (ℓ/π) R_Ω(L)`.
  have hcount_eq : (neumannCount D (ENNReal.ofReal L) : ENNReal) =
      ∑' j : ℕ, (({r : ℕ | B.eig j + cosEig ℓ r < L}).encard : ENNReal) := by
    unfold neumannCount
    have hset_eq : {n : ℕ | neumannEigenvalue D n < ENNReal.ofReal L} =
        enum ⁻¹' {p : ℕ × ℕ | eig_p p < L} := by
      ext n; simp only [Set.mem_ofPred_eq, Set.mem_preimage, NB.neumannEigenvalue_eq n]
      exact ENNReal.ofReal_lt_ofReal_iff hL_pos
    rw [hset_eq, show enum ⁻¹' {p : ℕ × ℕ | eig_p p < L} = enum.symm '' {p : ℕ × ℕ | eig_p p < L} by
        ext n; simp, enum.symm.injective.encard_image]
    have hfin_p : ({p : ℕ × ℕ | eig_p p < L}).Finite := heig_fin L
    have henc_tsum : ∀ {α : Type} (s : Set α), s.Finite →
        (s.encard : ENNReal) = ∑' x : α, s.indicator (fun _ => (1 : ENNReal)) x := by
      intro α s hs
      rw [tsum_eq_sum (s := hs.toFinset) fun x hx =>
        Set.indicator_of_notMem (fun h => hx (hs.mem_toFinset.mpr h)) _]
      have h1 : ∑ x ∈ hs.toFinset, s.indicator (fun _ => (1 : ENNReal)) x = (hs.toFinset.card : ENNReal) := by
        rw [Finset.sum_congr rfl fun x hx => Set.indicator_of_mem (hs.mem_toFinset.mp hx) _,
          Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [h1, hs.encard_eq_coe_toFinset_card]; simp
    rw [henc_tsum {p : ℕ × ℕ | eig_p p < L} hfin_p, tsum_prod']
    refine tsum_congr fun j => ?_
    have hfin_j : ({r : ℕ | B.eig j + cosEig ℓ r < L}).Finite :=
      (hfin_p.image Prod.snd).subset fun r hr => ⟨(j, r), hr, rfl⟩
    rw [henc_tsum {r : ℕ | B.eig j + cosEig ℓ r < L} hfin_j]
    exact tsum_congr fun r => by simp [Set.indicator, eig_p]
  have hmean_eq : neumannRieszMean Ω L =
      ∑' j : ℕ, (ENNReal.ofReal L - ENNReal.ofReal (B.eig j)) ^ ((1 : ℝ) / 2) := by
    unfold neumannRieszMean; simp_rw [B.neumannEigenvalue_eq]
  rw [hcount_eq, hmean_eq, ← ENNReal.tsum_mul_left]
  refine ⟨⟨enum, NB, fun _ => rfl⟩, ENNReal.tsum_le_tsum fun j => ?_⟩
  by_cases hj : B.eig j < L
  · have hsub_pos : 0 < L - B.eig j := sub_pos.mpr hj
    set ρ : ℝ := ℓ * Real.sqrt (L - B.eig j) / Real.pi
    have hρ_pos : 0 < ρ := by positivity
    have hset_r : {r : ℕ | B.eig j + cosEig ℓ r < L} = (Finset.range (Nat.ceil ρ) : Set ℕ) := by
      ext r; simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_range, cosEig]
      constructor
      · intro hr
        have hlt : (Real.pi * (r : ℝ) / ℓ) ^ 2 < L - B.eig j := by linarith
        have h1 : Real.pi * (r : ℝ) / ℓ < Real.sqrt (L - B.eig j) :=
          (Real.lt_sqrt (by positivity)).mpr hlt
        have h2 : (r : ℝ) < ρ := (lt_div_iff₀ Real.pi_pos).mpr (by linarith [(div_lt_iff₀ hℓ).mp h1])
        exact Nat.lt_ceil.mpr h2
      · intro hr
        have h2 : (r : ℝ) < ρ := Nat.lt_ceil.mp hr
        have h1 : Real.pi * (r : ℝ) / ℓ < Real.sqrt (L - B.eig j) := by
          have := (lt_div_iff₀ Real.pi_pos).mp h2
          exact (div_lt_iff₀ hℓ).mpr (by linarith)
        have hsq := pow_lt_pow_left₀ h1 (by positivity) two_ne_zero
        rw [Real.sq_sqrt hsub_pos.le] at hsq; linarith
    rw [hset_r, Set.encard_coe_eq_coe_finsetCard, Finset.card_range,
      ← ENNReal.ofReal_sub _ (B.eig_nonneg j),
      ENNReal.ofReal_rpow_of_nonneg hsub_pos.le (by norm_num : (0 : ℝ) ≤ 1 / 2),
      ← ENNReal.ofReal_mul (by positivity),
      show (((Nat.ceil ρ : ℕ) : ℕ∞) : ENNReal) = ENNReal.ofReal (Nat.ceil ρ : ℝ) by simp]
    refine ENNReal.ofReal_le_ofReal ?_
    calc ℓ / Real.pi * (L - B.eig j) ^ ((1 : ℝ) / 2)
        = ρ := by rw [← Real.sqrt_eq_rpow]; dsimp [ρ]; ring
      _ ≤ (Nat.ceil ρ : ℝ) := Nat.le_ceil ρ
  · have hge : L ≤ B.eig j := le_of_not_gt hj
    rw [← ENNReal.ofReal_sub _ (B.eig_nonneg j), ENNReal.ofReal_of_nonpos (sub_nonpos.mpr hge)]
    simp

/-- Product eigenbasis of `D = Ω × (0, ℓ)` (Lemma `lem:product`), combined with
Lemma `lem:ceil`: for every `L > 0`, `N_D(L) ≥ (ℓ / π) R_Ω(L)`. -/
theorem cylinder_count_ge_riesz {d : ℕ} (hd : 1 ≤ d)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hne : Ω.Nonempty)
    (hL : IsBoundedLipschitzOpen d Ω) {ℓ : ℝ} (hℓ : 0 < ℓ) {L : ℝ} (hL_pos : 0 < L) :
    ENNReal.ofReal (ℓ / Real.pi) * neumannRieszMean Ω L ≤
      (neumannCount (cylinder d Ω ℓ) (ENNReal.ofReal L) : ENNReal) := by
  obtain ⟨B⟩ := exists_neumannEigenbasis hd hne hL
  exact (cylinder_count_ge_riesz_of_eigenbasis hd hL.1 hL.2.1 B hℓ hL_pos).2

end NeumannHalfOrder
