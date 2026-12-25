module

public import Mathlib.MeasureTheory.Integral.Prod
public import DirichletHalfOrder.Product
public import DirichletHalfOrder.IntervalH10

/-!
# Product Dirichlet eigenbasis (`lem:product`), counting (`lem:count`), and cubes (`lem:cube`)

This module proves:
* `tensorL2R d u v`: the tensor product `x ↦ u(x') * v(x_d)` in `L²(ℝ^{d+1})`, with
  `‖tensorL2R d u v‖ = ‖u‖ * ‖v‖`.
* `isH10_tensor`: if `(u, g) ∈ H¹₀(Ω)` and `(v, v') ∈ H¹₀(a, a + ℓ)`, then
  `(u ⊗ v, (g_0 ⊗ v, ..., g_{d-1} ⊗ v, u ⊗ v')) ∈ H¹₀(cylinderWithBase d Ω a ℓ)`.
* `product_dirichletEigenbasis`: builds `DirichletEigenbasis (cylinderWithBase d Ω a ℓ)`
  with eigenvalues `{B.eig j + sinEig ℓ m : j, m ∈ ℕ}` (`lem:product`).
* `dirichletCount_cylinder_le_riesz`: `N_{Ω × (a, a+ℓ)}(L) ≤ (ℓ / π) R_Ω(L)` (`lem:count`).
* `dirichletCount_openCube_eq`: `N_{(0, s)^n}(1) = #(posLatticeBall n (s / π))` (`lem:cube`).
-/

@[expose] public section

open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Real InnerProductSpace BigOperators Topology

namespace DirichletHalfOrder

/-! ### Tensor product `L²(ℝ^d) × L²(ℝ) → L²(ℝ^{d+1})` -/

/-- `L²` tensor product `(u, v) ↦ (x ↦ u(x') * v(x_d))` on `ℝ^{d+1}`. -/
lemma memLp_tensor_prod {d : ℕ} (u : L2R d) (v : L2R 1) :
    MemLp (fun x : EuclideanSpace ℝ (Fin (d + 1)) =>
      u (prodSplitMeasEquiv d x).1 * v (WithLp.toLp 2 fun _ : Fin 1 => (prodSplitMeasEquiv d x).2))
      2 (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))) := by
  let e1 := ((MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm).trans (MeasurableEquiv.funUnique (Fin 1) ℝ)
  have hmp1 := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1)).trans
    (volume_preserving_funUnique (Fin 1) ℝ)
  let v1 : ℝ → ℝ := fun t => v (WithLp.toLp 2 fun _ : Fin 1 => t)
  have hv1_mem : MemLp v1 2 (volume : Measure ℝ) := by
    have := (Lp.memLp v).comp_measurePreserving hmp1.symm
    exact this
  let F : EuclideanSpace ℝ (Fin d) × ℝ → ℝ := fun p => u p.1 * v1 p.2
  have hF_meas : AEStronglyMeasurable F (volume.prod volume) :=
    ((Lp.aestronglyMeasurable u).comp_fst).mul (hv1_mem.aestronglyMeasurable.comp_snd)
  have hF_fin : ∫⁻ p : EuclideanSpace ℝ (Fin d) × ℝ, ‖F p‖ₑ ^ (2 : ℝ) ∂(volume.prod volume) < ⊤ := by
    have hsplit : ∫⁻ p : EuclideanSpace ℝ (Fin d) × ℝ, ‖F p‖ₑ ^ (2 : ℝ) ∂(volume.prod volume) =
        (∫⁻ y : EuclideanSpace ℝ (Fin d), ‖u y‖ₑ ^ (2 : ℝ)) *
        (∫⁻ t : ℝ, ‖v1 t‖ₑ ^ (2 : ℝ)) := by
      have hprod : ∀ p : EuclideanSpace ℝ (Fin d) × ℝ,
          ‖F p‖ₑ ^ (2 : ℝ) = ‖u p.1‖ₑ ^ (2 : ℝ) * ‖v1 p.2‖ₑ ^ (2 : ℝ) := fun p => by
        simp [F, eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
      simp_rw [hprod]
      exact lintegral_prod_mul ((Lp.aestronglyMeasurable u).eNorm.pow_const 2)
        (hv1_mem.aestronglyMeasurable.eNorm.pow_const 2)
    rw [hsplit]
    have hu_lt : ∫⁻ y : EuclideanSpace ℝ (Fin d), ‖u y‖ₑ ^ (2 : ℝ) < ⊤ := by
      have h := Lp.eLpNorm_lt_top u
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top (Lp.aestronglyMeasurable u)] at h
      simp only [ENNReal.toReal_ofNat] at h
      exact ENNReal.rpow_lt_top_iff_of_pos (by norm_num : (0 : ℝ) < 1 / 2) |>.mp h
    have hv_lt : ∫⁻ t : ℝ, ‖v1 t‖ₑ ^ (2 : ℝ) < ⊤ := by
      have h := hv1_mem.eLpNorm_lt_top
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hv1_mem.aestronglyMeasurable] at h
      simp only [ENNReal.toReal_ofNat] at h
      exact ENNReal.rpow_lt_top_iff_of_pos (by norm_num : (0 : ℝ) < 1 / 2) |>.mp h
    exact ENNReal.mul_lt_top hu_lt hv_lt
  have hF_mem : MemLp F 2 (volume.prod volume) := by
    change eLpNorm F 2 (volume.prod volume) < ⊤
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hF_meas]
    simp only [ENNReal.toReal_ofNat]
    exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) hF_fin.ne
  exact hF_mem.comp_measurePreserving (measurePreserving_prodSplit d)

noncomputable def tensorL2R {d : ℕ} (u : L2R d) (v : L2R 1) : L2R (d + 1) :=
  (memLp_tensor_prod u v).toLp _

lemma tensorL2R_ae {d : ℕ} (u : L2R d) (v : L2R 1) :
    ∀ᵐ x ∂volume, (tensorL2R u v : _ → ℝ) x =
      u (prodSplitMeasEquiv d x).1 * v (WithLp.toLp 2 fun _ : Fin 1 => (prodSplitMeasEquiv d x).2) :=
  (memLp_tensor_prod u v).coeFn_toLp

lemma inner_tensorL2R {d : ℕ} (u₁ u₂ : L2R d) (v₁ v₂ : L2R 1) :
    ⟪tensorL2R u₁ v₁, tensorL2R u₂ v₂⟫_ℝ = ⟪u₁, u₂⟫_ℝ * ⟪v₁, v₂⟫_ℝ := by
  have hmp1 := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1)).trans
    (volume_preserving_funUnique (Fin 1) ℝ)
  let e1 := ((MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm).trans (MeasurableEquiv.funUnique (Fin 1) ℝ)
  have he1_symm : ∀ t : ℝ, e1.symm t = WithLp.toLp 2 fun _ : Fin 1 => t := fun t => by
    ext i; fin_cases i; rfl
  rw [L2.inner_def, L2.inner_def, L2.inner_def]
  have h1 : ∫ x : EuclideanSpace ℝ (Fin (d + 1)), inner ℝ (tensorL2R u₁ v₁ x) (tensorL2R u₂ v₂ x) =
      ∫ p : EuclideanSpace ℝ (Fin d) × ℝ,
        (u₁ p.1 * u₂ p.1) * (v₁ (e1.symm p.2) * v₂ (e1.symm p.2)) ∂(volume.prod volume) := by
    have hcongr : ∫ x, inner ℝ (tensorL2R u₁ v₁ x) (tensorL2R u₂ v₂ x) =
        ∫ x, (u₁ (prodSplitMeasEquiv d x).1 * u₂ (prodSplitMeasEquiv d x).1) *
          (v₁ (e1.symm (prodSplitMeasEquiv d x).2) * v₂ (e1.symm (prodSplitMeasEquiv d x).2)) := by
      refine integral_congr_ae ?_
      filter_upwards [tensorL2R_ae u₁ v₁, tensorL2R_ae u₂ v₂] with x hx1 hx2
      rw [hx1, hx2, he1_symm]; simp; ring
    rw [hcongr]
    exact (measurePreserving_prodSplit d).integral_comp'
      (g := fun p : EuclideanSpace ℝ (Fin d) × ℝ =>
        (u₁ p.1 * u₂ p.1) * (v₁ (e1.symm p.2) * v₂ (e1.symm p.2)))
  rw [h1, integral_prod_mul (f := fun y => u₁ y * u₂ y) (g := fun t => v₁ (e1.symm t) * v₂ (e1.symm t))]
  congr 1
  · exact integral_congr_ae (Eventually.of_forall fun y => by simp [mul_comm])
  · have h2 := hmp1.symm.integral_comp' (g := fun x : EuclideanSpace ℝ (Fin 1) => v₁ x * v₂ x)
    exact (integral_congr_ae (Eventually.of_forall fun t => rfl)).trans
      (h2.trans (integral_congr_ae (Eventually.of_forall fun x => by simp [mul_comm])))

lemma norm_tensorL2R {d : ℕ} (u : L2R d) (v : L2R 1) :
    ‖tensorL2R u v‖ = ‖u‖ * ‖v‖ := by
  have hsq : ‖tensorL2R u v‖ ^ 2 = (‖u‖ * ‖v‖) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_tensorL2R,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, mul_pow]
  nlinarith [norm_nonneg (tensorL2R u v), norm_nonneg u, norm_nonneg v,
    mul_nonneg (norm_nonneg u) (norm_nonneg v)]

lemma tensorL2R_add_left {d : ℕ} (u₁ u₂ : L2R d) (v : L2R 1) :
    tensorL2R (u₁ + u₂) v = tensorL2R u₁ v + tensorL2R u₂ v := by
  apply Lp.ext
  have hq := (measurePreserving_prodSplit d).quasiMeasurePreserving.ae
    (Measure.quasiMeasurePreserving_fst.ae (Lp.coeFn_add u₁ u₂))
  filter_upwards [tensorL2R_ae (u₁ + u₂) v, tensorL2R_ae u₁ v, tensorL2R_ae u₂ v,
    Lp.coeFn_add (tensorL2R u₁ v) (tensorL2R u₂ v), hq] with x h1 h2 h3 h4 h5
  rw [h1, h4, Pi.add_apply, h2, h3, h5, Pi.add_apply]; ring

lemma tensorL2R_sub_left {d : ℕ} (u₁ u₂ : L2R d) (v : L2R 1) :
    tensorL2R (u₁ - u₂) v = tensorL2R u₁ v - tensorL2R u₂ v := by
  apply Lp.ext
  have hq := (measurePreserving_prodSplit d).quasiMeasurePreserving.ae
    (Measure.quasiMeasurePreserving_fst.ae (Lp.coeFn_sub u₁ u₂))
  filter_upwards [tensorL2R_ae (u₁ - u₂) v, tensorL2R_ae u₁ v, tensorL2R_ae u₂ v,
    Lp.coeFn_sub (tensorL2R u₁ v) (tensorL2R u₂ v), hq] with x h1 h2 h3 h4 h5
  rw [h1, h4, Pi.sub_apply, h2, h3, h5, Pi.sub_apply]; ring

lemma tensorL2R_sub_right {d : ℕ} (u : L2R d) (v₁ v₂ : L2R 1) :
    tensorL2R u (v₁ - v₂) = tensorL2R u v₁ - tensorL2R u v₂ := by
  apply Lp.ext
  let e1 := ((MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm).trans (MeasurableEquiv.funUnique (Fin 1) ℝ)
  have hmp1 := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1)).trans
    (volume_preserving_funUnique (Fin 1) ℝ)
  have hq1 := hmp1.symm.quasiMeasurePreserving.ae (Lp.coeFn_sub v₁ v₂)
  have hq := (measurePreserving_prodSplit d).quasiMeasurePreserving.ae
    (Measure.quasiMeasurePreserving_snd.ae hq1)
  filter_upwards [tensorL2R_ae u (v₁ - v₂), tensorL2R_ae u v₁, tensorL2R_ae u v₂,
    Lp.coeFn_sub (tensorL2R u v₁) (tensorL2R u v₂), hq] with x h1 h2 h3 h4 h5
  rw [h1, h4, Pi.sub_apply, h2, h3]
  have h5' : (v₁ - v₂) (WithLp.toLp 2 fun _ : Fin 1 => (prodSplitMeasEquiv d x).2) =
      v₁ (WithLp.toLp 2 fun _ : Fin 1 => (prodSplitMeasEquiv d x).2) -
      v₂ (WithLp.toLp 2 fun _ : Fin 1 => (prodSplitMeasEquiv d x).2) := by
    have heq_pt : e1.symm (prodSplitMeasEquiv d x).2 =
        WithLp.toLp 2 fun _ : Fin 1 => (prodSplitMeasEquiv d x).2 := by
      ext i; fin_cases i; rfl
    change (v₁ - v₂) (e1.symm (prodSplitMeasEquiv d x).2) =
        v₁ (e1.symm (prodSplitMeasEquiv d x).2) - v₂ (e1.symm (prodSplitMeasEquiv d x).2) at h5
    rwa [heq_pt] at h5
  rw [h5']; ring

/-- **Tensor product lies in `H¹₀(Ω × I)` (`lem:product`).** -/
theorem isH10_tensor {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} {a ℓ : ℝ}
    {u : L2R d} {g : Fin d → L2R d} (hu : IsH10Pair Ω u g)
    {v : L2R 1} {gv : Fin 1 → L2R 1} (hv : IsH10Pair (intervalSet1D a ℓ) v gv) :
    IsH10Pair (cylinderWithBase d Ω a ℓ) (tensorL2R u v)
      (Fin.snoc (fun i : Fin d => tensorL2R (g i) v) (tensorL2R u (gv 0))) := by
  let O := cylinderWithBase d Ω a ℓ
  let tensH1 (p : H1Ambient d) (q : H1Ambient 1) : H1Ambient (d + 1) :=
    WithLp.toLp 2 (tensorL2R p.fst q.fst,
      WithLp.toLp 2 (Fin.snoc (fun i : Fin d => tensorL2R (p.snd i) q.fst)
        (tensorL2R p.fst (q.snd 0))))
  have htens_test : ∀ p ∈ testPairSet Ω, ∀ q ∈ testPairSet (intervalSet1D a ℓ),
      tensH1 p q ∈ testPairSet O := by
    rintro p ⟨φ, hφ, hpu, hpg⟩ q ⟨ψ, hψ, hqv, hqg⟩
    let Φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ := fun x =>
      φ (prodSplitMeasEquiv d x).1 * ψ (WithLp.toLp 2 fun _ : Fin 1 => (prodSplitMeasEquiv d x).2)
    have hp1_smooth : ContDiff ℝ (⊤ : ℕ∞) (fun x : EuclideanSpace ℝ (Fin (d + 1)) =>
        WithLp.toLp 2 (fun i : Fin d => x i.castSucc)) :=
      (EuclideanSpace.equiv (Fin d) ℝ).symm.contDiff.comp
        (contDiff_pi.mpr fun i => (EuclideanSpace.proj i.castSucc : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] ℝ).contDiff)
    have hp2_smooth : ContDiff ℝ (⊤ : ℕ∞) (fun x : EuclideanSpace ℝ (Fin (d + 1)) =>
        WithLp.toLp 2 (fun _ : Fin 1 => x (Fin.last d))) :=
      (EuclideanSpace.equiv (Fin 1) ℝ).symm.contDiff.comp
        (contDiff_pi.mpr fun _ => (EuclideanSpace.proj (Fin.last d) : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] ℝ).contDiff)
    have hΦ_eq : Φ = fun x =>
        φ (WithLp.toLp 2 (fun i : Fin d => x i.castSucc)) *
        ψ (WithLp.toLp 2 (fun _ : Fin 1 => x (Fin.last d))) := by
      ext x; simp [Φ, prodSplitMeasEquiv_apply]
    have hΦ_smooth : ContDiff ℝ (⊤ : ℕ∞) Φ := by
      rw [hΦ_eq]; exact (hφ.1.comp hp1_smooth).mul (hψ.1.comp hp2_smooth)
    have hΦ_ts : tsupport Φ ⊆ (prodSplitMeasEquiv d) ⁻¹' (tsupport φ ×ˢ
        ((fun t : ℝ => WithLp.toLp 2 fun _ : Fin 1 => t) ⁻¹' tsupport ψ)) := by
      refine closure_minimal (fun x hx => ?_)
        (((isClosed_tsupport φ).prod ((isClosed_tsupport ψ).preimage
          ((EuclideanSpace.equiv (Fin 1) ℝ).symm.continuous.comp (continuous_pi fun _ => continuous_id)))).preimage
          (by
            have : Continuous (prodSplitMeasEquiv d) := by
              rw [show (prodSplitMeasEquiv d : _ → _) = fun x =>
                (WithLp.toLp 2 (fun i : Fin d => x i.castSucc), x (Fin.last d)) from
                funext (prodSplitMeasEquiv_apply d)]
              exact hp1_smooth.continuous.prodMk (EuclideanSpace.proj (Fin.last d)).continuous
            exact this))
      have hne : φ (prodSplitMeasEquiv d x).1 ≠ 0 ∧
          ψ (WithLp.toLp 2 fun _ : Fin 1 => (prodSplitMeasEquiv d x).2) ≠ 0 := by
        constructor <;> intro h0 <;> exact hx (by simp [Φ, h0])
      exact ⟨subset_tsupport φ (Function.mem_support.mpr hne.1),
        subset_tsupport ψ (Function.mem_support.mpr hne.2)⟩
    have hΦ_sub : tsupport Φ ⊆ O := hΦ_ts.trans fun x ⟨hx1, hx2⟩ => by
      simp only [Set.mem_preimage] at hx1 hx2
      have h1 : (WithLp.toLp 2 fun i : Fin d => x.ofLp i.castSucc) ∈ tsupport φ := by
        simpa [prodSplitMeasEquiv_apply] using hx1
      have h2 : (WithLp.toLp 2 fun _ : Fin 1 => x.ofLp (Fin.last d)) ∈ tsupport ψ := by
        simpa [prodSplitMeasEquiv_apply] using hx2
      exact ⟨hφ.2.2 h1, hψ.2.2 h2⟩
    have hΦ_cs : HasCompactSupport Φ := by
      have hc1 : IsCompact (tsupport φ) := hφ.2.1.isCompact
      let e1 := (EuclideanSpace.equiv (Fin 1) ℝ).toHomeomorph.trans (Homeomorph.funUnique (Fin 1) ℝ)
      have hc2 : IsCompact ((fun t : ℝ => WithLp.toLp 2 fun _ : Fin 1 => t) ⁻¹' tsupport ψ) := by
        have heq : (fun t : ℝ => WithLp.toLp 2 fun _ : Fin 1 => t) ⁻¹' tsupport ψ =
            e1 '' tsupport ψ := by
          ext t; simp only [Set.mem_preimage, Set.mem_image]
          refine ⟨fun ht => ⟨WithLp.toLp 2 fun _ : Fin 1 => t, ht, rfl⟩,
            fun ⟨y, hy, hyt⟩ => ?_⟩
          have : (WithLp.toLp 2 fun _ : Fin 1 => t) = y := by
            ext i; fin_cases i; exact hyt.symm
          rwa [this]
        rw [heq]; exact hψ.2.1.isCompact.image e1.continuous
      let eSplit : EuclideanSpace ℝ (Fin (d + 1)) ≃ₜ EuclideanSpace ℝ (Fin d) × ℝ :=
        { toEquiv := (prodSplitMeasEquiv d).toEquiv
          continuous_toFun := by
            change Continuous (prodSplitMeasEquiv d)
            rw [show (prodSplitMeasEquiv d : _ → _) = fun x =>
              (WithLp.toLp 2 (fun i : Fin d => x i.castSucc), x (Fin.last d)) from
              funext (prodSplitMeasEquiv_apply d)]
            exact hp1_smooth.continuous.prodMk (EuclideanSpace.proj (Fin.last d)).continuous
          continuous_invFun := by
            change Continuous (prodSplitMeasEquiv d).symm
            have heq : ((prodSplitMeasEquiv d).symm : _ → _) = fun p =>
                (EuclideanSpace.equiv (Fin (d + 1)) ℝ).symm
                  (Fin.snoc (fun i : Fin d => p.1 i) p.2) := by
              ext p i; refine Fin.lastCases ?_ ?_ i
              · change ((prodSplitMeasEquiv d).symm p) (Fin.last d) = Fin.snoc (α := fun _ => ℝ) (fun i : Fin d => p.1 i) p.2 (Fin.last d)
                rw [Fin.snoc_last]; exact prodSplitMeasEquiv_symm_last d p.1 p.2
              · intro j
                change ((prodSplitMeasEquiv d).symm p) j.castSucc = Fin.snoc (α := fun _ => ℝ) (fun i : Fin d => p.1 i) p.2 j.castSucc
                rw [Fin.snoc_castSucc]; exact prodSplitMeasEquiv_symm_fst d p.1 p.2 j
            rw [heq]
            refine (EuclideanSpace.equiv (Fin (d + 1)) ℝ).symm.continuous.comp
              (continuous_pi fun i => Fin.lastCases ?_ ?_ i)
            · simpa [Fin.snoc_last] using continuous_snd
            · intro j
              simpa [Fin.snoc_castSucc] using
                (show Continuous (fun a : EuclideanSpace ℝ (Fin d) × ℝ => a.1.ofLp j) from
                  (EuclideanSpace.proj j).continuous.comp continuous_fst) }
      have hcomp := (hc1.prod hc2).image eSplit.symm.continuous
      have hpre_eq : eSplit.symm '' (tsupport φ ×ˢ
          ((fun t : ℝ => WithLp.toLp 2 fun _ : Fin 1 => t) ⁻¹' tsupport ψ)) =
          (prodSplitMeasEquiv d) ⁻¹' (tsupport φ ×ˢ
          ((fun t : ℝ => WithLp.toLp 2 fun _ : Fin 1 => t) ⁻¹' tsupport ψ)) := by
        ext x; simp only [Set.mem_image, Set.mem_preimage]
        exact ⟨fun ⟨p, hp, hpx⟩ => by
            have hinv : prodSplitMeasEquiv d (eSplit.symm p) = p := eSplit.apply_symm_apply p
            rw [← hpx]; change prodSplitMeasEquiv d (eSplit.symm p) ∈ _; rwa [hinv],
          fun hx => ⟨prodSplitMeasEquiv d x, hx, eSplit.symm_apply_apply x⟩⟩
      rw [hpre_eq] at hcomp
      exact HasCompactSupport.of_support_subset_isCompact hcomp ((subset_tsupport Φ).trans hΦ_ts)
    refine ⟨Φ, ⟨hΦ_smooth, hΦ_cs, hΦ_sub⟩, ?_, fun k => ?_⟩
    · have hq1 := (measurePreserving_prodSplit d).quasiMeasurePreserving.ae
        (Measure.quasiMeasurePreserving_fst.ae hpu)
      have hmp1 := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1)).trans
        (volume_preserving_funUnique (Fin 1) ℝ)
      have hq2 := (measurePreserving_prodSplit d).quasiMeasurePreserving.ae
        (Measure.quasiMeasurePreserving_snd.ae
          (hmp1.symm.quasiMeasurePreserving.ae hqv))
      filter_upwards [tensorL2R_ae p.fst q.fst, hq1, hq2] with x h1 h2 h3
      change (tensorL2R p.fst q.fst : _ → ℝ) x = Φ x
      rw [h1, h2]
      have h3' : q.fst (WithLp.toLp 2 fun _ : Fin 1 => (prodSplitMeasEquiv d x).2) =
          ψ (WithLp.toLp 2 fun _ : Fin 1 => (prodSplitMeasEquiv d x).2) := by
        convert h3 using 2 <;> (ext i; fin_cases i; rfl)
      rw [h3']
    · refine Fin.lastCases ?_ ?_ k
      · have hq1 := (measurePreserving_prodSplit d).quasiMeasurePreserving.ae
          (Measure.quasiMeasurePreserving_fst.ae hpu)
        have hmp1 := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1)).trans
          (volume_preserving_funUnique (Fin 1) ℝ)
        have hq2 := (measurePreserving_prodSplit d).quasiMeasurePreserving.ae
          (Measure.quasiMeasurePreserving_snd.ae
            (hmp1.symm.quasiMeasurePreserving.ae (hqg 0)))
        filter_upwards [tensorL2R_ae p.fst (q.snd 0), hq1, hq2] with x h1 h2 h3
        change ((Fin.snoc (α := fun _ => L2R (d + 1)) (fun i : Fin d => tensorL2R (p.snd i) q.fst)
          (tensorL2R p.fst (q.snd 0)) (Fin.last d)) : _ → ℝ) x =
          fderiv ℝ Φ x (EuclideanSpace.single (Fin.last d) 1)
        rw [Fin.snoc_last, h1, h2]
        have h3' : q.snd 0 (WithLp.toLp 2 fun _ : Fin 1 => (prodSplitMeasEquiv d x).2) =
            fderiv ℝ ψ (WithLp.toLp 2 fun _ : Fin 1 => (prodSplitMeasEquiv d x).2) (EuclideanSpace.single 0 1) := by
          have heq_pt : (((MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)).symm
              (prodSplitMeasEquiv d x).2) = WithLp.toLp 2 fun _ : Fin 1 => (prodSplitMeasEquiv d x).2 := by
            ext i; fin_cases i; rfl
          rwa [heq_pt] at h3
        rw [h3']
        let P1 : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
          (EuclideanSpace.equiv (Fin d) ℝ).symm.toContinuousLinearMap.comp
            (ContinuousLinearMap.pi fun i : Fin d => EuclideanSpace.proj i.castSucc)
        let P2 : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
          (EuclideanSpace.equiv (Fin 1) ℝ).symm.toContinuousLinearMap.comp
            (ContinuousLinearMap.pi fun _ : Fin 1 => EuclideanSpace.proj (Fin.last d))
        have hfd1 := (hφ.1.differentiable (by simp) (P1 x)).hasFDerivAt.comp x P1.hasFDerivAt
        have hfd2 := (hψ.1.differentiable (by simp) (P2 x)).hasFDerivAt.comp x P2.hasFDerivAt
        have hfd := hfd1.mul hfd2
        have hΦ' : Φ = (φ ∘ P1) * (ψ ∘ P2) := by ext y; simp [Φ, prodSplitMeasEquiv_apply, P1, P2]
        rw [hΦ', hfd.fderiv]
        have hP1e : P1 (EuclideanSpace.single (Fin.last d) 1) = 0 := by
          ext i; simp [P1, EuclideanSpace.single, Fin.castSucc_ne_last]
        have hP2e : P2 (EuclideanSpace.single (Fin.last d) 1) = EuclideanSpace.single 0 1 := by
          ext i; fin_cases i; simp [P2, EuclideanSpace.single]
        simp [hP1e, hP2e, P1, P2, prodSplitMeasEquiv_apply]
      · intro j
        have hq1 := (measurePreserving_prodSplit d).quasiMeasurePreserving.ae
          (Measure.quasiMeasurePreserving_fst.ae (hpg j))
        have hmp1 := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1)).trans
          (volume_preserving_funUnique (Fin 1) ℝ)
        have hq2 := (measurePreserving_prodSplit d).quasiMeasurePreserving.ae
          (Measure.quasiMeasurePreserving_snd.ae
            (hmp1.symm.quasiMeasurePreserving.ae hqv))
        filter_upwards [tensorL2R_ae (p.snd j) q.fst, hq1, hq2] with x h1 h2 h3
        change ((Fin.snoc (α := fun _ => L2R (d + 1)) (fun i : Fin d => tensorL2R (p.snd i) q.fst)
          (tensorL2R p.fst (q.snd 0)) j.castSucc) : _ → ℝ) x =
          fderiv ℝ Φ x (EuclideanSpace.single j.castSucc 1)
        rw [Fin.snoc_castSucc, h1, h2]
        have h3' : q.fst (WithLp.toLp 2 fun _ : Fin 1 => (prodSplitMeasEquiv d x).2) =
            ψ (WithLp.toLp 2 fun _ : Fin 1 => (prodSplitMeasEquiv d x).2) := by
          convert h3 using 2 <;> (ext i; fin_cases i; rfl)
        rw [h3']
        let P1 : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
          (EuclideanSpace.equiv (Fin d) ℝ).symm.toContinuousLinearMap.comp
            (ContinuousLinearMap.pi fun i : Fin d => EuclideanSpace.proj i.castSucc)
        let P2 : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
          (EuclideanSpace.equiv (Fin 1) ℝ).symm.toContinuousLinearMap.comp
            (ContinuousLinearMap.pi fun _ : Fin 1 => EuclideanSpace.proj (Fin.last d))
        have hfd1 := (hφ.1.differentiable (by simp) (P1 x)).hasFDerivAt.comp x P1.hasFDerivAt
        have hfd2 := (hψ.1.differentiable (by simp) (P2 x)).hasFDerivAt.comp x P2.hasFDerivAt
        have hfd := hfd1.mul hfd2
        have hΦ' : Φ = (φ ∘ P1) * (ψ ∘ P2) := by ext y; simp [Φ, prodSplitMeasEquiv_apply, P1, P2]
        rw [hΦ', hfd.fderiv]
        have hP1e : P1 (EuclideanSpace.single j.castSucc 1) = EuclideanSpace.single j 1 := by
          ext i; simp [P1, EuclideanSpace.single, Fin.castSucc_inj]
        have hP2e : P2 (EuclideanSpace.single j.castSucc 1) = 0 := by
          ext i; fin_cases i; simp [P2, EuclideanSpace.single, (Fin.castSucc_ne_last j).symm]
        simp [hP1e, hP2e, P1, P2, prodSplitMeasEquiv_apply, mul_comm]
  -- Bound `‖tensH1 p q‖ ≤ ‖p‖ * ‖q‖` and extend to closures via bilinear difference!
  have htens_norm : ∀ p q, ‖tensH1 p q‖ ≤ ‖p‖ * ‖q‖ := fun p q => by
    have hsq : ‖tensH1 p q‖ ^ 2 ≤ (‖p‖ * ‖q‖) ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_castSucc,
        mul_pow, WithLp.prod_norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2,
        WithLp.prod_norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
      change ‖tensorL2R p.fst q.fst‖ ^ 2 +
          (∑ i : Fin d, ‖Fin.snoc (α := fun _ => L2R (d + 1)) (fun i => tensorL2R (p.snd i) q.fst)
            (tensorL2R p.fst (q.snd 0)) i.castSucc‖ ^ 2 +
          ‖Fin.snoc (α := fun _ => L2R (d + 1)) (fun i => tensorL2R (p.snd i) q.fst)
            (tensorL2R p.fst (q.snd 0)) (Fin.last d)‖ ^ 2) ≤
        (‖p.fst‖ ^ 2 + ∑ i : Fin d, ‖p.snd i‖ ^ 2) * (‖q.fst‖ ^ 2 + ∑ i : Fin 1, ‖q.snd i‖ ^ 2)
      simp only [Fin.snoc_castSucc, Fin.snoc_last, norm_tensorL2R, mul_pow,
        Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, ← Finset.sum_mul]
      have hnn1 : 0 ≤ ∑ i : Fin d, ‖p.snd i‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      nlinarith [sq_nonneg ‖q.snd 0‖, sq_nonneg ‖p.fst‖, sq_nonneg ‖q.fst‖]
    nlinarith [norm_nonneg (tensH1 p q), norm_nonneg p, norm_nonneg q,
      mul_nonneg (norm_nonneg p) (norm_nonneg q)]
  let pt : H1Ambient d := WithLp.toLp 2 (u, WithLp.toLp 2 g)
  let qt : H1Ambient 1 := WithLp.toLp 2 (v, WithLp.toLp 2 gv)
  change tensH1 pt qt ∈ closure (testPairSet O)
  rw [Metric.mem_closure_iff]
  intro ε hε
  set δ : ℝ := min 1 (ε / (2 * (‖pt‖ + ‖qt‖ + 2)))
  have hδ_pos : 0 < δ := by positivity
  obtain ⟨p, hp_mem, hp_d⟩ := Metric.mem_closure_iff.mp hu δ hδ_pos
  obtain ⟨q, hq_mem, hq_d⟩ := Metric.mem_closure_iff.mp hv δ hδ_pos
  refine ⟨tensH1 p q, htens_test p hp_mem q hq_mem, ?_⟩
  have hd_sub : ∀ a₁ a₂ b₁ b₂,
      dist (tensH1 a₁ b₁) (tensH1 a₂ b₂) ≤ ‖a₁ - a₂‖ * ‖b₁‖ + ‖a₂‖ * ‖b₁ - b₂‖ := by
    intro a₁ a₂ b₁ b₂
    have h1 : tensH1 a₁ b₁ - tensH1 a₂ b₂ = tensH1 (a₁ - a₂) b₁ + tensH1 a₂ (b₁ - b₂) := by
      apply (WithLp.equiv 2 (L2R (d + 1) × _)).injective
      refine Prod.ext ?_ ?_
      · change tensorL2R a₁.fst b₁.fst - tensorL2R a₂.fst b₂.fst =
            tensorL2R (a₁.fst - a₂.fst) b₁.fst + tensorL2R a₂.fst (b₁.fst - b₂.fst)
        rw [tensorL2R_sub_left, tensorL2R_sub_right]; abel
      · apply (WithLp.equiv 2 (Fin (d + 1) → L2R (d + 1))).injective
        funext k; refine Fin.lastCases ?_ ?_ k
        · change (Fin.snoc (α := fun _ => L2R (d + 1)) _ _ (Fin.last d)) -
              (Fin.snoc (α := fun _ => L2R (d + 1)) _ _ (Fin.last d)) =
            (Fin.snoc (α := fun _ => L2R (d + 1)) _ _ (Fin.last d)) +
              (Fin.snoc (α := fun _ => L2R (d + 1)) _ _ (Fin.last d))
          simp only [Fin.snoc_last, show ∀ (x y : H1Ambient d), (x - y).fst = x.fst - y.fst from fun _ _ => rfl,
            show ∀ (x y : H1Ambient 1), (x - y).snd 0 = x.snd 0 - y.snd 0 from fun _ _ => rfl,
            tensorL2R_sub_left, tensorL2R_sub_right]; abel
        · intro i
          change (Fin.snoc (α := fun _ => L2R (d + 1)) _ _ i.castSucc) -
              (Fin.snoc (α := fun _ => L2R (d + 1)) _ _ i.castSucc) =
            (Fin.snoc (α := fun _ => L2R (d + 1)) _ _ i.castSucc) +
              (Fin.snoc (α := fun _ => L2R (d + 1)) _ _ i.castSucc)
          simp only [Fin.snoc_castSucc, show ∀ (x y : H1Ambient d), (x - y).snd i = x.snd i - y.snd i from fun _ _ => rfl,
            show ∀ (x y : H1Ambient 1), (x - y).fst = x.fst - y.fst from fun _ _ => rfl,
            tensorL2R_sub_left, tensorL2R_sub_right]; abel
    rw [dist_eq_norm, h1]
    exact (norm_add_le _ _).trans (add_le_add (htens_norm _ _) (htens_norm _ _))
  have hp_n : ‖pt - p‖ < δ := by simpa [dist_eq_norm] using hp_d
  have hq_n : ‖qt - q‖ < δ := by simpa [dist_eq_norm] using hq_d
  have hq_bd : ‖q‖ ≤ ‖qt‖ + 1 := by
    have := norm_sub_le qt (qt - q); rw [sub_sub_cancel] at this
    have h1 : δ ≤ 1 := min_le_left _ _
    linarith
  have hd_le : δ ≤ ε / (2 * (‖pt‖ + ‖qt‖ + 2)) := min_le_right _ _
  calc dist (tensH1 pt qt) (tensH1 p q)
      ≤ ‖pt - p‖ * ‖qt‖ + ‖p‖ * ‖qt - q‖ := hd_sub pt p qt q
    _ < δ * (‖qt‖ + 1) + (‖pt‖ + 1) * δ := by
        have hp_bd : ‖p‖ ≤ ‖pt‖ + 1 := by
          have := norm_add_le (p - pt) pt; rw [sub_add_cancel] at this
          rw [norm_sub_rev] at this; linarith [min_le_left (1 : ℝ) (ε / (2 * (‖pt‖ + ‖qt‖ + 2)))]
        nlinarith [norm_nonneg pt, norm_nonneg qt, norm_nonneg p, norm_nonneg (qt - q)]
    _ = δ * (‖pt‖ + ‖qt‖ + 2) := by ring
    _ ≤ (ε / (2 * (‖pt‖ + ‖qt‖ + 2))) * (‖pt‖ + ‖qt‖ + 2) :=
        mul_le_mul_of_nonneg_right hd_le (by positivity)
    _ = ε / 2 := by field_simp [(by positivity : ‖pt‖ + ‖qt‖ + 2 ≠ 0)]
    _ < ε := by linarith

private lemma real_inner_mul (a b : ℝ) : inner ℝ a b = a * b := by
  change b * a = a * b; ring

/-- **Weak eigenvalue equation for `tensorL2R u_j v_m` on `cylinderWithBase d Ω a ℓ` (`lem:product`).** -/
theorem product_weak_eq {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} {a ℓ : ℝ}
    (hΩ : IsOpen Ω) (hℓ : 0 < ℓ) (B : DirichletEigenbasis Ω)
    (j m : ℕ) {v gv : L2R 1}
    (hv_mem : IsH10Pair (intervalSet1D a ℓ) v (fun _ => gv))
    (hv_ae : ∀ᵐ x ∂volume, v x = if x 0 ∈ Set.Ioo a (a + ℓ) then sinFun ℓ m (x 0 - a) else 0)
    (hgv_ae : ∀ᵐ x ∂volume, gv x = if x 0 ∈ Set.Ioo a (a + ℓ) then sinFunDeriv ℓ m (x 0 - a) else 0)
    {w : L2R (d + 1)} {gw : Fin (d + 1) → L2R (d + 1)}
    (hw : IsH10Pair (cylinderWithBase d Ω a ℓ) w gw) :
    ∑ k : Fin (d + 1),
      ⟪Fin.snoc (α := fun _ => L2R (d + 1)) (fun i : Fin d => tensorL2R (B.grad j i) v)
        (tensorL2R (B.extU j) gv) k, gw k⟫_ℝ =
    (B.eig j + sinEig ℓ m) * ⟪tensorL2R (B.extU j) v, w⟫_ℝ := by
  let O := cylinderWithBase d Ω a ℓ
  let gW : Fin (d + 1) → L2R (d + 1) :=
    Fin.snoc (fun i : Fin d => tensorL2R (B.grad j i) v) (tensorL2R (B.extU j) gv)
  let uW : L2R (d + 1) := tensorL2R (B.extU j) v
  let fstCLM : H1Ambient (d + 1) →L[ℝ] L2R (d + 1) :=
    LinearMap.mkContinuous
      { toFun := fun p => p.fst, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      1 (fun p => by
        change ‖p.fst‖ ≤ 1 * ‖p‖; rw [one_mul]
        have hsq : ‖p‖ ^ 2 = ‖p.fst‖ ^ 2 + ‖p.snd‖ ^ 2 := WithLp.prod_norm_sq_eq_of_L2 p
        nlinarith [norm_nonneg p.fst, norm_nonneg p, sq_nonneg ‖p.snd‖])
  let sndCLM (k : Fin (d + 1)) : H1Ambient (d + 1) →L[ℝ] L2R (d + 1) :=
    LinearMap.mkContinuous
      { toFun := fun p => p.snd k, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      1 (fun p => by
        change ‖p.snd k‖ ≤ 1 * ‖p‖; rw [one_mul]
        have hsq : ‖p‖ ^ 2 = ‖p.fst‖ ^ 2 + ‖p.snd‖ ^ 2 := WithLp.prod_norm_sq_eq_of_L2 p
        have h2 : ‖p.snd k‖ ^ 2 ≤ ‖p.snd‖ ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2]
          exact Finset.single_le_sum (f := fun i => ‖p.snd i‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ k)
        nlinarith [norm_nonneg (p.snd k), norm_nonneg p, sq_nonneg ‖p.fst‖])
  let Lmap : H1Ambient (d + 1) →L[ℝ] ℝ :=
    ∑ k : Fin (d + 1), (innerSL ℝ (gW k)).comp (sndCLM k)
  let Rmap : H1Ambient (d + 1) →L[ℝ] ℝ :=
    (B.eig j + sinEig ℓ m) • ((innerSL ℝ uW).comp fstCLM)
  have hLmap : ∀ p : H1Ambient (d + 1), Lmap p = ∑ k : Fin (d + 1), ⟪gW k, p.snd k⟫_ℝ := fun p => by
    simp only [Lmap, sum_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply]; rfl
  have hRmap : ∀ p : H1Ambient (d + 1), Rmap p = (B.eig j + sinEig ℓ m) * ⟪uW, p.fst⟫_ℝ := fun p => by
    simp only [Rmap, smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply, smul_eq_mul]; rfl
  have hclosed : IsClosed {p : H1Ambient (d + 1) | Lmap p = Rmap p} :=
    isClosed_eq Lmap.continuous Rmap.continuous
  have hsub_test : testPairSet O ⊆ {p : H1Ambient (d + 1) | Lmap p = Rmap p} := by
    rintro p ⟨Φ, hΦ, hp_u, hp_g⟩
    change Lmap p = Rmap p
    rw [hLmap p, hRmap p]
    let eSplit := prodSplitMeasEquiv d
    let Φ_sec_x (t : ℝ) : EuclideanSpace ℝ (Fin d) → ℝ := fun y => Φ (eSplit.symm (y, t))
    let Φ_sec_t (y : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin 1) → ℝ :=
      fun s => Φ (eSplit.symm (y, s 0))
    have hsec_x_test : ∀ t : ℝ, TestFunction Ω (Φ_sec_x t) := fun t => by
      have hs : ContDiff ℝ (⊤ : ℕ∞) (fun y : EuclideanSpace ℝ (Fin d) => eSplit.symm (y, t)) := by
        have heq : (fun y : EuclideanSpace ℝ (Fin d) => eSplit.symm (y, t)) =
            fun y => (EuclideanSpace.equiv (Fin (d + 1)) ℝ).symm
              (Fin.snoc (fun i : Fin d => y i) t) := by
          ext y k; refine Fin.lastCases ?_ ?_ k
          · simp [eSplit, prodSplitMeasEquiv_symm_last]
          · intro i; simp [eSplit, prodSplitMeasEquiv_symm_fst]
        rw [heq]
        exact (EuclideanSpace.equiv (Fin (d + 1)) ℝ).symm.contDiff.comp
          (contDiff_pi.mpr fun k => Fin.lastCases (by simpa using contDiff_const)
            (fun i => by simpa using (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).contDiff) k)
      have hts : tsupport (Φ_sec_x t) ⊆ (fun y => eSplit.symm (y, t)) ⁻¹' tsupport Φ :=
        closure_minimal (fun y hy => subset_tsupport Φ (Function.mem_support.mpr hy))
          ((isClosed_tsupport Φ).preimage hs.continuous)
      refine ⟨hΦ.1.comp hs, ?_, hts.trans fun y hy => ?_⟩
      · have hc : IsCompact (Prod.fst '' (eSplit '' tsupport Φ)) :=
          ((hΦ.2.1.isCompact.image (by
            have : Continuous eSplit := by
              rw [show (eSplit : _ → _) = fun x =>
                (WithLp.toLp 2 (fun i : Fin d => x i.castSucc), x (Fin.last d)) from
                funext (prodSplitMeasEquiv_apply d)]
              exact ((EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.comp
                (continuous_pi fun i => (EuclideanSpace.proj i.castSucc).continuous)).prodMk
                (EuclideanSpace.proj (Fin.last d)).continuous
            exact this)).image continuous_fst)
        refine HasCompactSupport.of_support_subset_isCompact hc fun y hy => ?_
        have hmem : eSplit.symm (y, t) ∈ tsupport Φ :=
          subset_tsupport Φ (Function.mem_support.mpr hy)
        exact ⟨(y, t), ⟨eSplit.symm (y, t), hmem, eSplit.apply_symm_apply (y, t)⟩, rfl⟩
      · have h := (hΦ.2.2 hy).1
        have heq_y : (WithLp.toLp 2 fun i : Fin d => (eSplit.symm (y, t)) i.castSucc) = y := by
          ext i; exact prodSplitMeasEquiv_symm_fst d y t i
        rwa [heq_y] at h
    have hsec_t_test : ∀ y : EuclideanSpace ℝ (Fin d), TestFunction (intervalSet1D a ℓ) (Φ_sec_t y) :=
      fun y => by
      have hs : ContDiff ℝ (⊤ : ℕ∞) (fun s : EuclideanSpace ℝ (Fin 1) => eSplit.symm (y, s 0)) := by
        have heq : (fun s : EuclideanSpace ℝ (Fin 1) => eSplit.symm (y, s 0)) =
            fun s => (EuclideanSpace.equiv (Fin (d + 1)) ℝ).symm
              (Fin.snoc (fun i : Fin d => y i) (s 0)) := by
          ext s k; refine Fin.lastCases ?_ ?_ k
          · simp [eSplit, prodSplitMeasEquiv_symm_last]
          · intro i; simp [eSplit, prodSplitMeasEquiv_symm_fst]
        rw [heq]
        exact (EuclideanSpace.equiv (Fin (d + 1)) ℝ).symm.contDiff.comp
          (contDiff_pi.mpr fun k => Fin.lastCases
            (by simpa using (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).contDiff)
            (fun i => by simpa using contDiff_const) k)
      have hts : tsupport (Φ_sec_t y) ⊆ (fun s => eSplit.symm (y, s 0)) ⁻¹' tsupport Φ :=
        closure_minimal (fun s hs' => subset_tsupport Φ (Function.mem_support.mpr hs'))
          ((isClosed_tsupport Φ).preimage hs.continuous)
      refine ⟨hΦ.1.comp hs, ?_, hts.trans fun s hs' => ?_⟩
      · let mk1 : ℝ → EuclideanSpace ℝ (Fin 1) := fun t => WithLp.toLp 2 fun _ : Fin 1 => t
        have hmk1_c : Continuous mk1 :=
          (EuclideanSpace.equiv (Fin 1) ℝ).symm.continuous.comp (continuous_pi fun _ => continuous_id)
        have hc : IsCompact ((mk1 ∘ Prod.snd) '' (eSplit '' tsupport Φ)) :=
          ((hΦ.2.1.isCompact.image (by
            have : Continuous eSplit := by
              rw [show (eSplit : _ → _) = fun x =>
                (WithLp.toLp 2 (fun i : Fin d => x i.castSucc), x (Fin.last d)) from
                funext (prodSplitMeasEquiv_apply d)]
              exact ((EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.comp
                (continuous_pi fun i => (EuclideanSpace.proj i.castSucc).continuous)).prodMk
                (EuclideanSpace.proj (Fin.last d)).continuous
            exact this)).image (hmk1_c.comp continuous_snd))
        refine HasCompactSupport.of_support_subset_isCompact hc fun s hs' => ?_
        have hmem : eSplit.symm (y, s 0) ∈ tsupport Φ :=
          subset_tsupport Φ (Function.mem_support.mpr hs')
        refine ⟨(y, s 0), ⟨eSplit.symm (y, s 0), hmem, eSplit.apply_symm_apply (y, s 0)⟩, ?_⟩
        ext i; fin_cases i; rfl
      · have h := (hΦ.2.2 hs').2
        have heq_t : (eSplit.symm (y, s 0)) (Fin.last d) = s 0 :=
          prodSplitMeasEquiv_symm_last d y (s 0)
        change s 0 ∈ Set.Ioo a (a + ℓ)
        rwa [heq_t] at h
    -- Apply Fubini + weak equation in `x'` and in `t`!
    have hgrad_x_eq : ∀ (i : Fin d) (y : EuclideanSpace ℝ (Fin d)) (t : ℝ),
        fderiv ℝ (Φ_sec_x t) y (EuclideanSpace.single i 1) =
        fderiv ℝ Φ (eSplit.symm (y, t)) (EuclideanSpace.single i.castSucc 1) := fun i y t => by
      have haff : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) => eSplit.symm (z, t))
          ((EuclideanSpace.equiv (Fin (d + 1)) ℝ).symm.toContinuousLinearMap.comp
            (ContinuousLinearMap.pi fun k : Fin (d + 1) =>
              Fin.lastCases 0 (fun r : Fin d => EuclideanSpace.proj r) k)) y := by
        have heq : (fun z : EuclideanSpace ℝ (Fin d) => eSplit.symm (z, t)) =
            (fun z => (EuclideanSpace.equiv (Fin (d + 1)) ℝ).symm
              (Fin.snoc (fun r : Fin d => z r) 0) + eSplit.symm (0, t)) := by
          ext z k; refine Fin.lastCases ?_ ?_ k
          · simp [eSplit, prodSplitMeasEquiv_symm_last]
          · intro r; simp [eSplit, prodSplitMeasEquiv_symm_fst]
        rw [heq]
        have hlin : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) =>
            (EuclideanSpace.equiv (Fin (d + 1)) ℝ).symm (Fin.snoc (fun r : Fin d => z r) 0))
            ((EuclideanSpace.equiv (Fin (d + 1)) ℝ).symm.toContinuousLinearMap.comp
              (ContinuousLinearMap.pi fun k : Fin (d + 1) =>
                Fin.lastCases 0 (fun r : Fin d => EuclideanSpace.proj r) k)) y := by
          let L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin (d + 1)) :=
            (EuclideanSpace.equiv (Fin (d + 1)) ℝ).symm.toContinuousLinearMap.comp
              (ContinuousLinearMap.pi fun k : Fin (d + 1) =>
                Fin.lastCases 0 (fun r : Fin d => EuclideanSpace.proj r) k)
          refine L.hasFDerivAt.congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
          ext k; refine Fin.lastCases ?_ ?_ k
          · simp [L]
          · intro r; simp [L]
        simpa using hlin.add_const (eSplit.symm (0, t))
      have hfd := (hΦ.1.differentiable (by simp) _).hasFDerivAt.comp y haff
      rw [show Φ_sec_x t = Φ ∘ fun z => eSplit.symm (z, t) from rfl, hfd.fderiv,
        ContinuousLinearMap.comp_apply]
      congr 1
      apply (EuclideanSpace.equiv (Fin (d + 1)) ℝ).injective; funext k
      refine Fin.lastCases ?_ ?_ k
      · simp [EuclideanSpace.single, Fin.castSucc_ne_last]
      · intro r; simp [EuclideanSpace.single, Fin.castSucc_inj]
    have hgrad_t_eq : ∀ (y : EuclideanSpace ℝ (Fin d)) (s : EuclideanSpace ℝ (Fin 1)),
        fderiv ℝ (Φ_sec_t y) s (EuclideanSpace.single 0 1) =
        fderiv ℝ Φ (eSplit.symm (y, s 0)) (EuclideanSpace.single (Fin.last d) 1) := fun y s => by
      have haff : HasFDerivAt (fun r : EuclideanSpace ℝ (Fin 1) => eSplit.symm (y, r 0))
          ((EuclideanSpace.equiv (Fin (d + 1)) ℝ).symm.toContinuousLinearMap.comp
            (ContinuousLinearMap.pi fun k : Fin (d + 1) =>
              Fin.lastCases (EuclideanSpace.proj (0 : Fin 1)) (fun _ => 0) k)) s := by
        have heq : (fun r : EuclideanSpace ℝ (Fin 1) => eSplit.symm (y, r 0)) =
            (fun r => (EuclideanSpace.equiv (Fin (d + 1)) ℝ).symm
              (Fin.snoc (fun _ : Fin d => 0) (r 0)) + eSplit.symm (y, 0)) := by
          ext r k; refine Fin.lastCases ?_ ?_ k
          · simp [eSplit, prodSplitMeasEquiv_symm_last]
          · intro i; simp [eSplit, prodSplitMeasEquiv_symm_fst]
        rw [heq]
        have hlin : HasFDerivAt (fun r : EuclideanSpace ℝ (Fin 1) =>
            (EuclideanSpace.equiv (Fin (d + 1)) ℝ).symm (Fin.snoc (fun _ : Fin d => 0) (r 0)))
            ((EuclideanSpace.equiv (Fin (d + 1)) ℝ).symm.toContinuousLinearMap.comp
              (ContinuousLinearMap.pi fun k : Fin (d + 1) =>
                Fin.lastCases (EuclideanSpace.proj (0 : Fin 1)) (fun _ => 0) k)) s := by
          let L : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin (d + 1)) :=
            (EuclideanSpace.equiv (Fin (d + 1)) ℝ).symm.toContinuousLinearMap.comp
              (ContinuousLinearMap.pi fun k : Fin (d + 1) =>
                Fin.lastCases (EuclideanSpace.proj (0 : Fin 1)) (fun _ => 0) k)
          refine L.hasFDerivAt.congr_of_eventuallyEq (Eventually.of_forall fun r => ?_)
          ext k; refine Fin.lastCases ?_ ?_ k
          · simp [L]
          · intro i; simp [L]
        simpa using hlin.add_const (eSplit.symm (y, 0))
      have hfd := (hΦ.1.differentiable (by simp) _).hasFDerivAt.comp s haff
      rw [show Φ_sec_t y = Φ ∘ fun r => eSplit.symm (y, r 0) from rfl, hfd.fderiv,
        ContinuousLinearMap.comp_apply]
      congr 1
      apply (EuclideanSpace.equiv (Fin (d + 1)) ℝ).injective; funext k
      refine Fin.lastCases ?_ ?_ k
      · simp [EuclideanSpace.single]
      · intro i; simp [EuclideanSpace.single]
    let v1 (t : ℝ) : ℝ := v (WithLp.toLp 2 fun _ : Fin 1 => t)
    let gv1 (t : ℝ) : ℝ := gv (WithLp.toLp 2 fun _ : Fin 1 => t)
    have hRHS_ae : ∀ᵐ x ∂volume,
        inner ℝ (uW x) (p.fst x) =
          B.extU j (prodSplitMeasEquiv d x).1 * v1 (prodSplitMeasEquiv d x).2 *
            Φ ((prodSplitMeasEquiv d).symm (prodSplitMeasEquiv d x)) := by
      filter_upwards [tensorL2R_ae (B.extU j) v, hp_u] with x hx1 hx2
      rw [(prodSplitMeasEquiv d).symm_apply_apply]
      dsimp only [uW, v1]
      rw [real_inner_mul, hx1, hx2]
    have hRHS_int_prod : Integrable (fun q : EuclideanSpace ℝ (Fin d) × ℝ =>
        B.extU j q.1 * v1 q.2 * Φ (eSplit.symm q)) (volume.prod volume) := by
      have h1_int : Integrable (fun x =>
          B.extU j (prodSplitMeasEquiv d x).1 * v1 (prodSplitMeasEquiv d x).2 *
            Φ ((prodSplitMeasEquiv d).symm (prodSplitMeasEquiv d x))) volume :=
        (L2.integrable_inner uW p.fst).congr hRHS_ae
      exact (measurePreserving_prodSplit d).integrable_comp_emb (prodSplitMeasEquiv d).measurableEmbedding |>.mp h1_int
    have hRHS_fub : ⟪uW, p.fst⟫_ℝ =
        ∫ y : EuclideanSpace ℝ (Fin d), ∫ t : ℝ, B.extU j y * v1 t * Φ (eSplit.symm (y, t)) := by
      rw [L2.inner_def, integral_congr_ae hRHS_ae, (measurePreserving_prodSplit d).integral_comp'
        (g := fun q : EuclideanSpace ℝ (Fin d) × ℝ => B.extU j q.1 * v1 q.2 * Φ (eSplit.symm q))]
      exact integral_prod _ hRHS_int_prod
    have hpart_x : ∑ i : Fin d, ⟪gW i.castSucc, p.snd i.castSucc⟫_ℝ =
        B.eig j * ⟪uW, p.fst⟫_ℝ := by
      have hterm_ae : ∀ i : Fin d, ∀ᵐ x ∂volume,
          inner ℝ (gW i.castSucc x) (p.snd i.castSucc x) =
            B.grad j i (prodSplitMeasEquiv d x).1 * v1 (prodSplitMeasEquiv d x).2 *
              fderiv ℝ Φ ((prodSplitMeasEquiv d).symm (prodSplitMeasEquiv d x)) (EuclideanSpace.single i.castSucc 1) :=
        fun i => by
          filter_upwards [tensorL2R_ae (B.grad j i) v, hp_g i.castSucc] with x hx1 hx2
          rw [(prodSplitMeasEquiv d).symm_apply_apply]
          rw [show gW i.castSucc = tensorL2R (B.grad j i) v from Fin.snoc_castSucc _ _ i,
            real_inner_mul, hx1, hx2]
      have hterm_int : ∀ i : Fin d, Integrable (fun q : EuclideanSpace ℝ (Fin d) × ℝ =>
          B.grad j i q.1 * v1 q.2 *
            fderiv ℝ Φ (eSplit.symm q) (EuclideanSpace.single i.castSucc 1)) (volume.prod volume) :=
        fun i =>
          (measurePreserving_prodSplit d).integrable_comp_emb (prodSplitMeasEquiv d).measurableEmbedding |>.mp
            ((L2.integrable_inner (gW i.castSucc) (p.snd i.castSucc)).congr (hterm_ae i))
      have hterm : ∀ i : Fin d, ⟪gW i.castSucc, p.snd i.castSucc⟫_ℝ =
          ∫ t : ℝ, v1 t * ∫ y : EuclideanSpace ℝ (Fin d),
            B.grad j i y * fderiv ℝ (Φ_sec_x t) y (EuclideanSpace.single i 1) := fun i => by
        rw [L2.inner_def, integral_congr_ae (hterm_ae i),
          (measurePreserving_prodSplit d).integral_comp'
            (g := fun q : EuclideanSpace ℝ (Fin d) × ℝ =>
              B.grad j i q.1 * v1 q.2 * fderiv ℝ Φ (eSplit.symm q) (EuclideanSpace.single i.castSucc 1)),
          integral_prod_symm _ (hterm_int i)]
        refine integral_congr_ae (Eventually.of_forall fun t => ?_)
        dsimp only
        rw [← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        dsimp only
        rw [hgrad_x_eq]; ring
      simp_rw [hterm]
      have hswap_sum : ∀ (s : Finset (Fin d)),
          ∑ i ∈ s, ∫ t : ℝ, v1 t * ∫ y : EuclideanSpace ℝ (Fin d),
            B.grad j i y * fderiv ℝ (Φ_sec_x t) y (EuclideanSpace.single i 1) =
          ∫ t : ℝ, ∑ i ∈ s, v1 t * ∫ y : EuclideanSpace ℝ (Fin d),
            B.grad j i y * fderiv ℝ (Φ_sec_x t) y (EuclideanSpace.single i 1) := by
        have hint_i : ∀ i : Fin d, Integrable (fun t : ℝ => v1 t * ∫ y : EuclideanSpace ℝ (Fin d),
            B.grad j i y * fderiv ℝ (Φ_sec_x t) y (EuclideanSpace.single i 1)) volume := fun i =>
          (hterm_int i).integral_prod_right.congr (Eventually.of_forall fun t => by
            dsimp only
            rw [← integral_const_mul]
            exact integral_congr_ae (Eventually.of_forall fun y => by dsimp only; rw [hgrad_x_eq]; ring))
        intro s; classical
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          rw [Finset.sum_insert ha, ih]
          have hsi : Integrable (fun t : ℝ => ∑ i ∈ s, v1 t * ∫ y : EuclideanSpace ℝ (Fin d),
              B.grad j i y * fderiv ℝ (Φ_sec_x t) y (EuclideanSpace.single i 1)) volume := by
            clear a ha ih
            induction s using Finset.induction_on with
            | empty =>
              exact (integrable_zero ℝ ℝ volume).congr
                (Eventually.of_forall fun _ => by simp only [Finset.sum_empty]; rfl)
            | @insert b s' hb ih' =>
              exact ((hint_i b).add ih').congr
                (Eventually.of_forall fun t => by
                  rw [Pi.add_apply]
                  exact (Finset.sum_insert (f := fun i : Fin d =>
                    v1 t * ∫ y : EuclideanSpace ℝ (Fin d),
                      B.grad j i y * fderiv ℝ (Φ_sec_x t) y (EuclideanSpace.single i 1)) hb).symm)
          rw [← integral_add (hint_i a) hsi]
          exact integral_congr_ae (Eventually.of_forall fun t => by dsimp only; rw [Finset.sum_insert ha])
      rw [hswap_sum Finset.univ]
      have hinner_t : ∀ t : ℝ,
            ∑ i : Fin d, v1 t * ∫ y : EuclideanSpace ℝ (Fin d),
              B.grad j i y * fderiv ℝ (Φ_sec_x t) y (EuclideanSpace.single i 1) =
            B.eig j * (v1 t * ∫ y : EuclideanSpace ℝ (Fin d), B.extU j y * Φ_sec_x t y) := fun t => by
          rw [← Finset.mul_sum]
          have hmem_t : ∃ (qt : H1Ambient d),
              (∀ᵐ y ∂volume, qt.fst y = Φ_sec_x t y) ∧
              (∀ i, ∀ᵐ y ∂volume, qt.snd i y = fderiv ℝ (Φ_sec_x t) y (EuclideanSpace.single i 1)) := by
            have hΦt := hsec_x_test t
            have hu_m : MemLp (Φ_sec_x t) 2 volume :=
              hΦt.1.continuous.memLp_of_hasCompactSupport hΦt.2.1
            have hg_m : ∀ i, MemLp (fun y => fderiv ℝ (Φ_sec_x t) y (EuclideanSpace.single i 1)) 2 volume := fun i =>
              ((hΦt.1.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
                ((hΦt.2.1.fderiv ℝ).comp_left (g := fun f : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ =>
                  f (EuclideanSpace.single i 1)) rfl)
            exact ⟨WithLp.toLp 2 (hu_m.toLp _, WithLp.toLp 2 fun i => (hg_m i).toLp _),
              hu_m.coeFn_toLp, fun i => (hg_m i).coeFn_toLp⟩
          obtain ⟨qt, hq_u, hq_g⟩ := hmem_t
          have hqt_H10 : IsH10Pair Ω qt.fst qt.snd := subset_closure ⟨Φ_sec_x t, hsec_x_test t, hq_u, hq_g⟩
          have hw := B.weak_eq j qt.fst qt.snd hqt_H10
          have hL : ∑ i : Fin d, ∫ y, B.grad j i y * fderiv ℝ (Φ_sec_x t) y (EuclideanSpace.single i 1) =
              ∑ i : Fin d, ⟪B.grad j i, qt.snd i⟫_ℝ :=
            Finset.sum_congr rfl fun i _ => by
              rw [L2.inner_def]; refine integral_congr_ae ?_
              filter_upwards [hq_g i] with y hy; rw [hy, real_inner_mul]
          have hR : ∫ y, B.extU j y * Φ_sec_x t y = ⟪B.extU j, qt.fst⟫_ℝ := by
            rw [L2.inner_def]; refine integral_congr_ae ?_
            filter_upwards [hq_u] with y hy; rw [hy, real_inner_mul]
          rw [hL, hw, hR]; ring
      simp_rw [hinner_t, integral_const_mul]
      congr 1
      rw [hRHS_fub, ← integral_prod _ hRHS_int_prod, integral_prod_symm _ hRHS_int_prod]
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      dsimp only
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      dsimp only [Φ_sec_x]; ring
    have hpart_t : ⟪gW (Fin.last d), p.snd (Fin.last d)⟫_ℝ = sinEig ℓ m * ⟪uW, p.fst⟫_ℝ := by
      have ht_ae : ∀ᵐ x ∂volume,
          inner ℝ (gW (Fin.last d) x) (p.snd (Fin.last d) x) =
            B.extU j (prodSplitMeasEquiv d x).1 * gv1 (prodSplitMeasEquiv d x).2 *
              fderiv ℝ Φ ((prodSplitMeasEquiv d).symm (prodSplitMeasEquiv d x)) (EuclideanSpace.single (Fin.last d) 1) := by
        filter_upwards [tensorL2R_ae (B.extU j) gv, hp_g (Fin.last d)] with x hx1 hx2
        rw [(prodSplitMeasEquiv d).symm_apply_apply]
        rw [show gW (Fin.last d) = tensorL2R (B.extU j) gv from Fin.snoc_last _ _,
          real_inner_mul, hx1, hx2]
      have ht_int : Integrable (fun q : EuclideanSpace ℝ (Fin d) × ℝ =>
          B.extU j q.1 * gv1 q.2 *
            fderiv ℝ Φ (eSplit.symm q) (EuclideanSpace.single (Fin.last d) 1)) (volume.prod volume) :=
        (measurePreserving_prodSplit d).integrable_comp_emb (prodSplitMeasEquiv d).measurableEmbedding |>.mp
          ((L2.integrable_inner (gW (Fin.last d)) (p.snd (Fin.last d))).congr ht_ae)
      rw [L2.inner_def, integral_congr_ae ht_ae,
        (measurePreserving_prodSplit d).integral_comp'
          (g := fun q : EuclideanSpace ℝ (Fin d) × ℝ =>
            B.extU j q.1 * gv1 q.2 * fderiv ℝ Φ (eSplit.symm q) (EuclideanSpace.single (Fin.last d) 1)),
        integral_prod _ ht_int, hRHS_fub, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      have hmem_y : ∃ (qy : H1Ambient 1),
          (∀ᵐ s ∂volume, qy.fst s = Φ_sec_t y s) ∧
          (∀ i, ∀ᵐ s ∂volume, qy.snd i s = fderiv ℝ (Φ_sec_t y) s (EuclideanSpace.single i 1)) := by
        have hΦy := hsec_t_test y
        have hu_m : MemLp (Φ_sec_t y) 2 volume :=
          hΦy.1.continuous.memLp_of_hasCompactSupport hΦy.2.1
        have hg_m : ∀ i, MemLp (fun s => fderiv ℝ (Φ_sec_t y) s (EuclideanSpace.single i 1)) 2 volume := fun i =>
          ((hΦy.1.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
            ((hΦy.2.1.fderiv ℝ).comp_left (g := fun f : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ =>
              f (EuclideanSpace.single i 1)) rfl)
        exact ⟨WithLp.toLp 2 (hu_m.toLp _, WithLp.toLp 2 fun i => (hg_m i).toLp _),
          hu_m.coeFn_toLp, fun i => (hg_m i).coeFn_toLp⟩
      obtain ⟨qy, hq_u, hq_g⟩ := hmem_y
      have hqy_H10 : IsH10Pair (intervalSet1D a ℓ) qy.fst qy.snd :=
        subset_closure ⟨Φ_sec_t y, hsec_t_test y, hq_u, hq_g⟩
      have hna : WithLp.toLp 2 (fun _ : Fin 1 => a) ∉ intervalSet1D a ℓ := by
        simp [intervalSet1D]
      have hnb : WithLp.toLp 2 (fun _ : Fin 1 => a + ℓ) ∉ intervalSet1D a ℓ := by
        simp [intervalSet1D]
      have hwy := sinFun_weak_eq_of_component hℓ m hna hnb hv_ae hgv_ae hqy_H10
      have hmp1 := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1)).trans
        (volume_preserving_funUnique (Fin 1) ℝ)
      have hL : ∫ t : ℝ, gv1 t * fderiv ℝ Φ (eSplit.symm (y, t)) (EuclideanSpace.single (Fin.last d) 1) =
          ⟪gv, qy.snd 0⟫_ℝ := by
        rw [L2.inner_def]
        have h2 := hmp1.symm.integral_comp'
          (g := fun s : EuclideanSpace ℝ (Fin 1) => inner ℝ (gv s) (qy.snd 0 s))
        rw [← h2]; refine integral_congr_ae ?_
        filter_upwards [hmp1.symm.quasiMeasurePreserving.ae (hq_g 0)] with t ht
        have ht' : qy.snd 0 (WithLp.toLp 2 fun _ : Fin 1 => t) =
            fderiv ℝ (Φ_sec_t y) (WithLp.toLp 2 fun _ : Fin 1 => t) (EuclideanSpace.single 0 1) := by
          have heq_pt : (((MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans
              (MeasurableEquiv.funUnique (Fin 1) ℝ)).symm t) = WithLp.toLp 2 fun _ : Fin 1 => t := by
            ext i; fin_cases i; rfl
          change qy.snd 0 (((MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans
              (MeasurableEquiv.funUnique (Fin 1) ℝ)).symm t) = _ at ht
          rwa [heq_pt] at ht
        change _ = inner ℝ (gv (WithLp.toLp 2 fun _ : Fin 1 => t)) (qy.snd 0 (WithLp.toLp 2 fun _ : Fin 1 => t))
        rw [ht', hgrad_t_eq, real_inner_mul]
      have hR : ∫ t : ℝ, v1 t * Φ (eSplit.symm (y, t)) = ⟪v, qy.fst⟫_ℝ := by
        rw [L2.inner_def]
        have h2 := hmp1.symm.integral_comp'
          (g := fun s : EuclideanSpace ℝ (Fin 1) => inner ℝ (v s) (qy.fst s))
        rw [← h2]; refine integral_congr_ae ?_
        filter_upwards [hmp1.symm.quasiMeasurePreserving.ae hq_u] with t ht
        have ht' : qy.fst (WithLp.toLp 2 fun _ : Fin 1 => t) =
            Φ_sec_t y (WithLp.toLp 2 fun _ : Fin 1 => t) := by
          convert ht using 2 <;> (ext i; fin_cases i; rfl)
        change _ = inner ℝ (v (WithLp.toLp 2 fun _ : Fin 1 => t)) (qy.fst (WithLp.toLp 2 fun _ : Fin 1 => t))
        rw [ht', real_inner_mul]
      have hL' : ∫ t : ℝ, B.extU j y * gv1 t *
          fderiv ℝ Φ (eSplit.symm (y, t)) (EuclideanSpace.single (Fin.last d) 1) =
          B.extU j y * ⟪gv, qy.snd 0⟫_ℝ := by
        rw [← hL, ← integral_const_mul]
        exact integral_congr_ae (Eventually.of_forall fun _ => by ring)
      have hR' : ∫ t : ℝ, B.extU j y * v1 t * Φ (eSplit.symm (y, t)) =
          B.extU j y * ⟪v, qy.fst⟫_ℝ := by
        rw [← hR, ← integral_const_mul]
        exact integral_congr_ae (Eventually.of_forall fun _ => by ring)
      dsimp only
      rw [hL', hR', hwy]; ring
    rw [Fin.sum_univ_castSucc, hpart_x, hpart_t]; ring
  have hfin := hclosed.closure_subset_iff.mpr hsub_test hw
  change Lmap (WithLp.toLp 2 (w, WithLp.toLp 2 gw)) = Rmap (WithLp.toLp 2 (w, WithLp.toLp 2 gw)) at hfin
  rwa [hLmap, hRmap] at hfin

private noncomputable def restrictL2P {d : ℕ} (O : Set (EuclideanSpace ℝ (Fin d))) (u : L2R d) :
    L2 O :=
  ((Lp.memLp u).mono_measure (Measure.restrict_le_self)).toLp u

private lemma restrictL2P_ae {d : ℕ} {O : Set (EuclideanSpace ℝ (Fin d))} (u : L2R d) :
    ∀ᵐ x ∂(volume.restrict O), (restrictL2P O u : _ → ℝ) x = u x :=
  ((Lp.memLp u).mono_measure Measure.restrict_le_self).coeFn_toLp

/-- **Lemma `lem:product`:** given a `DirichletEigenbasis Ω` and `ℓ > 0`, constructs a
`DirichletEigenbasis (cylinderWithBase d Ω a ℓ)` with eigenvalues `{B.eig j + sinEig ℓ m}`. -/
theorem product_dirichletEigenbasis {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsOpen Ω) (hΩ_fin : volume Ω < ⊤) (B : DirichletEigenbasis Ω)
    (a ℓ : ℝ) (hℓ : 0 < ℓ) :
    ∃ (e : ℕ ≃ ℕ × ℕ) (P : DirichletEigenbasis (cylinderWithBase d Ω a ℓ)),
      ∀ k : ℕ, P.eig k = B.eig (e k).1 + sinEig ℓ (e k).2 := by
  let O := cylinderWithBase d Ω a ℓ
  have hO_open : IsOpen O := isOpen_cylinderWithBase hΩ a ℓ
  choose vP gvP hv_mem hv_ae hgv_ae using fun m : ℕ => sinFun_isH10Pair_Ioo (a := a) hℓ m
  have hv_orth : ∀ m₁ m₂ : ℕ, ⟪vP m₁, vP m₂⟫_ℝ = if m₁ = m₂ then 1 else 0 := fun m₁ m₂ => by
    rw [L2.inner_def]
    have hmp1 := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1)).trans
      (volume_preserving_funUnique (Fin 1) ℝ)
    have h1 : ∫ s : EuclideanSpace ℝ (Fin 1), inner ℝ (vP m₁ s) (vP m₂ s) =
        ∫ t in Set.Ioo a (a + ℓ), sinFun ℓ m₁ (t - a) * sinFun ℓ m₂ (t - a) := by
      have hae : (fun s => inner ℝ (vP m₁ s) (vP m₂ s)) =ᵐ[volume]
          (intervalSet1D a ℓ).indicator (fun s => sinFun ℓ m₁ (s 0 - a) * sinFun ℓ m₂ (s 0 - a)) := by
        filter_upwards [hv_ae m₁, hv_ae m₂] with s h1 h2
        rw [h1, h2]
        by_cases hs : s 0 ∈ Set.Ioo a (a + ℓ)
        · have hm : s ∈ intervalSet1D a ℓ := hs
          simp [Set.indicator_of_mem hm, hs, mul_comm]
        · have hm : s ∉ intervalSet1D a ℓ := hs
          simp [Set.indicator_of_notMem hm, hs]
      rw [integral_congr_ae hae, integral_indicator (isOpen_intervalSet1D a ℓ).measurableSet]
      let e1 := ((MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm).trans (MeasurableEquiv.funUnique (Fin 1) ℝ)
      have h2 := hmp1.symm.setIntegral_preimage_emb e1.symm.measurableEmbedding
        (fun s : EuclideanSpace ℝ (Fin 1) => sinFun ℓ m₁ (s 0 - a) * sinFun ℓ m₂ (s 0 - a))
        (intervalSet1D a ℓ)
      have hpre : e1.symm ⁻¹' intervalSet1D a ℓ = Set.Ioo a (a + ℓ) := by
        ext t; simp [intervalSet1D, e1]
      rw [hpre] at h2; exact h2.symm
    rw [h1]
    have hm := (measurePreserving_add_right (volume : Measure ℝ) a).setIntegral_preimage_emb
      (measurableEmbedding_addRight a)
      (fun t => sinFun ℓ m₁ (t - a) * sinFun ℓ m₂ (t - a)) (Set.Ioo a (a + ℓ))
    have hp : (· + a) ⁻¹' Set.Ioo a (a + ℓ) = Set.Ioo 0 ℓ := by
      ext s; simp only [Set.mem_preimage, Set.mem_Ioo]
      constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
    rw [hp] at hm
    have hshift : ∫ t in Set.Ioo a (a + ℓ), sinFun ℓ m₁ (t - a) * sinFun ℓ m₂ (t - a) =
        ∫ s in Set.Ioo 0 ℓ, sinFun ℓ m₁ s * sinFun ℓ m₂ s := by
      simpa [add_sub_cancel_right] using hm.symm
    rw [hshift, integral_sinFun_mul_sinFun hℓ m₁ m₂]
  let uP (p : ℕ × ℕ) : L2R (d + 1) := tensorL2R (B.extU p.1) (vP p.2)
  let gP (p : ℕ × ℕ) : Fin (d + 1) → L2R (d + 1) :=
    Fin.snoc (fun i : Fin d => tensorL2R (B.grad p.1 i) (vP p.2))
      (tensorL2R (B.extU p.1) (gvP p.2))
  have hmemP : ∀ p : ℕ × ℕ, IsH10Pair O (uP p) (gP p) := fun p =>
    isH10_tensor (B.isH10 p.1) (hv_mem p.2)
  let wP (p : ℕ × ℕ) : L2 O := restrictL2P O (uP p)
  have hw_orth : Orthonormal ℝ wP := by
    rw [orthonormal_iff_ite]; intro p q
    have h1 := inner_ext_eq hO_open (hmemP p)
      ((restrictL2P_ae (O := O) (uP p)).mono fun _ h => h.symm)
      ((restrictL2P_ae (O := O) (uP q)).mono fun _ h => h.symm)
    rw [← h1, inner_tensorL2R, hv_orth p.2 q.2]
    have h2 : ⟪B.extU p.1, B.extU q.1⟫_ℝ = if p.1 = q.1 then 1 else 0 := by
      rw [inner_ext_eq hΩ (B.isH10 p.1) (B.ext_eq p.1) (B.ext_eq q.1)]
      exact orthonormal_iff_ite.mp B.basis.orthonormal p.1 q.1
    rw [h2]; by_cases h1' : p.1 = q.1 <;> by_cases h2' : p.2 = q.2 <;>
      simp [h1', h2', Prod.ext_iff]
  have hw_bot : (Submodule.span ℝ (Set.range wP))ᗮ = ⊥ := by
    classical
    rw [eq_bot_iff]; intro h hh
    have : IsFiniteMeasure (volume.restrict (Set.Ioo a (a + ℓ))) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioo_lt_top⟩
    let eSplit := prodSplitMeasEquiv d
    let h0 := (Lp.aestronglyMeasurable h).mk h
    have hh0_meas : Measurable h0 := (Lp.aestronglyMeasurable h).stronglyMeasurable_mk.measurable
    have hh0_ae : (h : _ → ℝ) =ᵐ[volume.restrict O] h0 := (Lp.aestronglyMeasurable h).ae_eq_mk
    let h_ext (p : EuclideanSpace ℝ (Fin d) × ℝ) : ℝ :=
      if eSplit.symm p ∈ O then h0 (eSplit.symm p) else 0
    have h_ext_meas : Measurable h_ext :=
      Measurable.ite (hO_open.measurableSet.preimage eSplit.symm.measurable)
        (hh0_meas.comp eSplit.symm.measurable) measurable_const
    have h_ext_sq : Integrable (fun p : EuclideanSpace ℝ (Fin d) × ℝ => h_ext p ^ 2) (volume.prod volume) := by
      have h1 : Integrable (fun x : EuclideanSpace ℝ (Fin (d + 1)) => O.indicator (fun y => h0 y ^ 2) x) volume :=
        (integrable_indicator_iff hO_open.measurableSet).mpr
          (((Lp.memLp h).integrable_sq).congr (by filter_upwards [hh0_ae] with x hx; rw [hx]))
      have h2 := (measurePreserving_prodSplit d).symm.integrable_comp_emb eSplit.symm.measurableEmbedding |>.mpr h1
      refine h2.congr (Eventually.of_forall fun p => ?_)
      change O.indicator (fun y => h0 y ^ 2) (eSplit.symm p) = h_ext p ^ 2
      by_cases hp : eSplit.symm p ∈ O
      · simp [h_ext, hp]
      · simp [h_ext, hp]
    -- Almost every slice `t ↦ h_ext (y, t)` lies in `L²(a, a + ℓ)`.
    have h_slice_sq : ∀ᵐ y ∂(volume.restrict Ω),
        IntegrableOn (fun t => h_ext (y, t) ^ 2) (Set.Ioo a (a + ℓ)) volume :=
      ae_restrict_of_ae (h_ext_sq.prod_right_ae.mono fun _ hy => hy.mono_measure Measure.restrict_le_self)
    -- For each `m`, `h_m(y) = ∫_I h_ext(y, t) * sinFun ℓ m (t - a) dt` vanishes a.e. on `Ω`.
    have h_slice_zero : ∀ m : ℕ, ∀ᵐ y ∂(volume.restrict Ω),
        ∫ t in Set.Ioo a (a + ℓ), h_ext (y, t) * sinFun ℓ m (t - a) = 0 := fun m => by
      let hm_fn (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
        ∫ t in Set.Ioo a (a + ℓ), h_ext (y, t) * sinFun ℓ m (t - a)
      have hhm_meas : AEStronglyMeasurable hm_fn (volume.restrict Ω) := by
        have hm_p : StronglyMeasurable (fun p : EuclideanSpace ℝ (Fin d) × ℝ =>
            h_ext p * sinFun ℓ m (p.2 - a)) :=
          (h_ext_meas.mul ((sinFun_contDiff ℓ m).continuous.measurable.comp
            (measurable_snd.sub_const a))).stronglyMeasurable
        exact (hm_p.integral_prod_right).aestronglyMeasurable
      have hhm_sq_ae : ∀ᵐ y ∂(volume.restrict Ω),
          hm_fn y ^ 2 ≤ 2 * ∫ t in Set.Ioo a (a + ℓ), h_ext (y, t) ^ 2 := by
        filter_upwards [h_slice_sq] with y hy_sq
        have hf_mem : MemLp (fun t => h_ext (y, t)) 2 (volume.restrict (Set.Ioo a (a + ℓ))) :=
          (memLp_two_iff_integrable_sq (h_ext_meas.comp (measurable_prodMk_left)).aestronglyMeasurable).mpr hy_sq
        have hs_mem : MemLp (fun t => sinFun ℓ m (t - a)) 2 (volume.restrict (Set.Ioo a (a + ℓ))) :=
          MemLp.of_bound ((sinFun_contDiff ℓ m).continuous.comp (continuous_id.sub continuous_const)).aestronglyMeasurable
            (Real.sqrt (2 / ℓ)) (Eventually.of_forall fun t => by
              unfold sinFun; rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
              exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.abs_sin_le_one _))
        have hinner : hm_fn y = ⟪hf_mem.toLp _, hs_mem.toLp _⟫_ℝ := by
          rw [L2.inner_def]; refine integral_congr_ae ?_
          filter_upwards [hf_mem.coeFn_toLp, hs_mem.coeFn_toLp] with t h1 h2
          rw [h1, h2]; simp [mul_comm]
        have hcs := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm (hf_mem.toLp _) (hs_mem.toLp _)) 2
        rw [sq_abs, mul_pow, ← hinner] at hcs
        have hnf : ‖hf_mem.toLp _‖ ^ 2 = ∫ t in Set.Ioo a (a + ℓ), h_ext (y, t) ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, L2.inner_def]
          refine integral_congr_ae ?_
          filter_upwards [hf_mem.coeFn_toLp] with t ht; rw [ht]; simp [sq]
        have hns : ‖hs_mem.toLp _‖ ^ 2 = 1 := by
          rw [← real_inner_self_eq_norm_sq, L2.inner_def]
          have hcongr : ∫ t in Set.Ioo a (a + ℓ),
              inner ℝ ((hs_mem.toLp _ : _ → ℝ) t) ((hs_mem.toLp _ : _ → ℝ) t) =
              ∫ t in Set.Ioo a (a + ℓ), sinFun ℓ m (t - a) * sinFun ℓ m (t - a) := by
            refine integral_congr_ae ?_
            filter_upwards [hs_mem.coeFn_toLp] with t ht; rw [ht]; simp [sq]
          rw [hcongr]
          have hm := (measurePreserving_add_right (volume : Measure ℝ) a).setIntegral_preimage_emb
            (measurableEmbedding_addRight a)
            (fun t => sinFun ℓ m (t - a) * sinFun ℓ m (t - a)) (Set.Ioo a (a + ℓ))
          have hp : (· + a) ⁻¹' Set.Ioo a (a + ℓ) = Set.Ioo 0 ℓ := by
            ext s; simp only [Set.mem_preimage, Set.mem_Ioo]
            constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
          rw [hp] at hm
          have hsh : ∫ t in Set.Ioo a (a + ℓ), sinFun ℓ m (t - a) * sinFun ℓ m (t - a) =
              ∫ s in Set.Ioo 0 ℓ, sinFun ℓ m s * sinFun ℓ m s := by
            simpa [add_sub_cancel_right] using hm.symm
          rw [hsh, integral_sinFun_mul_sinFun hℓ m m]; simp
        rw [hnf, hns, mul_one] at hcs
        linarith [integral_nonneg (μ := volume.restrict (Set.Ioo a (a + ℓ))) fun t => sq_nonneg (h_ext (y, t))]
      have hhm_mem : MemLp hm_fn 2 (volume.restrict Ω) := by
        refine (memLp_two_iff_integrable_sq hhm_meas).mpr ?_
        have hdom : IntegrableOn (fun y => 2 * ∫ t in Set.Ioo a (a + ℓ), h_ext (y, t) ^ 2) Ω volume := by
          have hi : Integrable (fun p : EuclideanSpace ℝ (Fin d) × ℝ =>
              (Set.Ioo a (a + ℓ)).indicator (fun t => h_ext (p.1, t) ^ 2) p.2) (volume.prod volume) :=
            h_ext_sq.mono' (by
              have heq_fn : (fun p : EuclideanSpace ℝ (Fin d) × ℝ =>
                  (Set.Ioo a (a + ℓ)).indicator (fun t => h_ext (p.1, t) ^ 2) p.2) =
                  (Prod.snd ⁻¹' Set.Ioo a (a + ℓ)).indicator (fun p => h_ext p ^ 2) := by
                ext p; by_cases hp : p.2 ∈ Set.Ioo a (a + ℓ) <;> simp [hp]
              rw [heq_fn]
              exact ((h_ext_meas.pow_const 2).indicator
                (measurableSet_Ioo.preimage measurable_snd)).aestronglyMeasurable)
              (Eventually.of_forall fun p => by
                by_cases hp : p.2 ∈ Set.Ioo a (a + ℓ)
                · simp [Set.indicator_of_mem hp]
                · simp [Set.indicator_of_notMem hp]; exact sq_nonneg _)
          exact (hi.integral_prod_left.const_mul 2).mono_measure Measure.restrict_le_self |>.congr
            (Eventually.of_forall fun y => by
              dsimp only
              congr 1
              exact integral_indicator measurableSet_Ioo)
        exact hdom.mono' (hhm_meas.pow 2) (by
          filter_upwards [hhm_sq_ae] with y hy
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hy)
      let hmL2 : L2 Ω := hhm_mem.toLp hm_fn
      have hm_orth : ∀ j : ℕ, ⟪B.basis j, hmL2⟫_ℝ = 0 := fun j => by
        have h0_in : ⟪wP (j, m), h⟫_ℝ = 0 :=
          (Submodule.mem_orthogonal _ _).mp hh (wP (j, m)) (Submodule.subset_span ⟨(j, m), rfl⟩)
        rw [L2.inner_def] at h0_in ⊢
        have hcongr_l : ∫ y in Ω, inner ℝ (B.basis j y) (hmL2 y) =
            ∫ y in Ω, B.basis j y * ∫ t in Set.Ioo a (a + ℓ), h_ext (y, t) * sinFun ℓ m (t - a) := by
          refine integral_congr_ae ?_
          filter_upwards [hhm_mem.coeFn_toLp] with y hy
          rw [hy, real_inner_mul]
        rw [hcongr_l, ← h0_in]
        have h1 : ∫ x in O, inner ℝ (wP (j, m) x) (h x) =
            ∫ x : EuclideanSpace ℝ (Fin (d + 1)), O.indicator
              (fun x => uP (j, m) x * h0 x) x := by
          rw [← integral_indicator hO_open.measurableSet]
          refine integral_congr_ae ?_
          have hpair : ∀ᵐ x ∂(volume.restrict O), inner ℝ (wP (j, m) x) (h x) = uP (j, m) x * h0 x := by
            filter_upwards [restrictL2P_ae (O := O) (uP (j, m)), hh0_ae] with x h1 h2
            rw [real_inner_mul, h1, h2]
          filter_upwards [(ae_restrict_iff' hO_open.measurableSet).mp hpair] with x hx
          by_cases hxO : x ∈ O
          · rw [Set.indicator_of_mem hxO, Set.indicator_of_mem hxO]; exact hx hxO
          · rw [Set.indicator_of_notMem hxO, Set.indicator_of_notMem hxO]
        rw [h1]
        have hv_snd_ae : ∀ᵐ x ∂volume,
            vP m (WithLp.toLp 2 fun _ : Fin 1 => (prodSplitMeasEquiv d x).2) =
              if (prodSplitMeasEquiv d x).2 ∈ Set.Ioo a (a + ℓ) then sinFun ℓ m ((prodSplitMeasEquiv d x).2 - a) else 0 := by
          have hq := (measurePreserving_prodSplit d).quasiMeasurePreserving.ae
            (Measure.quasiMeasurePreserving_snd.ae
              (((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1)).trans
                (volume_preserving_funUnique (Fin 1) ℝ)).symm.quasiMeasurePreserving.ae (hv_ae m)))
          filter_upwards [hq] with x hx
          have heq_pt : (((MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans
              (MeasurableEquiv.funUnique (Fin 1) ℝ)).symm (prodSplitMeasEquiv d x).2) =
              WithLp.toLp 2 fun _ : Fin 1 => (prodSplitMeasEquiv d x).2 := by
            ext i; fin_cases i; rfl
          rwa [show (((MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans
              (MeasurableEquiv.funUnique (Fin 1) ℝ)).symm (prodSplitMeasEquiv d x).2) =
              WithLp.toLp 2 fun _ : Fin 1 => (prodSplitMeasEquiv d x).2 from heq_pt] at hx
        have hstep_ae : ∀ᵐ x ∂volume,
            O.indicator (fun x => uP (j, m) x * h0 x) x =
              B.extU j (prodSplitMeasEquiv d x).1 *
                (if (prodSplitMeasEquiv d x).2 ∈ Set.Ioo a (a + ℓ)
                 then sinFun ℓ m ((prodSplitMeasEquiv d x).2 - a) else 0) *
                h_ext (prodSplitMeasEquiv d x) := by
          filter_upwards [tensorL2R_ae (B.extU j) (vP m), hv_snd_ae] with x hx1 hx2
          by_cases hxO : x ∈ O
          · rw [Set.indicator_of_mem hxO]
            dsimp only [uP, h_ext]
            rw [hx1, hx2, (prodSplitMeasEquiv d).symm_apply_apply, ite_eq_left hxO]
          · rw [Set.indicator_of_notMem hxO]
            dsimp only [h_ext]
            rw [(prodSplitMeasEquiv d).symm_apply_apply, ite_eq_right hxO]; ring
        have hint_all : Integrable (fun p : EuclideanSpace ℝ (Fin d) × ℝ =>
            B.extU j p.1 * (if p.2 ∈ Set.Ioo a (a + ℓ) then sinFun ℓ m (p.2 - a) else 0) * h_ext p)
            (volume.prod volume) := by
          have hmemO : MemLp (O.indicator h0) 2 volume :=
            (memLp_indicator_iff_restrict hO_open.measurableSet.nullMeasurableSet).mpr
              ((Lp.memLp h).ae_eq hh0_ae)
          have h1' : Integrable (fun x : EuclideanSpace ℝ (Fin (d + 1)) =>
              B.extU j (prodSplitMeasEquiv d x).1 *
                (if (prodSplitMeasEquiv d x).2 ∈ Set.Ioo a (a + ℓ)
                 then sinFun ℓ m ((prodSplitMeasEquiv d x).2 - a) else 0) *
                h_ext (prodSplitMeasEquiv d x)) volume :=
            (L2.integrable_inner (uP (j, m)) (hmemO.toLp _)).congr (by
              filter_upwards [hstep_ae, hmemO.coeFn_toLp] with x hs hx3
              rw [real_inner_mul, hx3, mul_comm, ← hs]
              by_cases hxO : x ∈ O
              · rw [Set.indicator_of_mem hxO, Set.indicator_of_mem hxO, mul_comm]
              · rw [Set.indicator_of_notMem hxO, Set.indicator_of_notMem hxO, zero_mul])
          exact (measurePreserving_prodSplit d).integrable_comp_emb (prodSplitMeasEquiv d).measurableEmbedding |>.mp h1'
        have h_fub : ∫ x : EuclideanSpace ℝ (Fin (d + 1)), O.indicator (fun x => uP (j, m) x * h0 x) x =
            ∫ y : EuclideanSpace ℝ (Fin d), B.extU j y *
              ∫ t in Set.Ioo a (a + ℓ), h_ext (y, t) * sinFun ℓ m (t - a) := by
          have hstep : ∫ x, O.indicator (fun x => uP (j, m) x * h0 x) x =
              ∫ p : EuclideanSpace ℝ (Fin d) × ℝ,
                B.extU j p.1 * (if p.2 ∈ Set.Ioo a (a + ℓ) then sinFun ℓ m (p.2 - a) else 0) * h_ext p
                ∂(volume.prod volume) := by
            rw [integral_congr_ae hstep_ae]
            exact (measurePreserving_prodSplit d).integral_comp'
              (g := fun p : EuclideanSpace ℝ (Fin d) × ℝ =>
                B.extU j p.1 * (if p.2 ∈ Set.Ioo a (a + ℓ) then sinFun ℓ m (p.2 - a) else 0) * h_ext p)
          rw [hstep, integral_prod _ hint_all]
          refine integral_congr_ae (Eventually.of_forall fun y => ?_)
          change ∫ t : ℝ, (B.extU j y * (if t ∈ Set.Ioo a (a + ℓ) then sinFun ℓ m (t - a) else 0)) * h_ext (y, t) =
            B.extU j y * ∫ t in Set.Ioo a (a + ℓ), h_ext (y, t) * sinFun ℓ m (t - a)
          rw [← integral_const_mul, ← integral_indicator measurableSet_Ioo]
          refine integral_congr_ae (Eventually.of_forall fun t => ?_)
          by_cases ht : t ∈ Set.Ioo a (a + ℓ)
          · simp [ht]; ring
          · simp [ht]
        rw [h_fub]
        have hzero_out : ∫ y : EuclideanSpace ℝ (Fin d), B.extU j y *
            ∫ t in Set.Ioo a (a + ℓ), h_ext (y, t) * sinFun ℓ m (t - a) =
            ∫ y in Ω, B.basis j y * ∫ t in Set.Ioo a (a + ℓ), h_ext (y, t) * sinFun ℓ m (t - a) := by
          rw [← integral_indicator hΩ.measurableSet]
          refine integral_congr_ae ?_
          have h1' := (ae_restrict_iff' hΩ.measurableSet).mp (B.ext_eq j)
          have h2' := (ae_restrict_iff' hΩ.isClosed_compl.measurableSet).mp
            (isH10_ae_zero_outside hΩ (B.isH10 j)).1
          filter_upwards [h1', h2'] with y hy1 hy2
          by_cases hy : y ∈ Ω
          · simp [Set.indicator_of_mem hy, hy1 hy]
          · simp [Set.indicator_of_notMem hy, hy2 hy]
        exact hzero_out.symm
      have hmL2_zero : hmL2 = 0 :=
        B.basis.repr.injective (by
          rw [map_zero]; ext j; simpa [B.basis.repr_apply_apply] using hm_orth j)
      filter_upwards [hhm_mem.coeFn_toLp, Lp.coeFn_zero ℝ 2 (volume.restrict Ω)] with y hy hz
      change hm_fn y = 0
      rw [← hy]
      change (hmL2 : _ → ℝ) y = 0
      rw [hmL2_zero, hz, Pi.zero_apply]
    -- Countable intersection over `m` + `sinFun_complete_Ioo` gives `h_ext = 0` a.e. on `Ω × I`!
    have h_all_zero : ∀ᵐ y ∂(volume.restrict Ω),
        ∀ᵐ t ∂(volume.restrict (Set.Ioo a (a + ℓ))), h_ext (y, t) = 0 := by
      filter_upwards [h_slice_sq, ae_all_iff.mpr h_slice_zero] with y hy_sq hy_orth
      let hy_sh : ℝ → ℝ := fun s => h_ext (y, s + a)
      have hmem_sh : MemLp hy_sh 2 (volume.restrict (Set.Ioo 0 ℓ)) := by
        have hmp := (measurePreserving_add_right (volume : Measure ℝ) a).restrict_preimage_emb
          (measurableEmbedding_addRight a) (Set.Ioo a (a + ℓ))
        have hp : (· + a) ⁻¹' Set.Ioo a (a + ℓ) = Set.Ioo 0 ℓ := by
          ext s; simp only [Set.mem_preimage, Set.mem_Ioo]
          constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
        rw [hp] at hmp
        have hmem_t : MemLp (fun t => h_ext (y, t)) 2 (volume.restrict (Set.Ioo a (a + ℓ))) :=
          (memLp_two_iff_integrable_sq (h_ext_meas.comp measurable_prodMk_left).aestronglyMeasurable).mpr hy_sq
        exact hmem_t.comp_measurePreserving hmp
      have horth_sh : ∀ m : ℕ, ∫ s in Set.Ioo 0 ℓ, hy_sh s * sinFun ℓ m s = 0 := fun m => by
        have hm := (measurePreserving_add_right (volume : Measure ℝ) a).setIntegral_preimage_emb
          (measurableEmbedding_addRight a)
          (fun t => h_ext (y, t) * sinFun ℓ m (t - a)) (Set.Ioo a (a + ℓ))
        have hp : (· + a) ⁻¹' Set.Ioo a (a + ℓ) = Set.Ioo 0 ℓ := by
          ext s; simp only [Set.mem_preimage, Set.mem_Ioo]
          constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
        rw [hp] at hm
        have h1 : ∫ s in Set.Ioo 0 ℓ, hy_sh s * sinFun ℓ m s =
            ∫ t in Set.Ioo a (a + ℓ), h_ext (y, t) * sinFun ℓ m (t - a) := by
          simpa [hy_sh, add_sub_cancel_right] using hm
        exact h1.trans (hy_orth m)
      have h0_s := sinFun_complete_Ioo hℓ hmem_sh horth_sh
      have hmp := (measurePreserving_add_right (volume : Measure ℝ) (-a)).restrict_preimage_emb
        (measurableEmbedding_addRight (-a)) (Set.Ioo 0 ℓ)
      have hp : (· + (-a)) ⁻¹' Set.Ioo 0 ℓ = Set.Ioo a (a + ℓ) := by
        ext t; simp only [Set.mem_preimage, Set.mem_Ioo]
        constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
      rw [hp] at hmp
      filter_upwards [hmp.quasiMeasurePreserving.ae h0_s] with t ht
      simpa [hy_sh] using ht
    -- Conclude `∫_O h² = 0` by Fubini, hence `h = 0`!
    have hsq0 : ∫ x in O, h x ^ 2 = 0 := by
      have h1 : ∫ x in O, h x ^ 2 =
          ∫ p : EuclideanSpace ℝ (Fin d) × ℝ, h_ext p ^ 2 ∂(volume.prod volume) := by
        rw [← (measurePreserving_prodSplit d).integral_comp', ← integral_indicator hO_open.measurableSet]
        refine integral_congr_ae ?_
        have hh0_ae' : ∀ᵐ x ∂volume, x ∈ O → h x = h0 x :=
          (ae_restrict_iff' hO_open.measurableSet).mp hh0_ae
        filter_upwards [hh0_ae'] with x hx
        by_cases hxO : x ∈ O
        · rw [Set.indicator_of_mem hxO]; dsimp only [h_ext]; rw [eSplit.symm_apply_apply, ite_eq_left hxO, hx hxO]
        · rw [Set.indicator_of_notMem hxO]; dsimp only [h_ext]; rw [eSplit.symm_apply_apply, ite_eq_right hxO]; norm_num
      rw [h1, integral_prod _ h_ext_sq]
      refine integral_eq_zero_of_ae ?_
      have h1' := (ae_restrict_iff' hΩ.measurableSet).mp h_all_zero
      filter_upwards [h1'] with y hy
      by_cases hyΩ : y ∈ Ω
      · have hI : ∀ᵐ t ∂volume, t ∈ Set.Ioo a (a + ℓ) → h_ext (y, t) = 0 :=
          (ae_restrict_iff' measurableSet_Ioo).mp (hy hyΩ)
        refine integral_eq_zero_of_ae ?_
        filter_upwards [hI] with t ht
        by_cases htI : t ∈ Set.Ioo a (a + ℓ)
        · simp [ht htI]
        · have hnot : eSplit.symm (y, t) ∉ O := fun hm =>
            htI (by
              have hm' : eSplit.symm (y, t) ∈ (prodSplitMeasEquiv d) ⁻¹' (Ω ×ˢ Set.Ioo a (a + ℓ)) := by
                rwa [← cylinderWithBase_eq_preimage d Ω a ℓ]
              rw [Set.mem_preimage, eSplit.apply_symm_apply] at hm'
              exact hm'.2)
          dsimp only [h_ext]; rw [ite_eq_right hnot]; norm_num
      · refine integral_eq_zero_of_ae (Eventually.of_forall fun t => ?_)
        have hnot : eSplit.symm (y, t) ∉ O := fun hm =>
          hyΩ (by
            have hm' : eSplit.symm (y, t) ∈ (prodSplitMeasEquiv d) ⁻¹' (Ω ×ˢ Set.Ioo a (a + ℓ)) := by
              rwa [← cylinderWithBase_eq_preimage d Ω a ℓ]
            rw [Set.mem_preimage, eSplit.apply_symm_apply] at hm'
            exact hm'.1)
        dsimp only [h_ext]; rw [ite_eq_right hnot]; norm_num
    have hae0 := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _)
      ((Lp.memLp h).integrable_sq)).mp hsq0
    apply Lp.ext
    filter_upwards [hae0, Lp.coeFn_zero ℝ 2 (volume.restrict O)] with x hx hz
    rw [hz, Pi.zero_apply]; exact sq_eq_zero_iff.mp hx
  let fEig : ℕ × ℕ → ℝ := fun p => B.eig p.1 + sinEig ℓ p.2
  have hf_fin : ∀ t : ℝ, {p : ℕ × ℕ | fEig p < t}.Finite := fun t => by
    have hj_fin := B.finite_sublevel t
    let J := hj_fin.toFinset
    refine (J.sigma fun _ => Finset.range (Nat.floor (ℓ * Real.sqrt (max t 0) / Real.pi) + 1)).image
      (fun p => (p.1, p.2)) |>.finite_toSet.subset ?_
    rintro ⟨j, m⟩ hlt
    change B.eig j + sinEig ℓ m < t at hlt
    have hj : j ∈ J := hj_fin.mem_toFinset.mpr (by
      have hs := sinEig_pos hℓ m
      show B.eig j < t; linarith)
    have ht_pos : 0 < t := by linarith [B.eig_pos j, sinEig_pos hℓ m]
    have hm_le : m < Nat.floor (ℓ * Real.sqrt (max t 0) / Real.pi) + 1 := by
      have h1 : sinEig ℓ m < t := by linarith [B.eig_pos j]
      have h2 : Real.pi * ((m : ℝ) + 1) / ℓ < Real.sqrt t := by
        unfold sinEig at h1
        have hpos_lhs : 0 ≤ Real.pi * ((m : ℝ) + 1) / ℓ := by positivity [Real.pi_pos]
        exact (Real.lt_sqrt hpos_lhs).mpr h1
      have h3 : (m : ℝ) ≤ ℓ * Real.sqrt (max t 0) / Real.pi := by
        rw [max_eq_left ht_pos.le]
        have := (div_lt_iff₀ hℓ).mp h2
        exact (le_div_iff₀ Real.pi_pos).mpr (by nlinarith [Real.pi_pos])
      exact Nat.lt_succ_of_le ((Nat.le_floor_iff (by positivity [Real.pi_pos])).mpr h3)
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨⟨j, m⟩,
      Finset.mem_sigma.mpr ⟨hj, Finset.mem_range.mpr hm_le⟩, rfl⟩)
  obtain ⟨e, he_mono⟩ := exists_monotone_equiv_nat fEig
    (fun p => add_nonneg (B.eig_pos p.1).le (sinEig_pos hℓ p.2).le) hf_fin
  have hbn_orth : Orthonormal ℝ (fun k : ℕ => wP (e k)) := hw_orth.comp e e.injective
  have hbn_bot : (Submodule.span ℝ (Set.range (fun k : ℕ => wP (e k))))ᗮ = ⊥ := by
    have hr : Set.range (fun k : ℕ => wP (e k)) = Set.range wP := by
      ext x; simp only [Set.mem_range]
      exact ⟨fun ⟨k, hk⟩ => ⟨e k, hk⟩, fun ⟨p, hp⟩ => ⟨e.symm p, by simp [hp]⟩⟩
    rwa [hr]
  refine ⟨e, {
    basis := HilbertBasis.mkOfOrthogonalEqBot hbn_orth hbn_bot
    eig := fun k => fEig (e k)
    eig_pos := fun k => add_pos (B.eig_pos (e k).1) (sinEig_pos hℓ (e k).2)
    eig_mono := he_mono
    extU := fun k => uP (e k)
    grad := fun k => gP (e k)
    isH10 := fun k => hmemP (e k)
    ext_eq := fun k => by
      simp only [HilbertBasis.coe_mkOfOrthogonalEqBot, wP]
      filter_upwards [restrictL2P_ae (O := O) (uP (e k))] with x hx; exact hx.symm
    weak_eq := fun k w gw hw =>
      product_weak_eq hΩ hℓ B (e k).1 (e k).2 (hv_mem (e k).2) (hv_ae (e k).2) (hgv_ae (e k).2) hw
    finite_sublevel := fun t => by
      have hsub : e '' {k : ℕ | fEig (e k) < t} ⊆ {p : ℕ × ℕ | fEig p < t} := by
        rintro _ ⟨k, hk, rfl⟩; exact hk
      exact ((hf_fin t).subset hsub).of_finite_image e.injective.injOn
  }, fun _ => rfl⟩

end DirichletHalfOrder