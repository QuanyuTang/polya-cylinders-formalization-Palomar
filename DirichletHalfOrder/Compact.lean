module

public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import DirichletHalfOrder.Defs
public import DirichletHalfOrder.Fourier
public import DirichletHalfOrder.Spectrum
public import DirichletHalfOrder.CompactSpec

/-!
# Zero extension, compactness, discrete Dirichlet spectrum, and scaling (`lem:compact`, `lem:spectrum`, `lem:scale`)

This module proves:
* `toL2C`: isometric real-linear embedding `L2R n →ₗᵢ[ℝ] L2C n` (`u ↦ (u : ℂ)`).
* `fourier_weak_deriv`: for every `(u, g) ∈ H¹₀(O)` and `j : Fin n`,
  `𝓕 (toL2C (g j)) ν = (2π i ν_j) * 𝓕 (toL2C u) ν` a.e.
* `dirichlet_energy_eq_fourier`:
  `∑ j, ‖g j‖² = ∫ ν, (2π)² * ‖ν‖² * ‖𝓕 (toL2C u) ν‖²`.
* `isH10_eq_zero_of_u_zero` & `isH10_energy_pos`: injectivity of `J : H¹₀(O) → L²(O)`
  and strict positivity of the Dirichlet energy for `u ≠ 0`.
* `H10Space n O` and `projH10`: the closed Hilbert subspace `H¹₀(O) ⊆ H1Ambient n` and
  its projection `J : H10Space n O →L[ℝ] L2 O`, proved injective, compact, with dense range.
* `exists_dirichletEigenbasis`: for every `n ≥ 1` and nonempty open `O ⊂ ℝⁿ` of finite measure,
  there exists an ordered real orthonormal Dirichlet eigenbasis `DirichletEigenbasis O`
  with strictly positive eigenvalues `0 < λ₁ ≤ λ₂ ≤ ⋯ → ∞` (`lem:spectrum`).
* `dirichletEigenvalue_smul` and `dirichletRieszMean_scale`: exact dilation laws (`lem:scale`).
-/

@[expose] public section

open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Real InnerProductSpace BigOperators Topology FourierTransform SchwartzMap Pointwise

namespace DirichletHalfOrder

/-! ### Real-to-complex isometric embedding `L²(ℝⁿ; ℝ) →ₗᵢ[ℝ] L²(ℝⁿ; ℂ)` -/

lemma memLp_ofReal {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (u : Lp ℝ 2 μ) : MemLp (fun x => (u x : ℂ)) 2 μ := by
  rw [memLp_iff]
  have he : eLpNorm (fun x => (u x : ℂ)) 2 μ = eLpNorm (u : α → ℝ) 2 μ :=
    eLpNorm_congr_norm_ae
      (Complex.continuous_ofReal.comp_aestronglyMeasurable (Lp.aestronglyMeasurable u))
      (Lp.aestronglyMeasurable u)
      (Eventually.of_forall fun x => by rw [Complex.norm_real])
  exact he ▸ Lp.eLpNorm_lt_top u

noncomputable abbrev fL2 {n : ℕ} (f : L2C n) : L2C n :=
  (Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin n)) ℂ) f

lemma ae_of_smul_ae {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {c : ENNReal} (hc : c ≠ 0) {p : α → Prop} (h : ∀ᵐ x ∂(c • μ), p x) :
    ∀ᵐ x ∂μ, p x := by
  rw [ae_iff] at h ⊢
  rw [smul_apply, smul_eq_mul, mul_eq_zero] at h
  exact h.resolve_left hc

noncomputable def toL2C {n : ℕ} (u : L2R n) : L2C n :=
  (memLp_ofReal u).toLp (fun x => (u x : ℂ))

lemma toL2C_ae {n : ℕ} (u : L2R n) :
    ∀ᵐ x ∂volume, (toL2C u : EuclideanSpace ℝ (Fin n) → ℂ) x = (u x : ℂ) := by
  unfold toL2C; exact (memLp_ofReal u).coeFn_toLp

lemma toL2C_norm {n : ℕ} (u : L2R n) : ‖toL2C u‖ = ‖u‖ := by
  have hsq : ‖toL2C u‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [Lp.norm_def, Lp.norm_def]
    have he : eLpNorm (toL2C u : _ → ℂ) 2 volume = eLpNorm (u : _ → ℝ) 2 volume := by
      refine eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) ?_
      filter_upwards [toL2C_ae u] with x hx
      rw [hx, Complex.norm_real]
    rw [he]
  nlinarith [norm_nonneg (toL2C u), norm_nonneg u]

noncomputable def toL2CLM (n : ℕ) : L2R n →L[ℝ] L2C n :=
  LinearMap.mkContinuous
    { toFun := toL2C
      map_add' := fun u v => by
        apply Lp.ext
        filter_upwards [toL2C_ae (u + v), toL2C_ae u, toL2C_ae v,
          Lp.coeFn_add u v, Lp.coeFn_add (toL2C u) (toL2C v)] with x h1 h2 h3 h4 h5
        rw [h1, h5, Pi.add_apply, h2, h3, h4, Pi.add_apply, Complex.ofReal_add]
      map_smul' := fun c u => by
        apply Lp.ext
        filter_upwards [toL2C_ae (c • u), toL2C_ae u,
          Lp.coeFn_smul c u, Lp.coeFn_smul c (toL2C u)] with x h1 h2 h3 h4
        rw [h1, RingHom.id_apply, h4, Pi.smul_apply, h2, h3, Pi.smul_apply, smul_eq_mul,
          Complex.real_smul, Complex.ofReal_mul] }
    1 (fun u => by
      change ‖toL2C u‖ ≤ 1 * ‖u‖
      rw [one_mul]; exact (toL2C_norm u).le)

lemma toL2CLM_apply {n : ℕ} (u : L2R n) : toL2CLM n u = toL2C u := by
  unfold toL2CLM
  exact LinearMap.mkContinuous_apply _ _ _ u

lemma toL2CLM_norm {n : ℕ} (u : L2R n) : ‖toL2CLM n u‖ = ‖u‖ := by
  rw [toL2CLM_apply]; exact toL2C_norm u

/-! ### Helper: `L²(ℝⁿ; ℝ) →L[ℝ] L²(O; ℝ)` restriction map -/

noncomputable def restrictL2 {n : ℕ} (O : Set (EuclideanSpace ℝ (Fin n))) :
    L2R n →L[ℝ] L2 O :=
  LinearMap.mkContinuous
    { toFun := fun u => ((Lp.memLp u).mono_measure Measure.restrict_le_self).toLp u
      map_add' := fun u v => by
        apply Lp.ext
        have h1 := ((Lp.memLp (u + v)).mono_measure (Measure.restrict_le_self (s := O))).coeFn_toLp
        have h2 := ((Lp.memLp u).mono_measure (Measure.restrict_le_self (s := O))).coeFn_toLp
        have h3 := ((Lp.memLp v).mono_measure (Measure.restrict_le_self (s := O))).coeFn_toLp
        filter_upwards [h1, h2, h3,
          ae_restrict_of_ae (Lp.coeFn_add u v),
          Lp.coeFn_add (((Lp.memLp u).mono_measure Measure.restrict_le_self).toLp u)
            (((Lp.memLp v).mono_measure Measure.restrict_le_self).toLp v)] with x hx1 hx2 hx3 hx4 hx5
        rw [hx1, hx5, Pi.add_apply, hx2, hx3, hx4, Pi.add_apply]
      map_smul' := fun c u => by
        apply Lp.ext
        have h1 := ((Lp.memLp (c • u)).mono_measure (Measure.restrict_le_self (s := O))).coeFn_toLp
        have h2 := ((Lp.memLp u).mono_measure (Measure.restrict_le_self (s := O))).coeFn_toLp
        filter_upwards [h1, h2,
          ae_restrict_of_ae (Lp.coeFn_smul c u),
          Lp.coeFn_smul c (((Lp.memLp u).mono_measure Measure.restrict_le_self).toLp u)] with x hx1 hx2 hx3 hx4
        rw [hx1, RingHom.id_apply, hx4, Pi.smul_apply, hx2, hx3, Pi.smul_apply] }
    1 (fun u => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, one_mul]
      rw [Lp.norm_def, Lp.norm_def]
      refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top u) ?_
      have he := eLpNorm_congr_ae (p := 2)
        ((Lp.memLp u).mono_measure (Measure.restrict_le_self (s := O))).coeFn_toLp
      change eLpNorm _ 2 (volume.restrict O) ≤ eLpNorm _ 2 volume
      rw [he]
      exact eLpNorm_mono_measure _ Measure.restrict_le_self)

lemma restrictL2_ae {n : ℕ} {O : Set (EuclideanSpace ℝ (Fin n))} (u : L2R n) :
    ∀ᵐ x ∂(volume.restrict O), (restrictL2 O u : _ → ℝ) x = u x := by
  unfold restrictL2
  exact ((Lp.memLp u).mono_measure (Measure.restrict_le_self (s := O))).coeFn_toLp

/-! ### Part 1: Fourier weak derivative identity (`lem:compact`) -/

/-- For any `(u, g) ∈ H¹₀(O)` and `j : Fin n`,
`𝓕 (toL2C (g j)) ν = (2π i ν_j) * 𝓕 (toL2C u) ν` a.e. on `ℝⁿ`. -/
theorem fourier_weak_deriv {n : ℕ} {O : Set (EuclideanSpace ℝ (Fin n))}
    {u : L2R n} {g : Fin n → L2R n} (h : IsH10Pair O u g) (j : Fin n) :
    ∀ᵐ ν ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
      fL2 (toL2C (g j)) ν =
        (2 * Real.pi * Complex.I * (ν j : ℂ)) * fL2 (toL2C u) ν := by
  let ej : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single j 1
  -- Show the identity holds a.e. on every ball `B_R` (so taking the union over `R : ℕ` finishes).
  suffices hball : ∀ R : ℕ,
      ∀ᵐ ν ∂(volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (R : ℝ))),
        fL2 (toL2C (g j)) ν =
          (2 * Real.pi * Complex.I * (ν j : ℂ)) * fL2 (toL2C u) ν by
    have hcov : (Set.univ : Set (EuclideanSpace ℝ (Fin n))) =
        ⋃ R : ℕ, Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (R : ℝ) := by
      ext ν; simp only [Set.mem_univ, Set.mem_iUnion, Metric.mem_ball, dist_zero_right, true_iff]
      exact exists_nat_gt ‖ν‖
    have hu : ∀ᵐ ν ∂(volume.restrict (⋃ R : ℕ, Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (R : ℝ))),
        fL2 (toL2C (g j)) ν =
          (2 * Real.pi * Complex.I * (ν j : ℂ)) * fL2 (toL2C u) ν :=
      (MeasureTheory.ae_restrict_iUnion_iff _ _).mpr hball
    rwa [← hcov, Measure.restrict_univ] at hu
  intro R
  let BR := Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (R : ℝ)
  have hBR_meas : MeasurableSet BR := Metric.isOpen_ball.measurableSet
  -- Both sides as continuous maps `H1Ambient n → Lp ℂ 2 (volume.restrict BR)`.
  let Lmap : H1Ambient n →L[ℝ] Lp ℂ 2 (volume.restrict BR) :=
    LinearMap.mkContinuous
      { toFun := fun p =>
          (((Lp.memLp (fL2 (toL2C (p.snd j)))).mono_measure Measure.restrict_le_self).toLp _)
        map_add' := fun p q => by
          apply Lp.ext
          have ha1 := ((Lp.memLp (fL2 (toL2C ((p + q).snd j)))).mono_measure (Measure.restrict_le_self (s := BR))).coeFn_toLp
          have ha2 := ((Lp.memLp (fL2 (toL2C (p.snd j)))).mono_measure (Measure.restrict_le_self (s := BR))).coeFn_toLp
          have ha3 := ((Lp.memLp (fL2 (toL2C (q.snd j)))).mono_measure (Measure.restrict_le_self (s := BR))).coeFn_toLp
          have hlin : fL2 (toL2C ((p + q).snd j)) = fL2 (toL2C (p.snd j)) + fL2 (toL2C (q.snd j)) := by
            have h1 : toL2C ((p + q).snd j) = toL2C (p.snd j) + toL2C (q.snd j) := by
              change toL2C (p.snd j + q.snd j) = toL2C (p.snd j) + toL2C (q.snd j)
              rw [← toL2CLM_apply, ← toL2CLM_apply, ← toL2CLM_apply]
              exact (toL2CLM n).map_add (p.snd j) (q.snd j)
            rw [h1]; exact (Lp.fourierTransformₗᵢ _ ℂ).map_add _ _
          filter_upwards [ha1, ha2, ha3,
            ae_restrict_of_ae (Lp.coeFn_add (fL2 (toL2C (p.snd j))) (fL2 (toL2C (q.snd j)))),
            Lp.coeFn_add
              (((Lp.memLp (fL2 (toL2C (p.snd j)))).mono_measure (Measure.restrict_le_self (s := BR))).toLp _)
              (((Lp.memLp (fL2 (toL2C (q.snd j)))).mono_measure (Measure.restrict_le_self (s := BR))).toLp _)]
            with ν h1 h2 h3 h4 h5
          rw [h1, h5, Pi.add_apply, h2, h3, hlin, h4, Pi.add_apply]
        map_smul' := fun c p => by
          apply Lp.ext
          have ha1 := ((Lp.memLp (fL2 (toL2C ((c • p).snd j)))).mono_measure (Measure.restrict_le_self (s := BR))).coeFn_toLp
          have ha2 := ((Lp.memLp (fL2 (toL2C (p.snd j)))).mono_measure (Measure.restrict_le_self (s := BR))).coeFn_toLp
          have hlin : fL2 (toL2C ((c • p).snd j)) = (c : ℂ) • fL2 (toL2C (p.snd j)) := by
            have h1 : toL2C ((c • p).snd j) = (c : ℂ) • toL2C (p.snd j) := by
              rw [show (c • p).snd j = c • p.snd j from rfl, ← toL2CLM_apply,
                (toL2CLM n).map_smul, toL2CLM_apply]
              apply Lp.ext
              filter_upwards [Lp.coeFn_smul c (toL2C (p.snd j)),
                Lp.coeFn_smul (c : ℂ) (toL2C (p.snd j))] with x hx1 hx2
              rw [hx1, hx2]; simp [Complex.real_smul]
            rw [h1]; exact (Lp.fourierTransformₗᵢ _ ℂ).map_smul (c : ℂ) _
          filter_upwards [ha1, ha2,
            ae_restrict_of_ae (Lp.coeFn_smul (c : ℂ) (fL2 (toL2C (p.snd j)))),
            Lp.coeFn_smul c (((Lp.memLp (fL2 (toL2C (p.snd j)))).mono_measure (Measure.restrict_le_self (s := BR))).toLp _)] with ν h1 h2 h3 h4
          rw [h1, hlin, h3, RingHom.id_apply, h4]
          simp only [Pi.smul_apply, Complex.real_smul]
          congr 1; exact h2.symm }
      1 (fun p => by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, one_mul]
        have h1 : ‖(((Lp.memLp (fL2 (toL2C (p.snd j)))).mono_measure (Measure.restrict_le_self (s := BR))).toLp _)‖ ≤
            ‖fL2 (toL2C (p.snd j))‖ := by
          rw [Lp.norm_def, Lp.norm_def]
          refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) ?_
          rw [eLpNorm_congr_ae ((Lp.memLp _).mono_measure Measure.restrict_le_self).coeFn_toLp]
          exact eLpNorm_mono_measure _ Measure.restrict_le_self
        rw [(Lp.fourierTransformₗᵢ _ ℂ).norm_map, toL2C_norm] at h1
        have h2 : ‖p.snd j‖ ≤ ‖p.snd‖ := PiLp.norm_apply_le p.snd j
        have h3 : ‖p.snd‖ ≤ ‖p‖ := by
          have hsq : ‖p‖ ^ 2 = ‖p.fst‖ ^ 2 + ‖p.snd‖ ^ 2 := by
            rw [WithLp.prod_norm_sq_eq_of_L2]
          nlinarith [norm_nonneg p.snd, norm_nonneg p, sq_nonneg ‖p.fst‖]
        exact h1.trans (h2.trans h3))
  let mulC : EuclideanSpace ℝ (Fin n) → ℂ := fun ν => 2 * Real.pi * Complex.I * (ν j : ℂ)
  have hmulC_bd : ∀ ν ∈ BR, ‖mulC ν‖ ≤ 2 * Real.pi * (R : ℝ) := fun ν hν => by
    have hνR : ‖ν‖ < (R : ℝ) := by simpa [BR, Metric.mem_ball, dist_zero_right] using hν
    have hj : |ν j| ≤ ‖ν‖ := by
      have := PiLp.norm_apply_le ν j; simpa [Real.norm_eq_abs] using this
    unfold mulC
    simp only [norm_mul, Complex.norm_ofNat, Complex.norm_real, Complex.norm_I, mul_one,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    nlinarith [Real.pi_pos]
  have hRmem : ∀ p : H1Ambient n,
      MemLp (fun ν => mulC ν * fL2 (toL2C p.fst) ν) 2 (volume.restrict BR) := fun p => by
    refine (((Lp.memLp (fL2 (toL2C p.fst))).mono_measure Measure.restrict_le_self).norm.const_mul
      (2 * Real.pi * (R : ℝ))).mono' ?_ ?_
    · exact ((by fun_prop : Continuous mulC).aestronglyMeasurable).mul
        ((Lp.aestronglyMeasurable (fL2 (toL2C p.fst))).mono_measure Measure.restrict_le_self)
    · filter_upwards [ae_restrict_mem hBR_meas] with ν hν
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hmulC_bd ν hν) (norm_nonneg _)
  let Rmap : H1Ambient n →L[ℝ] Lp ℂ 2 (volume.restrict BR) :=
    LinearMap.mkContinuous
      { toFun := fun p => (hRmem p).toLp (fun ν => mulC ν * fL2 (toL2C p.fst) ν)
        map_add' := fun p q => by
          apply Lp.ext
          have hlin : fL2 (toL2C (p + q).fst) = fL2 (toL2C p.fst) + fL2 (toL2C q.fst) := by
            have h1 : toL2C (p + q).fst = toL2C p.fst + toL2C q.fst := by
              change toL2C (p.fst + q.fst) = toL2C p.fst + toL2C q.fst
              rw [← toL2CLM_apply, ← toL2CLM_apply, ← toL2CLM_apply]
              exact (toL2CLM n).map_add p.fst q.fst
            rw [h1]; exact (Lp.fourierTransformₗᵢ _ ℂ).map_add _ _
          filter_upwards [(hRmem (p + q)).coeFn_toLp, (hRmem p).coeFn_toLp, (hRmem q).coeFn_toLp,
            ae_restrict_of_ae (Lp.coeFn_add (fL2 (toL2C p.fst)) (fL2 (toL2C q.fst))),
            Lp.coeFn_add ((hRmem p).toLp _) ((hRmem q).toLp _)] with ν h1 h2 h3 h4 h5
          rw [h1, h5, Pi.add_apply, h2, h3, hlin, h4, Pi.add_apply]; ring
        map_smul' := fun c p => by
          apply Lp.ext
          have hlin : fL2 (toL2C (c • p).fst) = (c : ℂ) • fL2 (toL2C p.fst) := by
            have h1 : toL2C (c • p).fst = (c : ℂ) • toL2C p.fst := by
              rw [show (c • p).fst = c • p.fst from rfl, ← toL2CLM_apply,
                (toL2CLM n).map_smul, toL2CLM_apply]
              apply Lp.ext
              filter_upwards [Lp.coeFn_smul c (toL2C p.fst),
                Lp.coeFn_smul (c : ℂ) (toL2C p.fst)] with x hx1 hx2
              rw [hx1, hx2]; simp [Complex.real_smul]
            rw [h1]; exact (Lp.fourierTransformₗᵢ _ ℂ).map_smul (c : ℂ) _
          filter_upwards [(hRmem (c • p)).coeFn_toLp, (hRmem p).coeFn_toLp,
            ae_restrict_of_ae (Lp.coeFn_smul (c : ℂ) (fL2 (toL2C p.fst))),
            Lp.coeFn_smul c ((hRmem p).toLp _)] with ν h1 h2 h3 h4
          rw [h1, hlin, h3, RingHom.id_apply, h4]
          simp only [Pi.smul_apply, Complex.real_smul]
          rw [h2]; ring }
      (2 * Real.pi * (R : ℝ)) (fun p => by
        simp only [LinearMap.coe_mk, AddHom.coe_mk]
        rw [Lp.norm_def, eLpNorm_congr_ae (hRmem p).coeFn_toLp]
        have h1 : eLpNorm (fun ν => mulC ν * fL2 (toL2C p.fst) ν) 2 (volume.restrict BR) ≤
            ENNReal.ofReal (2 * Real.pi * (R : ℝ)) *
              eLpNorm (fL2 (toL2C p.fst) : _ → ℂ) 2 (volume.restrict BR) := by
          rw [show ENNReal.ofReal (2 * Real.pi * (R : ℝ)) = ‖(2 * Real.pi * (R : ℝ) : ℝ)‖ₑ by
            rw [Real.eNorm_eq_ofReal (by positivity)], ← eLpNorm_const_smul]
          refine eLpNorm_mono_ae ((by fun_prop : Continuous mulC).aestronglyMeasurable.mul
            ((Lp.aestronglyMeasurable _).mono_measure Measure.restrict_le_self)) ?_
          filter_upwards [ae_restrict_mem hBR_meas] with ν hν
          change ‖mulC ν * fL2 (toL2C p.fst) ν‖ ≤ ‖(2 * Real.pi * (R : ℝ) : ℝ) • fL2 (toL2C p.fst) ν‖
          simp only [norm_mul, norm_smul, Real.norm_eq_abs]
          have habs : |2| * |Real.pi| * |(R : ℝ)| = 2 * Real.pi * (R : ℝ) := by
            rw [abs_of_pos two_pos, abs_of_pos Real.pi_pos, abs_of_nonneg (Nat.cast_nonneg R)]
          rw [habs]
          exact mul_le_mul_of_nonneg_right (hmulC_bd ν hν) (norm_nonneg _)
        have h2 : eLpNorm (fL2 (toL2C p.fst) : _ → ℂ) 2 (volume.restrict BR) ≤
            eLpNorm (fL2 (toL2C p.fst) : _ → ℂ) 2 volume :=
          eLpNorm_mono_measure _ Measure.restrict_le_self
        have h3 := ENNReal.toReal_mono
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top _))
          (h1.trans (mul_le_mul_right h2 _))
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
          ← Lp.norm_def, (Lp.fourierTransformₗᵢ _ ℂ).norm_map, toL2C_norm] at h3
        have h4 : ‖p.fst‖ ≤ ‖p‖ := by
          have : ‖p‖ ^ 2 = ‖p.fst‖ ^ 2 + ‖p.snd‖ ^ 2 := by
            rw [WithLp.prod_norm_sq_eq_of_L2]
          nlinarith [norm_nonneg p.fst, norm_nonneg p, sq_nonneg ‖p.snd‖]
        exact h3.trans (mul_le_mul_of_nonneg_left h4 (by positivity)))
  have hclosed : IsClosed {p : H1Ambient n | Lmap p = Rmap p} :=
    isClosed_eq Lmap.continuous Rmap.continuous
  have hsub : testPairSet O ⊆ {p : H1Ambient n | Lmap p = Rmap p} := by
    rintro p ⟨φ, hφ, hp_u, hp_g⟩
    change Lmap p = Rmap p
    let φC : EuclideanSpace ℝ (Fin n) → ℂ := fun x => (φ x : ℂ)
    have hφC_smooth : ContDiff ℝ (⊤ : ℕ∞) φC := Complex.ofRealCLM.contDiff.comp hφ.1
    have hφC_cs : HasCompactSupport φC :=
      HasCompactSupport.comp_left (g := Complex.ofReal) hφ.2.1 Complex.ofReal_zero
    let sφ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) := hφC_cs.toSchwartzMap hφC_smooth
    have hsφ_u : toL2C p.fst = sφ.toLp 2 := by
      apply Lp.ext
      filter_upwards [toL2C_ae p.fst, hp_u, sφ.coeFn_toLp 2] with x hx1 hx2 hx3
      rw [hx1, hx2, hx3]; rfl
    have hsφ_g : toL2C (p.snd j) = (LineDeriv.lineDerivOp ej sφ).toLp 2 := by
      apply Lp.ext
      filter_upwards [toL2C_ae (p.snd j), hp_g j, (LineDeriv.lineDerivOp ej sφ).coeFn_toLp 2]
        with x hx1 hx2 hx3
      rw [hx1, hx2, hx3]
      change (fderiv ℝ φ x ej : ℂ) = fderiv ℝ φC x ej
      have hfd : HasFDerivAt (Complex.ofRealCLM ∘ φ) (Complex.ofRealCLM.comp (fderiv ℝ φ x)) x :=
        Complex.ofRealCLM.hasFDerivAt.comp x (hφ.1.differentiable (by simp) x).hasFDerivAt
      change (fderiv ℝ φ x ej : ℂ) = fderiv ℝ (Complex.ofRealCLM ∘ φ) x ej
      rw [hfd.fderiv]; rfl
    have hF_u : fL2 (toL2C p.fst) = (𝓕 sφ).toLp 2 := by rw [hsφ_u]; exact SchwartzMap.toLp_fourier_eq sφ
    have hF_g : fL2 (toL2C (p.snd j)) = (𝓕 (LineDeriv.lineDerivOp ej sφ)).toLp 2 := by
      rw [hsφ_g]; exact SchwartzMap.toLp_fourier_eq _
    apply Lp.ext
    filter_upwards [((Lp.memLp (fL2 (toL2C (p.snd j)))).mono_measure (Measure.restrict_le_self (s := BR))).coeFn_toLp,
      (hRmem p).coeFn_toLp,
      ae_restrict_of_ae ((𝓕 (LineDeriv.lineDerivOp ej sφ)).coeFn_toLp 2 volume),
      ae_restrict_of_ae ((𝓕 sφ).coeFn_toLp 2 volume)] with ν hL hR hg_ae hu_ae
    change (((Lp.memLp (fL2 (toL2C (p.snd j)))).mono_measure (Measure.restrict_le_self (s := BR))).toLp _ : _ → ℂ) ν =
      ((hRmem p).toLp _ : _ → ℂ) ν
    rw [hL, hR, hF_g, hF_u, hg_ae, hu_ae, SchwartzMap.fourier_lineDerivOp_eq]
    have htg : (inner ℝ · ej).HasTemperateGrowth := ((innerSL ℝ).flip ej).hasTemperateGrowth
    have hinner : inner ℝ ν ej = ν j := by
      rw [real_inner_comm]; exact EuclideanSpace.inner_single_left j (1 : ℝ) ν |>.trans (by simp)
    simp [mulC, htg, hinner, smul_eq_mul, mul_assoc]
  have heq : Lmap (WithLp.toLp 2 (u, WithLp.toLp 2 g)) =
      Rmap (WithLp.toLp 2 (u, WithLp.toLp 2 g)) :=
    hclosed.closure_subset_iff.mpr hsub h
  have hL_ae := ((Lp.memLp (fL2 (toL2C (g j)))).mono_measure (Measure.restrict_le_self (s := BR))).coeFn_toLp
  have hR_ae := (hRmem (WithLp.toLp 2 (u, WithLp.toLp 2 g))).coeFn_toLp
  filter_upwards [hL_ae, hR_ae, Lp.ext_iff.mp heq] with ν h1 h2 h3
  exact h1.symm.trans (h3.trans h2)

/-- Fourier formula for the Dirichlet energy (`lem:compact`):
`∑ j, ‖g j‖² = ∫ ν, (2π)² * ‖ν‖² * ‖fL2 (toL2C u) ν‖²`. -/
theorem dirichlet_energy_eq_fourier {n : ℕ} {O : Set (EuclideanSpace ℝ (Fin n))}
    {u : L2R n} {g : Fin n → L2R n} (h : IsH10Pair O u g) :
    ∑ j : Fin n, ‖g j‖ ^ 2 =
      ∫ ν : EuclideanSpace ℝ (Fin n),
        (2 * Real.pi) ^ 2 * ‖ν‖ ^ 2 * ‖fL2 (toL2C u) ν‖ ^ 2 := by
  have hterm : ∀ j : Fin n,
      ‖g j‖ ^ 2 = ∫ ν, (2 * Real.pi) ^ 2 * (ν j) ^ 2 * ‖fL2 (toL2C u) ν‖ ^ 2 := fun j => by
    have h1 : ‖g j‖ ^ 2 = ∫ ν, ‖fL2 (toL2C (g j)) ν‖ ^ 2 := by
      rw [← toL2C_norm, ← (Lp.fourierTransformₗᵢ _ ℂ).norm_map]
      have hn2 : ‖fL2 (toL2C (g j))‖ ^ 2 =
          (∫⁻ ν, ‖fL2 (toL2C (g j)) ν‖ₑ ^ (2 : ℝ)).toReal := by
        rw [Lp.norm_def, eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
          (Lp.aestronglyMeasurable _)]
        simp only [ENNReal.toReal_ofNat]
        rw [← ENNReal.toReal_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ENNReal.toReal_nonneg]
        norm_num
      rw [hn2, integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => sq_nonneg _)
        (((Lp.aestronglyMeasurable _).norm).pow 2)]
      congr 1; refine lintegral_congr fun ν => ?_
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)]
      norm_num
    rw [h1]
    refine integral_congr_ae ?_
    filter_upwards [fourier_weak_deriv h j] with ν hν
    rw [hν, norm_mul, mul_pow]
    simp only [norm_mul, Complex.norm_ofNat, Complex.norm_real, Complex.norm_I, mul_one,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    rw [mul_pow, mul_pow, sq_abs]
  have hint : ∀ j : Fin n,
      Integrable (fun ν => (2 * Real.pi) ^ 2 * (ν j) ^ 2 * ‖fL2 (toL2C u) ν‖ ^ 2) := fun j => by
    have hgj_int : Integrable (fun ν => ‖fL2 (toL2C (g j)) ν‖ ^ 2) :=
      (Lp.memLp (fL2 (toL2C (g j)))).norm.integrable_sq
    refine hgj_int.congr ?_
    filter_upwards [fourier_weak_deriv h j] with ν hν
    rw [hν, norm_mul, mul_pow]
    simp only [norm_mul, Complex.norm_ofNat, Complex.norm_real, Complex.norm_I, mul_one,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    rw [mul_pow, mul_pow, sq_abs]
  have hsum_int : ∀ (s : Finset (Fin n)),
      ∑ j ∈ s, ∫ ν, (2 * Real.pi) ^ 2 * (ν j) ^ 2 * ‖fL2 (toL2C u) ν‖ ^ 2 =
      ∫ ν, ∑ j ∈ s, (2 * Real.pi) ^ 2 * (ν j) ^ 2 * ‖fL2 (toL2C u) ν‖ ^ 2 := fun s => by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a t ha ih =>
      simp only [Finset.sum_insert ha]
      have ht : Integrable (fun ν => ∑ j ∈ t, (2 * Real.pi) ^ 2 * (ν j) ^ 2 * ‖fL2 (toL2C u) ν‖ ^ 2) := by
        clear ih ha
        induction t using Finset.induction_on with
        | empty => simpa using integrable_zero _ _ _
        | @insert b u' hb ihu =>
          simp only [Finset.sum_insert hb]
          exact (hint b).add ihu
      rw [ih, ← integral_add (hint a) ht]
  calc ∑ j : Fin n, ‖g j‖ ^ 2
      = ∑ j : Fin n, ∫ ν, (2 * Real.pi) ^ 2 * (ν j) ^ 2 * ‖fL2 (toL2C u) ν‖ ^ 2 :=
        Finset.sum_congr rfl fun j _ => hterm j
    _ = ∫ ν, ∑ j : Fin n, (2 * Real.pi) ^ 2 * (ν j) ^ 2 * ‖fL2 (toL2C u) ν‖ ^ 2 :=
        hsum_int Finset.univ
    _ = ∫ ν, (2 * Real.pi) ^ 2 * ‖ν‖ ^ 2 * ‖fL2 (toL2C u) ν‖ ^ 2 := by
        refine integral_congr_ae (Eventually.of_forall fun ν => ?_)
        dsimp only
        have hnsq : ‖ν‖ ^ 2 = ∑ j : Fin n, (ν j) ^ 2 := by
          rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
          simp [Real.norm_eq_abs, sq_abs]
        rw [hnsq, Finset.mul_sum, Finset.sum_mul]

/-- If `(u, g) ∈ H¹₀(O)` and `∑ ‖g j‖² = 0` (`n ≥ 1`), then `u = 0` and `g = 0`. -/
theorem isH10_zero_of_energy_zero {n : ℕ} (hn : 1 ≤ n) {O : Set (EuclideanSpace ℝ (Fin n))}
    {u : L2R n} {g : Fin n → L2R n} (h : IsH10Pair O u g)
    (he : ∑ j : Fin n, ‖g j‖ ^ 2 = 0) :
    u = 0 ∧ g = 0 := by
  have hg0 : g = 0 := by
    funext j
    have hsum := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg ‖g i‖)).mp he j (Finset.mem_univ _)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsum)
  have hu_int0 : ∫ ν, (2 * Real.pi) ^ 2 * ‖ν‖ ^ 2 * ‖fL2 (toL2C u) ν‖ ^ 2 = 0 := by
    rw [← dirichlet_energy_eq_fourier h, he]
  have hu_int : Integrable (fun ν => (2 * Real.pi) ^ 2 * ‖ν‖ ^ 2 * ‖fL2 (toL2C u) ν‖ ^ 2) := by
    have heq : (fun ν => (2 * Real.pi) ^ 2 * ‖ν‖ ^ 2 * ‖fL2 (toL2C u) ν‖ ^ 2) =
        fun ν => ∑ j : Fin n, (2 * Real.pi) ^ 2 * (ν j) ^ 2 * ‖fL2 (toL2C u) ν‖ ^ 2 := by
      ext ν; have hnsq : ‖ν‖ ^ 2 = ∑ j : Fin n, (ν j) ^ 2 := by
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
        simp [Real.norm_eq_abs, sq_abs]
      rw [hnsq, Finset.mul_sum, Finset.sum_mul]
    rw [heq]
    have hint_j : ∀ j : Fin n,
        Integrable (fun ν => (2 * Real.pi) ^ 2 * (ν j) ^ 2 * ‖fL2 (toL2C u) ν‖ ^ 2) := fun j => by
      have hgj_int : Integrable (fun ν => ‖fL2 (toL2C (g j)) ν‖ ^ 2) :=
        (Lp.memLp (fL2 (toL2C (g j)))).norm.integrable_sq
      refine hgj_int.congr ?_
      filter_upwards [fourier_weak_deriv h j] with ν hν
      rw [hν, norm_mul, mul_pow]
      simp only [norm_mul, Complex.norm_ofNat, Complex.norm_real, Complex.norm_I, mul_one,
        Real.norm_eq_abs, abs_of_pos Real.pi_pos]
      rw [mul_pow, mul_pow, sq_abs]
    have hfin : ∀ s : Finset (Fin n),
        Integrable (fun ν => ∑ j ∈ s, (2 * Real.pi) ^ 2 * (ν j) ^ 2 * ‖fL2 (toL2C u) ν‖ ^ 2) := fun s => by
      induction s using Finset.induction_on with
      | empty => simpa using integrable_zero _ _ _
      | @insert a t ha ih => simp only [Finset.sum_insert ha]; exact (hint_j a).add ih
    exact hfin Finset.univ
  have hae0 := (integral_eq_zero_iff_of_nonneg (fun _ => by positivity) hu_int).mp hu_int0
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := by
    refine ⟨EuclideanSpace.single ⟨0, by omega⟩ 1, 0, fun heq => ?_⟩
    have := congrArg (fun v => v ⟨0, by omega⟩) heq
    simp at this
  have hsingle_null : volume ({0} : Set (EuclideanSpace ℝ (Fin n))) = 0 :=
    MeasureTheory.measure_singleton (0 : EuclideanSpace ℝ (Fin n))
  have hF0 : fL2 (toL2C u) = 0 := by
    apply Lp.ext
    have hne0 : ∀ᵐ ν ∂(volume : Measure (EuclideanSpace ℝ (Fin n))), ν ≠ 0 := by
      rw [ae_iff]; simp [hsingle_null]
    filter_upwards [hae0, hne0, Lp.coeFn_zero ℂ 2 volume] with ν hν hne hz
    rw [hz, Pi.zero_apply]
    have hpos : 0 < (2 * Real.pi) ^ 2 * ‖ν‖ ^ 2 := by positivity [norm_pos_iff.mpr hne, Real.pi_pos]
    have := (mul_eq_zero.mp hν).resolve_left hpos.ne'
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp this)
  have hu0 : u = 0 := by
    have : ‖u‖ = 0 := by
      rw [← toL2C_norm, ← (Lp.fourierTransformₗᵢ _ ℂ).norm_map,
        show (Lp.fourierTransformₗᵢ _ ℂ) (toL2C u) = fL2 (toL2C u) from rfl, hF0, norm_zero]
    exact norm_eq_zero.mp this
  exact ⟨hu0, hg0⟩

/-! ### Part 2: Closed Hilbert subspace `H10Space n O` and compactness of `J : H¹₀(O) → L²(O)` -/

/-- `H¹₀(O)` as a closed real Hilbert subspace of `H1Ambient n`. -/
noncomputable def H10Submodule (n : ℕ) (O : Set (EuclideanSpace ℝ (Fin n))) :
    Submodule ℝ (H1Ambient n) where
  carrier := closure (testPairSet O)
  zero_mem' := isH10_zero O
  add_mem' := fun {a b} ha hb => isH10_add ha hb
  smul_mem' := fun c _ ha => isH10_smul c ha

lemma isClosed_H10Submodule (n : ℕ) (O : Set (EuclideanSpace ℝ (Fin n))) :
    IsClosed (H10Submodule n O : Set (H1Ambient n)) := isClosed_closure

noncomputable abbrev H10Space (n : ℕ) (O : Set (EuclideanSpace ℝ (Fin n))) :=
  ↥(H10Submodule n O)

instance instCompleteSpaceH10 (n : ℕ) (O : Set (EuclideanSpace ℝ (Fin n))) :
    CompleteSpace (H10Space n O) :=
  (isClosed_H10Submodule n O).completeSpace_coe

/-- Continuous projection `J : H¹₀(O) →L[ℝ] L²(O)`. -/
noncomputable def projH10 (n : ℕ) (O : Set (EuclideanSpace ℝ (Fin n))) :
    H10Space n O →L[ℝ] L2 O :=
  LinearMap.mkContinuous
    { toFun := fun v => restrictL2 O v.1.fst
      map_add' := fun v w => (restrictL2 O).map_add v.1.fst w.1.fst
      map_smul' := fun c v => (restrictL2 O).map_smul c v.1.fst }
    1 (fun v => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, one_mul]
      have h1 : ‖restrictL2 O v.1.fst‖ ≤ ‖v.1.fst‖ := by
        rw [Lp.norm_def, Lp.norm_def]
        refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) ?_
        rw [eLpNorm_congr_ae (restrictL2_ae v.1.fst)]
        exact eLpNorm_mono_measure _ Measure.restrict_le_self
      have h2 : ‖v.1.fst‖ ≤ ‖v.1‖ := by
        have hsq : ‖v.1‖ ^ 2 = ‖v.1.fst‖ ^ 2 + ‖v.1.snd‖ ^ 2 := by
          rw [WithLp.prod_norm_sq_eq_of_L2]
        nlinarith [norm_nonneg v.1.fst, norm_nonneg v.1, sq_nonneg ‖v.1.snd‖]
      exact h1.trans h2)

lemma projH10_apply {n : ℕ} {O : Set (EuclideanSpace ℝ (Fin n))} (v : H10Space n O) :
    projH10 n O v = restrictL2 O v.1.fst := rfl

lemma projH10_injective {n : ℕ} {O : Set (EuclideanSpace ℝ (Fin n))} (hO : IsOpen O) :
    Function.Injective (projH10 n O) := by
  intro v w hvw
  have hsub : projH10 n O (v - w) = 0 := by rw [map_sub, hvw, sub_self]
  have hmem : IsH10Pair O (v - w).1.fst (fun i => (v - w).1.snd i) := (v - w).2
  have hu0 : (v - w).1.fst = 0 := by
    apply Lp.ext
    have h1 := isH10_ae_zero_outside hO hmem
    have h2 : ∀ᵐ x ∂(volume.restrict O), (v - w).1.fst x = 0 := by
      filter_upwards [restrictL2_ae (O := O) (v - w).1.fst,
        Lp.ext_iff.mp hsub, Lp.coeFn_zero ℝ 2 (volume.restrict O)] with x hx1 hx2 hx3
      rw [← hx1, show (restrictL2 O (v - w).1.fst : _ → ℝ) x = (projH10 n O (v - w) : _ → ℝ) x from rfl,
        hx2, hx3, Pi.zero_apply]
    rw [ae_restrict_iff' hO.measurableSet] at h2
    rw [ae_restrict_iff' hO.measurableSet.compl] at h1
    filter_upwards [h1.1, h2, Lp.coeFn_zero ℝ 2 volume] with x hout hin hz
    rw [hz, Pi.zero_apply]
    by_cases hxO : x ∈ O
    · exact hin hxO
    · exact hout hxO
  -- From `u = 0`, `fourier_weak_deriv` immediately gives `g = 0`.
  have hg0 : (v - w).1.snd = 0 := by
    ext j
    have hF0 : fL2 (toL2C ((v - w).1.snd j)) = 0 := by
      apply Lp.ext
      filter_upwards [fourier_weak_deriv hmem j, Lp.coeFn_zero ℂ 2 volume] with ν hν hz
      rw [hν, hu0, show toL2C (0 : L2R n) = 0 from (toL2CLM n).map_zero,
        show fL2 (0 : L2C n) = 0 from (Lp.fourierTransformₗᵢ _ ℂ).map_zero, hz]; simp
    have hgj0 : (v - w).1.snd j = 0 := norm_eq_zero.mp (by
      rw [← toL2C_norm, ← (Lp.fourierTransformₗᵢ _ ℂ).norm_map,
        show (Lp.fourierTransformₗᵢ _ ℂ) (toL2C ((v - w).1.snd j)) = fL2 (toL2C ((v - w).1.snd j)) from rfl,
        hF0, norm_zero])
    exact (Lp.ext_iff.mp hgj0)
  refine sub_eq_zero.mp (Subtype.ext ?_)
  exact (WithLp.ext_iff (p := 2)).mpr (Prod.ext hu0 hg0)

lemma projH10_denseRange {n : ℕ} {O : Set (EuclideanSpace ℝ (Fin n))}
    (hO : IsOpen O) (hO_fin : volume O < ⊤) :
    DenseRange (projH10 n O) := by
  have hcl : (projH10 n O).range.topologicalClosure = ⊤ := by
    rw [← Submodule.orthogonal_eq_bot_iff, eq_bot_iff]
    intro h hh
    suffices h0 : h = 0 by exact h0
    refine ae_eq_zero_of_orthogonal_test hO hO_fin fun φ hφ => ?_
    have hmem_u : MemLp φ 2 volume :=
      hφ.1.continuous.memLp_of_hasCompactSupport hφ.2.1
    have hmem_g : ∀ i : Fin n, MemLp (fun x => fderiv ℝ φ x (EuclideanSpace.single i 1)) 2 volume := fun i => by
      have hc : Continuous (fun x => fderiv ℝ φ x (EuclideanSpace.single i 1)) :=
        (hφ.1.continuous_fderiv (by simp)).clm_apply continuous_const
      have hcs : HasCompactSupport (fun x => fderiv ℝ φ x (EuclideanSpace.single i 1)) := by
        refine HasCompactSupport.of_support_subset_isCompact hφ.2.1 fun x hx => ?_
        by_contra hnot
        have hev : φ =ᶠ[𝓝 x] 0 := by
          filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hnot] with y hy
          exact image_eq_zero_of_notMem_tsupport hy
        have hf0 : fderiv ℝ φ x = 0 :=
          ((hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq hev).fderiv
        exact hx (by simp [hf0])
      exact hc.memLp_of_hasCompactSupport hcs
    let p : H1Ambient n := WithLp.toLp 2 (hmem_u.toLp φ, WithLp.toLp 2 fun i => (hmem_g i).toLp _)
    have hp_mem : p ∈ H10Submodule n O :=
      subset_closure ⟨φ, hφ, hmem_u.coeFn_toLp, fun i => (hmem_g i).coeFn_toLp⟩
    have horth : ⟪projH10 n O ⟨p, hp_mem⟩, h⟫_ℝ = 0 :=
      (Submodule.mem_orthogonal _ _).mp hh _ (Submodule.le_topologicalClosure _ ⟨⟨p, hp_mem⟩, rfl⟩)
    rw [L2.inner_def] at horth
    rw [← horth]
    refine integral_congr_ae ?_
    filter_upwards [restrictL2_ae (O := O) p.fst, ae_restrict_of_ae hmem_u.coeFn_toLp] with x hx1 hx2
    rw [projH10_apply, hx1]; change h x * φ x = ⟪(hmem_u.toLp φ) x, h x⟫_ℝ; rw [hx2]; simp [mul_comm]
  intro y
  have : y ∈ ((projH10 n O).range.topologicalClosure : Set (L2 O)) := by rw [hcl]; trivial
  exact this

/-- Helper: isometric embedding `L²(O; ℝ) →L[ℝ] L²(ℝⁿ; ℂ)` by zero extension. -/
noncomputable def extCL2 {n : ℕ} {O : Set (EuclideanSpace ℝ (Fin n))} (hO : MeasurableSet O) :
    L2 O →L[ℝ] L2C n :=
  LinearMap.mkContinuous
    { toFun := fun f =>
        ((memLp_indicator_iff_restrict hO.nullMeasurableSet).mpr (memLp_ofReal f)).toLp
          (O.indicator (fun x => (f x : ℂ)))
      map_add' := fun f g => by
        apply Lp.ext
        have hm := fun (u : L2 O) =>
          ((memLp_indicator_iff_restrict hO.nullMeasurableSet).mpr (memLp_ofReal u)).coeFn_toLp
        filter_upwards [hm (f + g), hm f, hm g,
          (ae_restrict_iff' hO).mp (Lp.coeFn_add f g),
          Lp.coeFn_add
            (((memLp_indicator_iff_restrict hO.nullMeasurableSet).mpr (memLp_ofReal f)).toLp (O.indicator fun x => (f x : ℂ)))
            (((memLp_indicator_iff_restrict hO.nullMeasurableSet).mpr (memLp_ofReal g)).toLp (O.indicator fun x => (g x : ℂ)))]
          with x h1 h2 h3 h4 h5
        rw [h1, h5, Pi.add_apply, h2, h3]
        by_cases hx : x ∈ O
        · simp only [Set.indicator_of_mem hx, h4 hx, Pi.add_apply, Complex.ofReal_add]
        · simp [hx]
      map_smul' := fun c f => by
        apply Lp.ext
        have hm := fun (u : L2 O) =>
          ((memLp_indicator_iff_restrict hO.nullMeasurableSet).mpr (memLp_ofReal u)).coeFn_toLp
        filter_upwards [hm (c • f), hm f,
          (ae_restrict_iff' hO).mp (Lp.coeFn_smul c f),
          Lp.coeFn_smul c (((memLp_indicator_iff_restrict hO.nullMeasurableSet).mpr (memLp_ofReal f)).toLp (O.indicator fun x => (f x : ℂ)))]
          with x h1 h2 h3 h4
        rw [h1, RingHom.id_apply, h4, Pi.smul_apply, h2]
        by_cases hx : x ∈ O <;> simp [hx, h3, Complex.real_smul] }
    1 (fun f => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, one_mul]
      apply le_of_eq
      rw [Lp.norm_def, Lp.norm_def]
      congr 1
      have h1 := ((memLp_indicator_iff_restrict hO.nullMeasurableSet).mpr (memLp_ofReal f)).coeFn_toLp
      rw [eLpNorm_congr_ae (p := 2) h1, eLpNorm_indicator_eq_eLpNorm_restrict hO.nullMeasurableSet]
      refine eLpNorm_congr_norm_ae
        (Complex.continuous_ofReal.comp_aestronglyMeasurable (Lp.aestronglyMeasurable f))
        (Lp.aestronglyMeasurable f)
        (Eventually.of_forall fun x => by rw [Complex.norm_real]))

lemma extCL2_ae {n : ℕ} {O : Set (EuclideanSpace ℝ (Fin n))} (hO : MeasurableSet O) (f : L2 O) :
    ∀ᵐ x ∂volume, (extCL2 hO f : _ → ℂ) x = O.indicator (fun y => (f y : ℂ)) x := by
  unfold extCL2
  exact ((memLp_indicator_iff_restrict hO.nullMeasurableSet).mpr (memLp_ofReal f)).coeFn_toLp

lemma extCL2_norm_le {n : ℕ} {O : Set (EuclideanSpace ℝ (Fin n))} (hO : MeasurableSet O) (f : L2 O) :
    ‖extCL2 hO f‖ ≤ ‖f‖ := by
  have h1 := extCL2_ae hO f
  rw [Lp.norm_def, Lp.norm_def]
  refine le_of_eq ?_; congr 1
  rw [eLpNorm_congr_ae (p := 2) h1, eLpNorm_indicator_eq_eLpNorm_restrict hO.nullMeasurableSet]
  exact eLpNorm_congr_norm_ae
    (Complex.continuous_ofReal.comp_aestronglyMeasurable (Lp.aestronglyMeasurable f))
    (Lp.aestronglyMeasurable f)
    (Eventually.of_forall fun x => by rw [Complex.norm_real])

lemma extCL2_eq_toL2C_of_ae_zero_outside {n : ℕ} {O : Set (EuclideanSpace ℝ (Fin n))}
    (hO : MeasurableSet O) {u : L2R n} (hu : ∀ᵐ x ∂volume, x ∉ O → u x = 0) :
    extCL2 hO (restrictL2 O u) = toL2C u := by
  apply Lp.ext
  have hr : ∀ᵐ x ∂volume, x ∈ O → (restrictL2 O u : _ → ℝ) x = u x :=
    (ae_restrict_iff' hO).mp (restrictL2_ae (O := O) u)
  filter_upwards [extCL2_ae hO (restrictL2 O u), toL2C_ae u, hu, hr] with x h1 h2 h3 h4
  rw [h1, h2]
  by_cases hx : x ∈ O
  · simp [hx, h4 hx]
  · simp [hx, h3 hx]

/-- Helper: Fourier transform of `extCL2 hO f` agrees a.e. with the `L¹` Fourier integral
when `volume O < ⊤`. -/
lemma fourier_extCL2_ae {n : ℕ} {O : Set (EuclideanSpace ℝ (Fin n))}
    (hO : IsOpen O) (hO_fin : volume O < ⊤) (f : L2 O) :
    ∀ᵐ ν ∂volume, fL2 (extCL2 hO.measurableSet f) ν =
      ∫ x in O, Complex.exp ((-2 * Real.pi * inner ℝ x ν : ℝ) * Complex.I) * (f x : ℂ) := by
  have hO_meas : MeasurableSet O := hO.measurableSet
  have : IsFiniteMeasure (volume.restrict O) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hO_fin⟩
  -- Compare on every ball `B_k` by density of `C_c^∞(O; ℝ)` in `L²(O; ℝ)`.
  suffices hball : ∀ k : ℕ,
      ∀ᵐ ν ∂(volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (k : ℝ))),
        fL2 (extCL2 hO_meas f) ν =
          ∫ x in O, Complex.exp ((-2 * Real.pi * inner ℝ x ν : ℝ) * Complex.I) * (f x : ℂ) by
    have hcov : (Set.univ : Set (EuclideanSpace ℝ (Fin n))) =
        ⋃ k : ℕ, Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (k : ℝ) := by
      ext ν; simp only [Set.mem_univ, Set.mem_iUnion, Metric.mem_ball, dist_zero_right, true_iff]
      exact exists_nat_gt ‖ν‖
    have hu : ∀ᵐ ν ∂(volume.restrict (⋃ k : ℕ, Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (k : ℝ))),
        fL2 (extCL2 hO_meas f) ν =
          ∫ x in O, Complex.exp ((-2 * Real.pi * inner ℝ x ν : ℝ) * Complex.I) * (f x : ℂ) :=
      (MeasureTheory.ae_restrict_iUnion_iff _ _).mpr hball
    rwa [← hcov, Measure.restrict_univ] at hu
  intro k
  let Bk := Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (k : ℝ)
  have hBk_fin : volume Bk < ⊤ := measure_ball_lt_top
  let FI (u : L2 O) (ν : EuclideanSpace ℝ (Fin n)) : ℂ :=
    ∫ x in O, Complex.exp ((-2 * Real.pi * inner ℝ x ν : ℝ) * Complex.I) * (u x : ℂ)
  have hFI_bd : ∀ (u : L2 O) (ν : EuclideanSpace ℝ (Fin n)),
      ‖FI u ν‖ ≤ Real.sqrt (volume O).toReal * ‖u‖ := fun u ν => by
    have h1 : ‖FI u ν‖ ≤ ∫ x in O, ‖(u x : ℂ)‖ := by
      refine (norm_integral_le_integral_norm _).trans ?_
      refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
        (((Lp.memLp u).integrable one_le_two).norm.congr (Eventually.of_forall fun x => by simp))
        (Eventually.of_forall fun x => by
          dsimp only; rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul])
    have hcs : ∫ x in O, |u x| ≤ Real.sqrt (volume O).toReal * ‖u‖ := by
      have hu_a : MemLp (fun x => |u x|) 2 (volume.restrict O) := (Lp.memLp u).abs
      have h1_a : MemLp (fun _ : EuclideanSpace ℝ (Fin n) => (1 : ℝ)) 2 (volume.restrict O) :=
        memLp_const 1
      have hinner : ∫ x in O, |u x| =
          ⟪hu_a.toLp (fun x => |u x|), h1_a.toLp (fun _ => (1 : ℝ))⟫_ℝ := by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hu_a.coeFn_toLp, h1_a.coeFn_toLp] with x hx1 hx2
        rw [hx1, hx2]; simp
      have hnu : ‖hu_a.toLp (fun x => |u x|)‖ = ‖u‖ := by
        rw [norm_toLp_real_eq_sqrt hu_a]
        have hsq : ‖u‖ ^ 2 = ∫ x in O, |u x| ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, L2.inner_def]
          exact integral_congr_ae (Eventually.of_forall fun x => by simp [sq])
        exact (sq_eq_sq₀ (Real.sqrt_nonneg _) (norm_nonneg _)).mp
          ((Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)).trans hsq.symm)
      have hn1 : ‖h1_a.toLp (fun _ => (1 : ℝ))‖ = Real.sqrt (volume O).toReal := by
        rw [norm_toLp_real_eq_sqrt h1_a]; simp [Measure.real_def]
      calc ∫ x in O, |u x|
          = ⟪hu_a.toLp (fun x => |u x|), h1_a.toLp (fun _ => (1 : ℝ))⟫_ℝ := hinner
        _ ≤ ‖hu_a.toLp (fun x => |u x|)‖ * ‖h1_a.toLp (fun _ => (1 : ℝ))‖ :=
            real_inner_le_norm _ _
        _ = Real.sqrt (volume O).toReal * ‖u‖ := by rw [hnu, hn1, mul_comm]
    exact h1.trans ((le_of_eq (by simp)).trans hcs)
  have hFI_cont : ∀ u : L2 O, Continuous (FI u) := fun u => by
    refine continuous_of_dominated
      (bound := fun x => |u x|)
      (fun ν => ((by fun_prop : Continuous fun x => Complex.exp ((-2 * Real.pi * inner ℝ x ν : ℝ) * Complex.I)).aestronglyMeasurable).mul
        ((memLp_ofReal u).aestronglyMeasurable))
      (fun ν => Eventually.of_forall fun x => by
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs])
      (((Lp.memLp u).integrable one_le_two).norm)
      (Eventually.of_forall fun x => by fun_prop)
  have hFI_mem : ∀ u : L2 O, MemLp (FI u) 2 (volume.restrict Bk) := fun u => by
    have : IsFiniteMeasure (volume.restrict Bk) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hBk_fin⟩
    exact MemLp.of_bound (hFI_cont u).aestronglyMeasurable
      (Real.sqrt (volume O).toReal * ‖u‖) (Eventually.of_forall fun ν => hFI_bd u ν)
  let Lmap : L2 O →L[ℝ] Lp ℂ 2 (volume.restrict Bk) :=
    LinearMap.mkContinuous
      { toFun := fun u => ((Lp.memLp (fL2 (extCL2 hO_meas u))).mono_measure Measure.restrict_le_self).toLp _
        map_add' := fun u v => by
          apply Lp.ext
          have ha := fun (w : L2 O) =>
            ((Lp.memLp (fL2 (extCL2 hO_meas w))).mono_measure (Measure.restrict_le_self (s := Bk))).coeFn_toLp
          have hl : fL2 (extCL2 hO_meas (u + v)) = fL2 (extCL2 hO_meas u) + fL2 (extCL2 hO_meas v) := by
            rw [(extCL2 hO_meas).map_add]; exact (Lp.fourierTransformₗᵢ _ ℂ).map_add _ _
          filter_upwards [ha (u + v), ha u, ha v,
            ae_restrict_of_ae (Lp.coeFn_add (fL2 (extCL2 hO_meas u)) (fL2 (extCL2 hO_meas v))),
            Lp.coeFn_add
              (((Lp.memLp (fL2 (extCL2 hO_meas u))).mono_measure (Measure.restrict_le_self (s := Bk))).toLp _)
              (((Lp.memLp (fL2 (extCL2 hO_meas v))).mono_measure (Measure.restrict_le_self (s := Bk))).toLp _)]
            with ν h1 h2 h3 h4 h5
          rw [h1, h5, Pi.add_apply, h2, h3, hl, h4, Pi.add_apply]
        map_smul' := fun c u => by
          apply Lp.ext
          have ha := fun (w : L2 O) =>
            ((Lp.memLp (fL2 (extCL2 hO_meas w))).mono_measure (Measure.restrict_le_self (s := Bk))).coeFn_toLp
          have hl : fL2 (extCL2 hO_meas (c • u)) = (c : ℂ) • fL2 (extCL2 hO_meas u) := by
            rw [(extCL2 hO_meas).map_smul]
            have : c • extCL2 hO_meas u = (c : ℂ) • extCL2 hO_meas u := by
              apply Lp.ext
              filter_upwards [Lp.coeFn_smul c (extCL2 hO_meas u),
                Lp.coeFn_smul (c : ℂ) (extCL2 hO_meas u)] with x hx1 hx2
              rw [hx1, hx2]; simp [Complex.real_smul]
            rw [this]; exact (Lp.fourierTransformₗᵢ _ ℂ).map_smul (c : ℂ) _
          filter_upwards [ha (c • u), ha u,
            ae_restrict_of_ae (Lp.coeFn_smul (c : ℂ) (fL2 (extCL2 hO_meas u))),
            Lp.coeFn_smul c (((Lp.memLp (fL2 (extCL2 hO_meas u))).mono_measure (Measure.restrict_le_self (s := Bk))).toLp _)] with ν h1 h2 h3 h4
          rw [h1, hl, h3, RingHom.id_apply, h4]
          simp only [Pi.smul_apply, Complex.real_smul]
          congr 1; exact h2.symm }
      1 (fun u => by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, one_mul]
        rw [Lp.norm_def, Lp.norm_def]
        have h1 : eLpNorm (((Lp.memLp (fL2 (extCL2 hO_meas u))).mono_measure
            (Measure.restrict_le_self (s := Bk))).toLp _ : _ → ℂ) 2 (volume.restrict Bk) ≤
            eLpNorm (fL2 (extCL2 hO_meas u) : _ → ℂ) 2 volume := by
          rw [eLpNorm_congr_ae (p := 2) ((Lp.memLp _).mono_measure Measure.restrict_le_self).coeFn_toLp]
          exact eLpNorm_mono_measure _ Measure.restrict_le_self
        calc (eLpNorm _ 2 (volume.restrict Bk)).toReal
            ≤ (eLpNorm (fL2 (extCL2 hO_meas u) : _ → ℂ) 2 volume).toReal :=
              ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) h1
          _ = ‖fL2 (extCL2 hO_meas u)‖ := (Lp.norm_def _).symm
          _ = ‖extCL2 hO_meas u‖ := (Lp.fourierTransformₗᵢ _ ℂ).norm_map _
          _ ≤ ‖u‖ := extCL2_norm_le hO_meas u
          _ = (eLpNorm (u : _ → ℝ) 2 (volume.restrict O)).toReal := by
              rw [Lp.norm_def])
  let Rmap : L2 O →L[ℝ] Lp ℂ 2 (volume.restrict Bk) :=
    LinearMap.mkContinuous
      { toFun := fun u => (hFI_mem u).toLp (FI u)
        map_add' := fun u v => by
          apply Lp.ext
          filter_upwards [(hFI_mem (u + v)).coeFn_toLp, (hFI_mem u).coeFn_toLp,
            (hFI_mem v).coeFn_toLp,
            Lp.coeFn_add ((hFI_mem u).toLp (FI u)) ((hFI_mem v).toLp (FI v))] with ν h1 h2 h3 h4
          rw [h1, h4, Pi.add_apply, h2, h3]; unfold FI
          have hiu : Integrable (fun x => Complex.exp ((-2 * Real.pi * inner ℝ x ν : ℝ) * Complex.I) * (u x : ℂ)) (volume.restrict O) :=
            ((memLp_ofReal u).integrable one_le_two).bdd_mul (c := 1) (by fun_prop)
              (Eventually.of_forall fun _ => by rw [Complex.norm_exp_ofReal_mul_I])
          have hiv : Integrable (fun x => Complex.exp ((-2 * Real.pi * inner ℝ x ν : ℝ) * Complex.I) * (v x : ℂ)) (volume.restrict O) :=
            ((memLp_ofReal v).integrable one_le_two).bdd_mul (c := 1) (by fun_prop)
              (Eventually.of_forall fun _ => by rw [Complex.norm_exp_ofReal_mul_I])
          rw [← integral_add hiu hiv]
          refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_add u v] with x hx
          rw [hx, Pi.add_apply, Complex.ofReal_add, mul_add]
        map_smul' := fun c u => by
          apply Lp.ext
          filter_upwards [(hFI_mem (c • u)).coeFn_toLp, (hFI_mem u).coeFn_toLp,
            Lp.coeFn_smul c ((hFI_mem u).toLp (FI u))] with ν h1 h2 h3
          rw [h1, RingHom.id_apply, h3, Pi.smul_apply, h2]; unfold FI
          rw [show (c • ∫ x in O, _) = ∫ x in O, (c : ℂ) * _ by
            rw [Complex.real_smul, integral_const_mul]]
          refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_smul c u] with x hx
          simp [hx, mul_left_comm] }
      (Real.sqrt (volume O).toReal * Real.sqrt (volume Bk).toReal) (fun u => by
        simp only [LinearMap.coe_mk, AddHom.coe_mk]
        have hsq : ‖(hFI_mem u).toLp (FI u)‖ ^ 2 ≤
            (Real.sqrt (volume O).toReal * Real.sqrt (volume Bk).toReal * ‖u‖) ^ 2 := by
          have h1 : ‖(hFI_mem u).toLp (FI u)‖ ^ 2 = ∫ ν in Bk, ‖FI u ν‖ ^ 2 := by
            rw [Lp.norm_def, eLpNorm_congr_ae (hFI_mem u).coeFn_toLp,
              eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
                (hFI_cont u).aestronglyMeasurable]
            simp only [ENNReal.toReal_ofNat]
            rw [← ENNReal.toReal_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ENNReal.toReal_nonneg]
            norm_num
            rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => sq_nonneg _)
              ((hFI_cont u).norm.pow 2).aestronglyMeasurable]
            congr 1; refine lintegral_congr fun ν => ?_
            rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _) 2]
          rw [h1]
          calc ∫ ν in Bk, ‖FI u ν‖ ^ 2
              ≤ ∫ ν in Bk, (Real.sqrt (volume O).toReal * ‖u‖) ^ 2 := by
                refine integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
                  (integrableOn_const (hs := hBk_fin.ne) (C := (Real.sqrt (volume O).toReal * ‖u‖) ^ 2))
                  (Eventually.of_forall fun ν => pow_le_pow_left₀ (norm_nonneg _) (hFI_bd u ν) 2)
            _ = (volume Bk).toReal * (Real.sqrt (volume O).toReal * ‖u‖) ^ 2 := by
                simp [Measure.real_def]
            _ = (Real.sqrt (volume O).toReal * Real.sqrt (volume Bk).toReal * ‖u‖) ^ 2 := by
                rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg,
                  Real.sq_sqrt ENNReal.toReal_nonneg]; ring
        have hnn : 0 ≤ Real.sqrt (volume O).toReal * Real.sqrt (volume Bk).toReal * ‖u‖ :=
          by positivity
        nlinarith [norm_nonneg ((hFI_mem u).toLp (FI u)), hnn])
  -- Show `Lmap = Rmap` by verifying `(Lmap - Rmap) = 0` on the dense subspace of smooth tests!
  have hker : ∀ u : L2 O, Lmap u = Rmap u := by
    let S : Submodule ℝ (L2 O) := (Lmap - Rmap).ker
    have hS_closed : IsClosed (S : Set (L2 O)) :=
      isClosed_eq (Lmap - Rmap).continuous continuous_const
    have hS_orth : Sᗮ = ⊥ := by
      rw [eq_bot_iff]; intro h hh
      refine ae_eq_zero_of_orthogonal_test hO hO_fin fun φ hφ => ?_
      have hφ_mem : MemLp φ 2 (volume.restrict O) :=
        (hφ.1.continuous.memLp_of_hasCompactSupport hφ.2.1).mono_measure Measure.restrict_le_self
      let uφ : L2 O := hφ_mem.toLp φ
      have huφ_S : uφ ∈ S := by
        change (Lmap - Rmap) uφ = 0
        refine sub_eq_zero.mpr ?_
        let φC : EuclideanSpace ℝ (Fin n) → ℂ := fun x => (φ x : ℂ)
        let sφ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
          (HasCompactSupport.comp_left (g := Complex.ofReal) hφ.2.1 Complex.ofReal_zero).toSchwartzMap
            (Complex.ofRealCLM.contDiff.comp hφ.1)
        have hext : extCL2 hO_meas uφ = sφ.toLp 2 := by
          apply Lp.ext
          have h1 := extCL2_ae hO_meas uφ
          have h2 := (ae_restrict_iff' hO_meas).mp hφ_mem.coeFn_toLp
          filter_upwards [h1, h2, sφ.coeFn_toLp 2] with x hx1 hx2 hx3
          rw [hx1, hx3]
          by_cases hxO : x ∈ O
          · rw [Set.indicator_of_mem hxO, hx2 hxO]
            change (φ x : ℂ) = sφ x; rfl
          · have hφ0 : φ x = 0 := by
              by_contra hne; exact hxO (hφ.2.2 (subset_tsupport φ (Function.mem_support.mpr hne)))
            simp only [Set.indicator_of_notMem hxO]
            change (0 : ℂ) = (φ x : ℂ)
            simp [hφ0]
        apply Lp.ext
        filter_upwards [((Lp.memLp (fL2 (extCL2 hO_meas uφ))).mono_measure
            (Measure.restrict_le_self (s := Bk))).coeFn_toLp,
          (hFI_mem uφ).coeFn_toLp,
          ae_restrict_of_ae ((𝓕 sφ).coeFn_toLp 2 volume)] with ν h1 h2 h3
        change (((Lp.memLp (fL2 (extCL2 hO_meas uφ))).mono_measure (Measure.restrict_le_self (s := Bk))).toLp _ : _ → ℂ) ν =
          ((hFI_mem uφ).toLp (FI uφ) : _ → ℂ) ν
        rw [h1, h2, hext, show fL2 (sφ.toLp 2 volume) = (𝓕 sφ).toLp 2 volume from
          SchwartzMap.toLp_fourier_eq sφ, h3]
        change 𝓕 (sφ : _ → ℂ) ν = FI uφ ν
        rw [Real.fourier_eq']
        unfold FI
        have hcongr : ∫ x in O, Complex.exp ((-2 * Real.pi * inner ℝ x ν : ℝ) * Complex.I) * (uφ x : ℂ) =
            ∫ x in O, Complex.exp ((-2 * Real.pi * inner ℝ x ν : ℝ) * Complex.I) * φC x := by
          refine integral_congr_ae ?_
          filter_upwards [hφ_mem.coeFn_toLp] with x hx
          rw [show uφ x = φ x from hx]
        rw [hcongr, ← setIntegral_eq_integral_of_forall_compl_eq_zero fun x hxO => by
          have hφ0 : φ x = 0 := by
            by_contra hne; exact hxO (hφ.2.2 (subset_tsupport φ (Function.mem_support.mpr hne)))
          have hs0 : sφ x = 0 := by change (φ x : ℂ) = 0; simp [hφ0]
          simp [hs0]]
        exact integral_congr_ae (Eventually.of_forall fun x => by dsimp only; rw [smul_eq_mul]; rfl)
      have horth := (Submodule.mem_orthogonal _ _).mp hh uφ huφ_S
      rw [L2.inner_def] at horth
      rw [← horth]
      refine integral_congr_ae ?_
      filter_upwards [hφ_mem.coeFn_toLp] with x hx; rw [hx]; simp [mul_comm]
    have : CompleteSpace S := hS_closed.completeSpace_coe
    have htop : S = ⊤ := (Submodule.orthogonal_eq_bot_iff.mp hS_orth)
    intro u
    have hu : u ∈ S := by rw [htop]; trivial
    exact sub_eq_zero.mp (LinearMap.mem_ker.mp hu)
  filter_upwards [((Lp.memLp (fL2 (extCL2 hO_meas f))).mono_measure
      (Measure.restrict_le_self (s := Bk))).coeFn_toLp,
    (hFI_mem f).coeFn_toLp, Lp.ext_iff.mp (hker f)] with ν h1 h2 h3
  exact h1.symm.trans (h3.trans h2)

set_option maxHeartbeats 800000 in
/-- **Compactness of `J : H¹₀(O) → L²(O)` (`lem:compact`).** -/
theorem projH10_isCompact {n : ℕ} {O : Set (EuclideanSpace ℝ (Fin n))}
    (hO : IsOpen O) (hO_fin : volume O < ⊤) :
    IsCompactOperator (projH10 n O) := by
  classical
  have hO_meas : MeasurableSet O := hO.measurableSet
  haveI : IsFiniteMeasure (volume.restrict O) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hO_fin⟩
  change IsCompactOperator (projH10 n O : H10Space n O →ₗ[ℝ] L2 O)
  rw [isCompactOperator_iff_isCompact_closure_image_closedBall (projH10 n O : H10Space n O →ₗ[ℝ] L2 O) zero_lt_one]
  refine isCompact_iff_totallyBounded_isComplete.mpr ⟨totallyBounded_closure.mpr ?_, isClosed_closure.isComplete⟩
  rw [Metric.totallyBounded_iff]
  intro ε hε
  set R : ℝ := max 1 (4 / (2 * Real.pi * ε))
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have htail_bd : 1 / (2 * Real.pi * R) ≤ ε / 4 := by
    have h1 : 4 / (2 * Real.pi * ε) ≤ R := le_max_right _ _
    have h2 : 4 ≤ R * (2 * Real.pi * ε) := (div_le_iff₀ (by positivity [Real.pi_pos])).mp h1
    exact (div_le_iff₀ (by positivity [Real.pi_pos])).mpr (by linarith)
  let BR : Set (EuclideanSpace ℝ (Fin n)) := Metric.ball 0 R
  have hBR_meas : MeasurableSet BR := Metric.isOpen_ball.measurableSet
  have hBR_fin : volume BR < ⊤ := measure_ball_lt_top
  haveI : IsFiniteMeasure (volume.restrict BR) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hBR_fin⟩
  -- Truncated Fourier operator `F_R : L2 O →L[ℝ] Lp ℂ 2 (volume.restrict BR)`.
  let FR : L2 O →L[ℝ] Lp ℂ 2 (volume.restrict BR) :=
    LinearMap.mkContinuous
      { toFun := fun f =>
          ((Lp.memLp (𝓕 (extCL2 hO_meas f))).mono_measure Measure.restrict_le_self).toLp _
        map_add' := fun f g => by
          apply Lp.ext
          have ha := fun (w : L2 O) =>
            ((Lp.memLp (𝓕 (extCL2 hO_meas w))).mono_measure (Measure.restrict_le_self (s := BR))).coeFn_toLp
          have hl : 𝓕 (extCL2 hO_meas (f + g)) = 𝓕 (extCL2 hO_meas f) + 𝓕 (extCL2 hO_meas g) := by
            rw [(extCL2 hO_meas).map_add]; exact (Lp.fourierTransformₗᵢ _ ℂ).map_add _ _
          filter_upwards [ha (f + g), ha f, ha g,
            ae_restrict_of_ae (Lp.coeFn_add (𝓕 (extCL2 hO_meas f)) (𝓕 (extCL2 hO_meas g))),
            Lp.coeFn_add
              (((Lp.memLp (𝓕 (extCL2 hO_meas f))).mono_measure (Measure.restrict_le_self (s := BR))).toLp _)
              (((Lp.memLp (𝓕 (extCL2 hO_meas g))).mono_measure (Measure.restrict_le_self (s := BR))).toLp _)]
            with ν h1 h2 h3 h4 h5
          rw [h1, h5, Pi.add_apply, h2, h3, hl, h4, Pi.add_apply]
        map_smul' := fun c f => by
          apply Lp.ext
          have ha := fun (w : L2 O) =>
            ((Lp.memLp (𝓕 (extCL2 hO_meas w))).mono_measure (Measure.restrict_le_self (s := BR))).coeFn_toLp
          have hl : 𝓕 (extCL2 hO_meas (c • f)) = (c : ℂ) • 𝓕 (extCL2 hO_meas f) := by
            rw [(extCL2 hO_meas).map_smul]
            have : c • extCL2 hO_meas f = (c : ℂ) • extCL2 hO_meas f := by
              apply Lp.ext
              filter_upwards [Lp.coeFn_smul c (extCL2 hO_meas f),
                Lp.coeFn_smul (c : ℂ) (extCL2 hO_meas f)] with x hx1 hx2
              rw [hx1, hx2]; simp [Complex.real_smul]
            rw [this]; exact (Lp.fourierTransformₗᵢ _ ℂ).map_smul (c : ℂ) _
          filter_upwards [ha (c • f), ha f,
            ae_restrict_of_ae (Lp.coeFn_smul (c : ℂ) (𝓕 (extCL2 hO_meas f))),
            Lp.coeFn_smul c (((Lp.memLp (𝓕 (extCL2 hO_meas f))).mono_measure (Measure.restrict_le_self (s := BR))).toLp _)]
            with ν h1 h2 h3 h4
          rw [h1, hl, h3, RingHom.id_apply, h4]
          simp only [Pi.smul_apply, Complex.real_smul]
          congr 1; exact h2.symm }
      1 (fun f => by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, one_mul]
        rw [Lp.norm_def, Lp.norm_def]
        refine (ENNReal.toReal_mono (Lp.eLpNorm_ne_top (𝓕 (extCL2 hO_meas f))) ?_).trans ?_
        · rw [eLpNorm_congr_ae ((Lp.memLp (𝓕 (extCL2 hO_meas f))).mono_measure Measure.restrict_le_self).coeFn_toLp]
          exact eLpNorm_mono_measure _ Measure.restrict_le_self
        · rw [← Lp.norm_def, Lp.norm_fourier_eq]
          exact (extCL2 hO_meas).le_of_opNorm_le
            (LinearMap.mkContinuous_norm_le _ zero_le_one _) f |>.trans_eq (one_mul _))
  -- Back-projection `backR : Lp ℂ 2 (volume.restrict BR) →L[ℝ] L2 O`, `h ↦ Re ((𝓕⁻ (ext_BR h))|_O)`.
  let extBR : Lp ℂ 2 (volume.restrict BR) →L[ℝ] L2C n :=
    LinearMap.mkContinuous
      { toFun := fun h =>
          ((memLp_indicator_iff_restrict hBR_meas.nullMeasurableSet).mpr (Lp.memLp h)).toLp (BR.indicator h)
        map_add' := fun h1 h2 => by
          apply Lp.ext
          have hm := fun (w : Lp ℂ 2 (volume.restrict BR)) =>
            ((memLp_indicator_iff_restrict hBR_meas.nullMeasurableSet).mpr (Lp.memLp w)).coeFn_toLp
          filter_upwards [hm (h1 + h2), hm h1, hm h2,
            (ae_restrict_iff' hBR_meas).mp (Lp.coeFn_add h1 h2),
            Lp.coeFn_add
              (((memLp_indicator_iff_restrict hBR_meas.nullMeasurableSet).mpr (Lp.memLp h1)).toLp (BR.indicator h1))
              (((memLp_indicator_iff_restrict hBR_meas.nullMeasurableSet).mpr (Lp.memLp h2)).toLp (BR.indicator h2))]
            with ν a b c d e
          rw [a, e, Pi.add_apply, b, c]
          by_cases hν : ν ∈ BR
          · rw [Set.indicator_of_mem hν, Set.indicator_of_mem hν, Set.indicator_of_mem hν, d hν, Pi.add_apply]
          · simp [hν]
        map_smul' := fun c h => by
          apply Lp.ext
          have hm := fun (w : Lp ℂ 2 (volume.restrict BR)) =>
            ((memLp_indicator_iff_restrict hBR_meas.nullMeasurableSet).mpr (Lp.memLp w)).coeFn_toLp
          filter_upwards [hm (c • h), hm h,
            (ae_restrict_iff' hBR_meas).mp (Lp.coeFn_smul c h),
            Lp.coeFn_smul c (((memLp_indicator_iff_restrict hBR_meas.nullMeasurableSet).mpr (Lp.memLp h)).toLp (BR.indicator h))]
            with ν a b d e
          rw [a, RingHom.id_apply, e, Pi.smul_apply, b]
          by_cases hν : ν ∈ BR
          · rw [Set.indicator_of_mem hν, Set.indicator_of_mem hν, d hν, Pi.smul_apply]
          · simp [hν] }
      1 (fun h => by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, one_mul]
        apply le_of_eq; rw [Lp.norm_def, Lp.norm_def]; congr 1
        rw [eLpNorm_congr_ae ((memLp_indicator_iff_restrict hBR_meas.nullMeasurableSet).mpr (Lp.memLp h)).coeFn_toLp,
          eLpNorm_indicator_eq_eLpNorm_restrict hBR_meas.nullMeasurableSet])
  have hmem_re : ∀ g : L2C n, MemLp (fun x => (g x).re) 2 (volume.restrict O) := fun g =>
    ((Lp.memLp g).mono_measure Measure.restrict_le_self).norm.mono
      (Complex.continuous_re.comp_aestronglyMeasurable
        ((Lp.aestronglyMeasurable g).mono_measure Measure.restrict_le_self))
      (Eventually.of_forall fun x => by
        simpa [Real.norm_eq_abs] using Complex.abs_re_le_norm (g x))
  let reO : L2C n →L[ℝ] L2 O :=
    LinearMap.mkContinuous
      { toFun := fun g => (hmem_re g).toLp (fun x => (g x).re)
        map_add' := fun g1 g2 => by
          apply Lp.ext
          filter_upwards [(hmem_re (g1 + g2)).coeFn_toLp, (hmem_re g1).coeFn_toLp,
            (hmem_re g2).coeFn_toLp, ae_restrict_of_ae (Lp.coeFn_add g1 g2),
            Lp.coeFn_add ((hmem_re g1).toLp _) ((hmem_re g2).toLp _)] with x a b c d e
          rw [a, e, Pi.add_apply, b, c, d]; simp
        map_smul' := fun c g => by
          apply Lp.ext
          filter_upwards [(hmem_re (c • g)).coeFn_toLp, (hmem_re g).coeFn_toLp,
            ae_restrict_of_ae (Lp.coeFn_smul c g),
            Lp.coeFn_smul c ((hmem_re g).toLp _)] with x a b d e
          rw [a, RingHom.id_apply, e, Pi.smul_apply, b, d]; simp }
      1 (fun g => by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, one_mul]
        rw [Lp.norm_def, Lp.norm_def]
        refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top g) ?_
        rw [eLpNorm_congr_ae (hmem_re g).coeFn_toLp]
        refine (eLpNorm_mono_ae (hmem_re g).aestronglyMeasurable
          (Eventually.of_forall fun x => by
            simpa [Real.norm_eq_abs] using Complex.abs_re_le_norm (g x))).trans
          (eLpNorm_mono_measure (g : _ → ℂ) Measure.restrict_le_self))
  let finvCLM : L2C n →L[ℝ] L2C n :=
    LinearMap.mkContinuous
      { toFun := fun g => 𝓕⁻ g
        map_add' := fun g1 g2 => (Lp.fourierTransformₗᵢ _ ℂ).symm.map_add g1 g2
        map_smul' := fun c g => by
          have := (Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin n)) ℂ).symm.map_smul (c : ℂ) g
          have h1 : c • g = (c : ℂ) • g := by
            apply Lp.ext
            filter_upwards [Lp.coeFn_smul c g, Lp.coeFn_smul (c : ℂ) g] with x hx1 hx2
            rw [hx1, hx2]; simp [Complex.real_smul]
          have h2 : c • 𝓕⁻ g = (c : ℂ) • 𝓕⁻ g := by
            apply Lp.ext
            filter_upwards [Lp.coeFn_smul c (𝓕⁻ g), Lp.coeFn_smul (c : ℂ) (𝓕⁻ g)] with x hx1 hx2
            rw [hx1, hx2]; simp [Complex.real_smul]
          rw [RingHom.id_apply, h1, h2]; exact this }
      1 (fun g => by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, one_mul]
        exact ((Lp.fourierTransformₗᵢ _ ℂ).symm.norm_map g).le)
  let backR : Lp ℂ 2 (volume.restrict BR) →L[ℝ] L2 O := reO.comp (finvCLM.comp extBR)
  have hbackR_norm : ∀ h : Lp ℂ 2 (volume.restrict BR), ‖backR h‖ ≤ ‖h‖ := fun h => by
    have h1 : ‖reO (finvCLM (extBR h))‖ ≤ ‖finvCLM (extBR h)‖ :=
      reO.le_of_opNorm_le (LinearMap.mkContinuous_norm_le _ zero_le_one _) _ |>.trans_eq (one_mul _)
    have h2 : ‖finvCLM (extBR h)‖ ≤ ‖extBR h‖ :=
      finvCLM.le_of_opNorm_le (LinearMap.mkContinuous_norm_le _ zero_le_one _) _ |>.trans_eq (one_mul _)
    have h3 : ‖extBR h‖ ≤ ‖h‖ :=
      extBR.le_of_opNorm_le (LinearMap.mkContinuous_norm_le _ zero_le_one _) _ |>.trans_eq (one_mul _)
    exact h1.trans (h2.trans h3)
  -- Tail estimate: `‖projH10 v - backR (FR (projH10 v))‖ ≤ (ε / 4) * ‖v‖`.
  have htail : ∀ v : H10Space n O,
      ‖projH10 n O v - backR (FR (projH10 n O v))‖ ≤ (ε / 4) * ‖v‖ := fun v => by
    have h1 : extCL2 hO_meas (projH10 n O v) = toL2C v.1.fst :=
      extCL2_eq_toL2C_of_ae_zero_outside hO_meas
        ((ae_restrict_iff' hO_meas.compl).mp (isH10_ae_zero_outside hO v.2).1)
    have hre_id : reO (finvCLM (𝓕 (toL2C v.1.fst))) = projH10 n O v := by
      have hinv : finvCLM (𝓕 (toL2C v.1.fst)) = toL2C v.1.fst :=
        (Lp.fourierTransformₗᵢ _ ℂ).symm_apply_apply _
      rw [hinv]; apply Lp.ext
      filter_upwards [(hmem_re (toL2C v.1.fst)).coeFn_toLp,
        ae_restrict_of_ae (toL2C_ae v.1.fst), restrictL2_ae (O := O) v.1.fst] with x hx1 hx2 hx3
      change ((hmem_re (toL2C v.1.fst)).toLp _ : _ → ℝ) x = ((restrictL2 O v.1.fst) : _ → ℝ) x
      rw [hx1, hx2, hx3]; simp
    have hsub_back : reO (finvCLM (𝓕 (toL2C v.1.fst) - extBR (FR (projH10 n O v)))) =
        reO (finvCLM (𝓕 (toL2C v.1.fst))) - reO (finvCLM (extBR (FR (projH10 n O v)))) :=
      (congrArg reO (finvCLM.map_sub (𝓕 (toL2C v.1.fst)) (extBR (FR (projH10 n O v))))).trans
        (reO.map_sub _ _)
    have hdiff_eq : projH10 n O v - backR (FR (projH10 n O v)) =
        reO (finvCLM (𝓕 (toL2C v.1.fst) - extBR (FR (projH10 n O v)))) := by
      have hback : backR (FR (projH10 n O v)) = reO (finvCLM (extBR (FR (projH10 n O v)))) :=
        ContinuousLinearMap.comp_apply _ _ _
      exact (congrArg₂ Sub.sub hre_id.symm hback).trans hsub_back.symm
    rw [hdiff_eq]
    have hbd1 : ‖reO (finvCLM (𝓕 (toL2C v.1.fst) - extBR (FR (projH10 n O v))))‖ ≤
        ‖𝓕 (toL2C v.1.fst) - extBR (FR (projH10 n O v))‖ :=
      (reO.le_of_opNorm_le (LinearMap.mkContinuous_norm_le _ zero_le_one _) _).trans
        (by rw [one_mul]; exact (finvCLM.le_of_opNorm_le
          (LinearMap.mkContinuous_norm_le _ zero_le_one _) _).trans_eq (one_mul _))
    have hsq_tail : ‖(Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin n)) ℂ) (toL2C v.1.fst) -
        extBR (FR (projH10 n O v))‖ ^ 2 ≤
        (1 / (2 * Real.pi * R)) ^ 2 * ‖v‖ ^ 2 := by
      let F2 := Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin n)) ℂ
      let yFR : Lp ℂ 2 (volume.restrict BR) := FR (projH10 n O v)
      let f1 : L2C n := F2 (toL2C v.1.fst)
      let f2 : L2C n := extBR yFR
      have hae_sub : ∀ᵐ ν ∂volume,
          ‖(f1 - f2 : _ → ℂ) ν‖ ^ 2 ≤
            (1 / (2 * Real.pi * R)) ^ 2 *
              ((2 * Real.pi) ^ 2 * ‖ν‖ ^ 2 * ‖(f1 : _ → ℂ) ν‖ ^ 2) := by
        have hm1 : (f2 : _ → ℂ) =ᵐ[volume] BR.indicator (yFR : _ → ℂ) :=
          ((memLp_indicator_iff_restrict hBR_meas.nullMeasurableSet).mpr
            (Lp.memLp yFR)).coeFn_toLp
        have hm2 : ∀ᵐ ν ∂volume, ν ∈ BR → (yFR : _ → ℂ) ν = (f1 : _ → ℂ) ν := by
          have h := (ae_restrict_iff' hBR_meas).mp
            (((Lp.memLp (F2 (extCL2 hO_meas (projH10 n O v)))).mono_measure
              (Measure.restrict_le_self (s := BR))).coeFn_toLp)
          filter_upwards [h] with ν hν hmem
          have heqF : F2 (extCL2 hO_meas (projH10 n O v)) = f1 := congrArg F2 h1
          change ((Lp.memLp (F2 (extCL2 hO_meas (projH10 n O v)))).mono_measure
            (Measure.restrict_le_self (s := BR))).toLp _ ν = f1 ν
          exact (hν hmem).trans (by rw [heqF])
        filter_upwards [Lp.coeFn_sub f1 f2, hm1, hm2] with ν hsub hBR_ae hFR_ae
        rw [hsub, Pi.sub_apply, hBR_ae]
        by_cases hν : ν ∈ BR
        · rw [Set.indicator_of_mem hν, hFR_ae hν, sub_self, norm_zero, zero_pow two_ne_zero]
          positivity
        · rw [Set.indicator_of_notMem hν, sub_zero]
          have hgeR : R ≤ ‖ν‖ := by
            simpa [BR, Metric.mem_ball, dist_zero_right, not_lt] using hν
          have hfac : 1 ≤ (1 / (2 * Real.pi * R)) ^ 2 * ((2 * Real.pi) ^ 2 * ‖ν‖ ^ 2) := by
            have hR2 : R ^ 2 ≤ ‖ν‖ ^ 2 := pow_le_pow_left₀ hR_pos.le hgeR 2
            have heq : (1 / (2 * Real.pi * R)) ^ 2 * ((2 * Real.pi) ^ 2 * ‖ν‖ ^ 2) =
                ‖ν‖ ^ 2 / R ^ 2 := by field_simp [Real.pi_pos.ne', hR_pos.ne']
            rw [heq]; exact (one_le_div (sq_pos_of_pos hR_pos)).mpr hR2
          nlinarith [sq_nonneg ‖(f1 : _ → ℂ) ν‖]
      have hLHS : ‖f1 - f2‖ ^ 2 = ∫ ν, ‖(f1 - f2 : _ → ℂ) ν‖ ^ 2 := by
        let d : L2C n := f1 - f2
        change ‖d‖ ^ 2 = ∫ ν, ‖(d : _ → ℂ) ν‖ ^ 2
        rw [Lp.norm_def, eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top]
        simp only [ENNReal.toReal_ofNat]
        rw [← ENNReal.toReal_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ENNReal.toReal_nonneg]
        norm_num
        have hlin2 : (∫⁻ ν, ‖(d : _ → ℂ) ν‖ₑ ^ (2 : ℝ)) =
            ∫⁻ ν, ENNReal.ofReal (‖(d : _ → ℂ) ν‖ ^ 2) :=
          lintegral_congr fun ν => by
            rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast,
              eNorm_eq_nnNorm, ← ENNReal.ofReal_coe_nnreal, coe_nnNorm]
            exact (ENNReal.ofReal_pow (norm_nonneg _) 2).symm
        have hint_eq := integral_eq_lintegral_of_nonneg_ae (μ := volume)
          (Eventually.of_forall fun ν => sq_nonneg ‖(d : _ → ℂ) ν‖)
          (((Lp.aestronglyMeasurable d).norm).pow 2)
        rw [hint_eq, ← hlin2]
        · exact congrArg ENNReal.toReal (lintegral_congr fun ν => by norm_cast)
        · exact Lp.aestronglyMeasurable d
      have hRHS_int : Integrable (fun ν =>
          (2 * Real.pi) ^ 2 * ‖ν‖ ^ 2 * ‖(F2 (toL2C v.1.fst) : _ → ℂ) ν‖ ^ 2) := by
        have heq : (fun ν => (2 * Real.pi) ^ 2 * ‖ν‖ ^ 2 * ‖(F2 (toL2C v.1.fst) : _ → ℂ) ν‖ ^ 2) =
            ∑ j : Fin n, fun ν => (2 * Real.pi) ^ 2 * (ν j) ^ 2 * ‖(F2 (toL2C v.1.fst) : _ → ℂ) ν‖ ^ 2 := by
          ext ν; have hnsq : ‖ν‖ ^ 2 = ∑ j : Fin n, (ν j) ^ 2 := by
            rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
            simp [Real.norm_eq_abs, sq_abs]
          rw [hnsq, Finset.mul_sum, Finset.sum_mul, Finset.sum_apply]
        rw [heq]
        refine Finset.sum_induction _ (fun f => Integrable f volume)
          (fun _ _ h1 h2 => h1.add h2)
          (integrable_zero (EuclideanSpace ℝ (Fin n)) ℝ volume) ?_
        intro j _
        refine ((Lp.memLp (F2 (toL2C (v.1.snd j)))).norm.integrable_sq).congr ?_
        filter_upwards [fourier_weak_deriv v.2 j] with ν hν
        change ‖(fL2 (toL2C (v.1.1.2.ofLp j)) : _ → ℂ) ν‖ ^ 2 =
          (2 * Real.pi) ^ 2 * ν.ofLp j ^ 2 * ‖(fL2 (toL2C v.1.1.1) : _ → ℂ) ν‖ ^ 2
        rw [hν, norm_mul, mul_pow]
        simp only [norm_mul, Complex.norm_ofNat, Complex.norm_real, Complex.norm_I, mul_one,
          Real.norm_eq_abs, abs_of_pos Real.pi_pos]
        rw [mul_pow, mul_pow, sq_abs]
      have hsum_le : ∑ j : Fin n, ‖v.1.snd j‖ ^ 2 ≤ ‖v‖ ^ 2 := by
        have h1 : ‖v.1.snd‖ ^ 2 = ∑ j : Fin n, ‖v.1.snd j‖ ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2]
        have h2 : ‖v.1‖ ^ 2 = ‖v.1.fst‖ ^ 2 + ‖v.1.snd‖ ^ 2 := by
          rw [WithLp.prod_norm_sq_eq_of_L2]
        change _ ≤ ‖v.1‖ ^ 2; linarith [sq_nonneg ‖v.1.fst‖]
      calc ‖F2 (toL2C v.1.fst) - extBR (FR (projH10 n O v))‖ ^ 2
          = ∫ ν, ‖(F2 (toL2C v.1.fst) - extBR (FR (projH10 n O v)) : _ → ℂ) ν‖ ^ 2 := hLHS
        _ ≤ ∫ ν, (1 / (2 * Real.pi * R)) ^ 2 *
              ((2 * Real.pi) ^ 2 * ‖ν‖ ^ 2 * ‖(F2 (toL2C v.1.fst) : _ → ℂ) ν‖ ^ 2) :=
            integral_mono_ae ((Lp.memLp _).norm.integrable_sq) (hRHS_int.const_mul _) hae_sub
        _ = (1 / (2 * Real.pi * R)) ^ 2 * ∑ j : Fin n, ‖v.1.snd j‖ ^ 2 := by
            rw [integral_const_mul]
            exact congrArg ((1 / (2 * Real.pi * R)) ^ 2 * ·) (dirichlet_energy_eq_fourier v.2).symm
        _ ≤ (1 / (2 * Real.pi * R)) ^ 2 * ‖v‖ ^ 2 :=
            mul_le_mul_of_nonneg_left hsum_le (sq_nonneg _)
    let F2 := Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin n)) ℂ
    have hbd2 : ‖F2 (toL2C v.1.fst) - extBR (FR (projH10 n O v))‖ ≤
        (1 / (2 * Real.pi * R)) * ‖v‖ := by
      nlinarith [norm_nonneg (F2 (toL2C v.1.fst) - extBR (FR (projH10 n O v))),
        norm_nonneg v, show 0 ≤ 1 / (2 * Real.pi * R) by positivity [Real.pi_pos],
        mul_nonneg (show 0 ≤ 1 / (2 * Real.pi * R) by positivity [Real.pi_pos]) (norm_nonneg v)]
    exact hbd1.trans (hbd2.trans (mul_le_mul_of_nonneg_right htail_bd (norm_nonneg v)))
  -- Hilbert–Schmidt finite-rank approximation of `FR : L2 O →L[ℝ] Lp ℂ 2 (volume.restrict BR)`.
  obtain ⟨ι, b, _⟩ := exists_hilbertBasis ℝ (L2 O)
  have hHS_fin : ∀ s : Finset ι, ∑ k ∈ s, ‖FR (b k)‖ ^ 2 ≤ (volume O).toReal * (volume BR).toReal := by
    intro s
    have hnorm_sq : ∀ k : ι, ‖FR (b k)‖ ^ 2 =
        ∫ ν in BR, ‖∫ x in O, Complex.exp (↑(-2 * Real.pi * inner ℝ x ν) * Complex.I) * (b k x : ℂ)‖ ^ 2 :=
      fun k => by
        rw [Lp.norm_def, eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top]
        simp only [ENNReal.toReal_ofNat]
        rw [← ENNReal.toReal_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ENNReal.toReal_nonneg]
        rw [show (1 : ℝ) / 2 * ((2 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
        have hae := ae_restrict_of_ae (s := BR) (fourier_extCL2_ae hO hO_fin (b k))
        have hcoe := ((Lp.memLp (𝓕 (extCL2 hO_meas (b k)))).mono_measure
          (Measure.restrict_le_self (s := BR))).coeFn_toLp
        have hcongr_l : (∫⁻ ν in BR, ‖(FR (b k) : _ → ℂ) ν‖ₑ ^ (2 : ℝ)) =
            ∫⁻ ν in BR, ENNReal.ofReal (‖(FR (b k) : _ → ℂ) ν‖ ^ 2) :=
          lintegral_congr fun ν => by
            rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast,
              eNorm_eq_nnNorm, ← ENNReal.ofReal_coe_nnreal, coe_nnNorm]
            exact (ENNReal.ofReal_pow (norm_nonneg _) 2).symm
        have hcongr_r : ∫ ν in BR, ‖(FR (b k) : _ → ℂ) ν‖ ^ 2 =
            ∫ ν in BR, ‖∫ x in O, Complex.exp (↑(-2 * Real.pi * inner ℝ x ν) * Complex.I) * (b k x : ℂ)‖ ^ 2 := by
          refine integral_congr_ae ?_
          filter_upwards [hcoe, hae] with ν h1 h2
          exact congrArg (fun z : ℂ => ‖z‖ ^ 2) (h1.trans h2)
        rw [← hcongr_r, integral_eq_lintegral_of_nonneg_ae
          (Eventually.of_forall fun ν => sq_nonneg _) (((Lp.aestronglyMeasurable (FR (b k))).norm).pow 2),
          ← hcongr_l]
        exact Lp.aestronglyMeasurable (FR (b k))
    have hsum_eq : ∑ k ∈ s, ‖FR (b k)‖ ^ 2 =
        ∑ k ∈ s, ∫ ν in BR, ‖∫ x in O, Complex.exp (↑(-2 * Real.pi * inner ℝ x ν) * Complex.I) * (b k x : ℂ)‖ ^ 2 :=
      Finset.sum_congr rfl fun k _ => hnorm_sq k
    rw [hsum_eq]
    have hint_k : ∀ k : ι, IntegrableOn (fun ν =>
        ‖∫ x in O, Complex.exp (↑(-2 * Real.pi * inner ℝ x ν) * Complex.I) * (b k x : ℂ)‖ ^ 2) BR volume :=
      fun k => by
        have h1 : IntegrableOn (fun ν => ‖(FR (b k) : _ → ℂ) ν‖ ^ 2) BR volume :=
          (Lp.memLp (FR (b k))).norm.integrable_sq
        refine h1.congr ?_
        filter_upwards [((Lp.memLp (𝓕 (extCL2 hO_meas (b k)))).mono_measure
          (Measure.restrict_le_self (s := BR))).coeFn_toLp,
          ae_restrict_of_ae (s := BR) (fourier_extCL2_ae hO hO_fin (b k))] with ν h1 h2
        exact congrArg (fun z : ℂ => ‖z‖ ^ 2) (h1.trans h2)
    have hsum_int : ∀ (t : Finset ι),
        ∑ k ∈ t, ∫ ν in BR,
          ‖∫ x in O, Complex.exp (↑(-2 * Real.pi * inner ℝ x ν) * Complex.I) * (b k x : ℂ)‖ ^ 2 =
        ∫ ν in BR, ∑ k ∈ t,
          ‖∫ x in O, Complex.exp (↑(-2 * Real.pi * inner ℝ x ν) * Complex.I) * (b k x : ℂ)‖ ^ 2 := by
      intro t; induction t using Finset.induction_on with
      | empty => simp
      | @insert a t ha ih =>
        rw [Finset.sum_insert ha, ih]
        have hti : IntegrableOn (fun ν => ∑ k ∈ t,
            ‖∫ x in O, Complex.exp (↑(-2 * Real.pi * inner ℝ x ν) * Complex.I) * (b k x : ℂ)‖ ^ 2) BR volume := by
          rw [show (fun ν => ∑ k ∈ t, ‖∫ x in O, Complex.exp (↑(-2 * Real.pi * inner ℝ x ν) * Complex.I) * (b k x : ℂ)‖ ^ 2) =
              ∑ k ∈ t, (fun ν => ‖∫ x in O, Complex.exp (↑(-2 * Real.pi * inner ℝ x ν) * Complex.I) * (b k x : ℂ)‖ ^ 2) by
            ext ν; simp]
          exact Finset.sum_induction _ (fun f => IntegrableOn f BR volume)
            (fun _ _ h1 h2 => h1.add h2)
            (integrableOn_zero (μ := volume) (s := BR)) (fun k _ => hint_k k)
        rw [← integral_add (hint_k a) hti]
        refine integral_congr_ae (Eventually.of_forall fun ν => ?_)
        dsimp only
        rw [Finset.sum_insert ha]
    rw [hsum_int s]
    have hpt : ∀ ν : EuclideanSpace ℝ (Fin n),
        ∑ k ∈ s, ‖∫ x in O, Complex.exp (↑(-2 * Real.pi * inner ℝ x ν) * Complex.I) * (b k x : ℂ)‖ ^ 2 ≤
          (volume O).toReal := fun ν => by
      let cFun : EuclideanSpace ℝ (Fin n) → ℝ := fun x => Real.cos (-2 * Real.pi * inner ℝ x ν)
      let sFun : EuclideanSpace ℝ (Fin n) → ℝ := fun x => Real.sin (-2 * Real.pi * inner ℝ x ν)
      have hc_cont : Continuous cFun :=
        Real.continuous_cos.comp (continuous_const.mul (continuous_id.inner continuous_const))
      have hs_cont : Continuous sFun :=
        Real.continuous_sin.comp (continuous_const.mul (continuous_id.inner continuous_const))
      have hc_mem : MemLp cFun 2 (volume.restrict O) :=
        MemLp.of_bound hc_cont.aestronglyMeasurable 1 (Eventually.of_forall fun x => by
          simpa [Real.norm_eq_abs] using Real.abs_cos_le_one _)
      have hs_mem : MemLp sFun 2 (volume.restrict O) :=
        MemLp.of_bound hs_cont.aestronglyMeasurable 1 (Eventually.of_forall fun x => by
          simpa [Real.norm_eq_abs] using Real.abs_sin_le_one _)
      have hterm : ∀ k : ι,
          ‖∫ x in O, Complex.exp (↑(-2 * Real.pi * inner ℝ x ν) * Complex.I) * (b k x : ℂ)‖ ^ 2 =
            ⟪b k, hc_mem.toLp cFun⟫_ℝ ^ 2 + ⟪b k, hs_mem.toLp sFun⟫_ℝ ^ 2 := fun k => by
        have heq_cs : (∫ x in O, Complex.exp (↑(-2 * Real.pi * inner ℝ x ν) * Complex.I) * (b k x : ℂ)) =
            (⟪b k, hc_mem.toLp cFun⟫_ℝ : ℂ) + Complex.I * (⟪b k, hs_mem.toLp sFun⟫_ℝ : ℂ) := by
          have hi1 : IntegrableOn (fun x => (b k x * cFun x : ℝ)) O volume :=
            ((Lp.memLp (b k)).integrable one_le_two).norm.mono'
              ((Lp.aestronglyMeasurable (b k)).mul hc_cont.aestronglyMeasurable)
              (Eventually.of_forall fun x => by
                rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
                exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _))
          have hi2 : IntegrableOn (fun x => (b k x * sFun x : ℝ)) O volume :=
            ((Lp.memLp (b k)).integrable one_le_two).norm.mono'
              ((Lp.aestronglyMeasurable (b k)).mul hs_cont.aestronglyMeasurable)
              (Eventually.of_forall fun x => by
                rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
                exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _))
          have h1 : ⟪b k, hc_mem.toLp cFun⟫_ℝ = ∫ x in O, b k x * cFun x := by
            rw [L2.inner_def]; refine integral_congr_ae ?_
            filter_upwards [hc_mem.coeFn_toLp] with x hx; rw [hx]; simp [mul_comm]
          have h2 : ⟪b k, hs_mem.toLp sFun⟫_ℝ = ∫ x in O, b k x * sFun x := by
            rw [L2.inner_def]; refine integral_congr_ae ?_
            filter_upwards [hs_mem.coeFn_toLp] with x hx; rw [hx]; simp [mul_comm]
          rw [h1, h2, ← Complex.ofRealCLM_apply, ← Complex.ofRealCLM_apply,
            ← Complex.ofRealCLM.integral_comp_comm hi1,
            ← Complex.ofRealCLM.integral_comp_comm hi2,
            ← integral_const_mul,
            ← integral_add (Complex.ofRealCLM.integrable_comp hi1)
              ((Complex.ofRealCLM.integrable_comp hi2).const_mul Complex.I)]
          refine integral_congr_ae (Eventually.of_forall fun x => ?_)
          dsimp only
          rw [Complex.exp_mul_I]; simp only [Complex.ofRealCLM_apply, cFun, sFun]; push_cast; ring
        rw [heq_cs, Complex.sq_norm, Complex.normSq_apply]
        simp [sq]
      simp_rw [hterm, Finset.sum_add_distrib]
      have hpar : ∀ u : L2 O, ∑ k ∈ s, ⟪b k, u⟫_ℝ ^ 2 ≤ ‖u‖ ^ 2 := fun u => by
        have hp := b.hasSum_inner_mul_inner u u
        have h1 : HasSum (fun k => ⟪b k, u⟫_ℝ ^ 2) (‖u‖ ^ 2) := by
          simpa [real_inner_comm u, sq, real_inner_self_eq_norm_sq] using hp
        exact (h1.summable.sum_le_tsum s (fun _ _ => sq_nonneg _)).trans_eq h1.tsum_eq
      have hsum_cs : ‖hc_mem.toLp cFun‖ ^ 2 + ‖hs_mem.toLp sFun‖ ^ 2 = (volume O).toReal := by
        have hn1 : ‖hc_mem.toLp cFun‖ ^ 2 = ∫ x in O, cFun x ^ 2 := by
          rw [norm_toLp_real_eq_sqrt hc_mem, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
        have hn2 : ‖hs_mem.toLp sFun‖ ^ 2 = ∫ x in O, sFun x ^ 2 := by
          rw [norm_toLp_real_eq_sqrt hs_mem, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
        have hci : IntegrableOn (fun x => cFun x ^ 2) O volume :=
          (integrableOn_const (hs := hO_fin.ne) (C := (1 : ℝ))).mono' (hc_cont.pow 2).aestronglyMeasurable
            (Eventually.of_forall fun x => by
              rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
              have h1 := pow_le_pow_left₀ (abs_nonneg _) (Real.abs_cos_le_one (-2 * Real.pi * inner ℝ x ν)) 2
              rw [sq_abs, one_pow] at h1; exact h1)
        have hsi : IntegrableOn (fun x => sFun x ^ 2) O volume :=
          (integrableOn_const (hs := hO_fin.ne) (C := (1 : ℝ))).mono' (hs_cont.pow 2).aestronglyMeasurable
            (Eventually.of_forall fun x => by
              rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
              have h1 := pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_one (-2 * Real.pi * inner ℝ x ν)) 2
              rw [sq_abs, one_pow] at h1; exact h1)
        rw [hn1, hn2, ← integral_add hci hsi]
        simp_rw [cFun, sFun, Real.cos_sq_add_sin_sq]; simp [Measure.real_def]
      exact (add_le_add (hpar _) (hpar _)).trans_eq hsum_cs
    calc ∫ ν in BR, ∑ k ∈ s, ‖∫ x in O, Complex.exp (↑(-2 * Real.pi * inner ℝ x ν) * Complex.I) * (b k x : ℂ)‖ ^ 2
        ≤ ∫ _ in BR, (volume O).toReal :=
          integral_mono_of_nonneg (Eventually.of_forall fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
            (integrableOn_const (hs := hBR_fin.ne)) (Eventually.of_forall hpt)
      _ = (volume O).toReal * (volume BR).toReal := by simp [Measure.real_def, mul_comm]
  have hsumm : Summable (fun k : ι => ‖FR (b k)‖ ^ 2) :=
    summable_of_sum_le (fun _ => sq_nonneg _) hHS_fin
  have htend_tail : Tendsto (fun s : Finset ι => (∑' k : ι, ‖FR (b k)‖ ^ 2) - ∑ k ∈ s, ‖FR (b k)‖ ^ 2)
      (SummationFilter.unconditional ι).filter (𝓝 0) := by
    have := (tendsto_const_nhds (x := ∑' k : ι, ‖FR (b k)‖ ^ 2)).sub hsumm.hasSum
    simpa only [sub_self] using this
  obtain ⟨s, hs⟩ := (htend_tail.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < (ε / 4) ^ 2))).exists
  let Ts : L2 O →L[ℝ] Lp ℂ 2 (volume.restrict BR) :=
    ∑ k ∈ s, (innerSL ℝ (b k)).smulRight (FR (b k))
  have hTs_bound : ∀ u : L2 O, ‖(FR - Ts) u‖ ≤ (ε / 4) * ‖u‖ := fun u => by
    have hsum_le : ∀ t : Finset ι, ∑ k ∈ t, ‖(FR - Ts) (b k)‖ ^ 2 ≤ (ε / 4) ^ 2 := fun t => by
      have hval : ∀ k : ι, (FR - Ts) (b k) = if k ∈ s then 0 else FR (b k) := fun k => by
        simp only [ContinuousLinearMap.sub_apply, Ts, ContinuousLinearMap.sum_apply,
          ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
        have horth : ∀ j ∈ s, ⟪b j, b k⟫_ℝ • FR (b j) = if j = k then FR (b k) else 0 := fun j _ => by
          by_cases hjk : j = k
          · subst hjk; simp [real_inner_self_eq_norm_sq, b.orthonormal.1]
          · simp [hjk, orthonormal_iff_ite.mp b.orthonormal j k]
        rw [Finset.sum_congr rfl horth]
        by_cases hk : k ∈ s <;> simp [hk]
      have heq_sum : ∑ k ∈ t, ‖(FR - Ts) (b k)‖ ^ 2 = ∑ k ∈ t \ s, ‖FR (b k)‖ ^ 2 := by
        rw [show ∑ k ∈ t, ‖(FR - Ts) (b k)‖ ^ 2 =
            ∑ k ∈ t, if k ∈ s then 0 else ‖FR (b k)‖ ^ 2 from
          Finset.sum_congr rfl fun k _ => by rw [hval k]; split_ifs <;> simp]
        rw [Finset.sum_ite, Finset.sum_const_zero, zero_add]
        refine Finset.sum_congr (by ext k; simp [Finset.mem_sdiff]) fun _ _ => rfl
      rw [heq_sum]
      have hdisj : ∑ k ∈ s, ‖FR (b k)‖ ^ 2 + ∑ k ∈ t \ s, ‖FR (b k)‖ ^ 2 ≤
          ∑' k : ι, ‖FR (b k)‖ ^ 2 := by
        rw [← Finset.sum_union disjoint_sdiff_self_right]
        exact hsumm.sum_le_tsum (s ∪ (t \ s)) (fun _ _ => sq_nonneg _)
      have : (∑' k : ι, ‖FR (b k)‖ ^ 2) - ∑ k ∈ s, ‖FR (b k)‖ ^ 2 < (ε / 4) ^ 2 := hs
      linarith
    have hsq := op_norm_sq_le_hs_sum b (FR - Ts) (sq_nonneg (ε / 4)) hsum_le u
    nlinarith [norm_nonneg ((FR - Ts) u), norm_nonneg u,
      mul_nonneg (show 0 ≤ ε / 4 by linarith) (norm_nonneg u)]
  -- Finite-rank map `Ss = backR ∘ Ts ∘ projH10` has totally bounded image of the unit ball.
  let Ss : H10Space n O →L[ℝ] L2 O := backR.comp (Ts.comp (projH10 n O))
  have hSs_fd : FiniteDimensional ℝ (LinearMap.range Ss.toLinearMap) := by
    let imgSet : Set (Lp ℂ 2 (volume.restrict BR)) := (s.image (fun k => FR (b k)) : Set _)
    have hsub : LinearMap.range Ts.toLinearMap ≤ Submodule.span ℝ imgSet := by
      rintro _ ⟨u, rfl⟩
      simp only [Ts, ContinuousLinearMap.coe_coe, ContinuousLinearMap.sum_apply,
        ContinuousLinearMap.smulRight_apply]
      refine Submodule.sum_mem _ fun k hk => Submodule.smul_mem _ _ ?_
      exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hk))
    haveI : FiniteDimensional ℝ (Submodule.span ℝ imgSet) :=
      Module.Finite.span_of_finite ℝ (Finset.finite_toSet (s.image (fun k => FR (b k))))
    haveI : FiniteDimensional ℝ (LinearMap.range Ts.toLinearMap) :=
      Submodule.finiteDimensional_of_le hsub
    have hsub2 : LinearMap.range Ss.toLinearMap ≤
        Submodule.map backR.toLinearMap (LinearMap.range Ts.toLinearMap) := by
      rintro _ ⟨v, rfl⟩; exact ⟨Ts (projH10 n O v), ⟨projH10 n O v, rfl⟩, rfl⟩
    exact Submodule.finiteDimensional_of_le hsub2
  have hSs_bdd : Bornology.IsBounded (Ss '' Metric.closedBall (0 : H10Space n O) 1) :=
    Ss.lipschitz.isBounded_image Metric.isBounded_closedBall
  have hSs_tb : TotallyBounded (Ss '' Metric.closedBall (0 : H10Space n O) 1) := by
    let E := LinearMap.range Ss.toLinearMap
    haveI : ProperSpace E := FiniteDimensional.proper ℝ E
    obtain ⟨M, hM⟩ := hSs_bdd.subset_closedBall (0 : L2 O)
    have hsubE : Ss '' Metric.closedBall (0 : H10Space n O) 1 ⊆
        Subtype.val '' Metric.closedBall (0 : E) M := by
      rintro y ⟨v, hv, rfl⟩
      refine ⟨⟨Ss v, ⟨v, rfl⟩⟩, ?_, rfl⟩
      have := hM ⟨v, hv, rfl⟩
      simpa [Metric.mem_closedBall, dist_zero_right] using this
    exact ((isCompact_closedBall (0 : E) M).image continuous_subtype_val).totallyBounded.subset hsubE
  obtain ⟨t, ht_fin, ht_cov⟩ := (Metric.totallyBounded_iff.mp hSs_tb) (ε / 2) (by linarith)
  refine ⟨t, ht_fin, ?_⟩
  rintro _ ⟨v, hv, rfl⟩
  have hv_norm : ‖v‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hv
  have hJv_norm : ‖projH10 n O v‖ ≤ 1 :=
    ((projH10 n O).le_of_opNorm_le (LinearMap.mkContinuous_norm_le _ zero_le_one _) v).trans
      (by linarith)
  have hmem_net := ht_cov ⟨v, hv, rfl⟩
  simp only [Set.mem_iUnion, Metric.mem_ball] at hmem_net ⊢
  obtain ⟨y, hy_t, hdist⟩ := hmem_net
  refine ⟨y, hy_t, ?_⟩
  have hd1 : dist (projH10 n O v) (backR (FR (projH10 n O v))) ≤ ε / 4 := by
    rw [dist_eq_norm]; exact (htail v).trans (by nlinarith)
  have hd2 : dist (backR (FR (projH10 n O v))) (Ss v) ≤ ε / 4 := by
    rw [dist_eq_norm, show Ss v = backR (Ts (projH10 n O v)) from rfl, ← map_sub]
    exact (hbackR_norm _).trans ((hTs_bound _).trans (by nlinarith))
  calc dist (projH10 n O v) y
      ≤ dist (projH10 n O v) (backR (FR (projH10 n O v))) +
        dist (backR (FR (projH10 n O v))) (Ss v) + dist (Ss v) y := by
          linarith [dist_triangle (projH10 n O v) (backR (FR (projH10 n O v))) y,
            dist_triangle (backR (FR (projH10 n O v))) (Ss v) y]
    _ < ε / 4 + ε / 4 + ε / 2 := by linarith
    _ = ε := by ring

/-! ### Part 3: Existence of the discrete Dirichlet eigenbasis (`lem:spectrum`) -/

set_option maxHeartbeats 800000 in
/-- **Lemma `lem:spectrum`:** every nonempty open set `O ⊂ ℝⁿ` (`n ≥ 1`) of finite measure
admits an ordered real orthonormal Dirichlet eigenbasis `DirichletEigenbasis O` with
`0 < λ₁ ≤ λ₂ ≤ ⋯ → ∞`. -/
theorem exists_dirichletEigenbasis {n : ℕ} (hn : 1 ≤ n)
    {O : Set (EuclideanSpace ℝ (Fin n))} (hne : O.Nonempty) (hopen : IsOpen O)
    (hfin : volume O < ⊤) :
    Nonempty (DirichletEigenbasis O) := by
  let J : H10Space n O →L[ℝ] L2 O := projH10 n O
  let dualMap : L2 O →L[ℝ] StrongDual ℝ (H10Space n O) :=
    ((ContinuousLinearMap.compL ℝ (H10Space n O) (L2 O) ℝ).flip J).comp
      (InnerProductSpace.toDual ℝ (L2 O)).toLinearIsometry.toContinuousLinearMap
  let Jadj : L2 O →L[ℝ] H10Space n O :=
    (InnerProductSpace.toDual ℝ (H10Space n O)).symm.toLinearIsometry.toContinuousLinearMap.comp dualMap
  have hJadj_inner : ∀ (v : H10Space n O) (y : L2 O), ⟪Jadj y, v⟫_ℝ = ⟪y, J v⟫_ℝ := fun v y => by
    change ⟪(InnerProductSpace.toDual ℝ (H10Space n O)).symm
      ((InnerProductSpace.toDual ℝ (L2 O) y).comp J), v⟫_ℝ = ⟪y, J v⟫_ℝ
    rw [InnerProductSpace.toDual_symm_apply]
    exact @InnerProductSpace.toDual_apply_apply ℝ (L2 O) _ _ _ _ y (J v)
  have hJadj_inner_r : ∀ (v : H10Space n O) (y : L2 O), ⟪v, Jadj y⟫_ℝ = ⟪J v, y⟫_ℝ := fun v y => by
    rw [real_inner_comm, hJadj_inner, real_inner_comm]
  let K : L2 O →L[ℝ] L2 O := J.comp Jadj
  have hJ_comp : IsCompactOperator J := projH10_isCompact hopen hfin
  have hK_comp : IsCompactOperator K := hJ_comp.comp_clm Jadj
  have hK_sym : K.toLinearMap.IsSymmetric := fun x y => by
    change ⟪J (Jadj x), y⟫_ℝ = ⟪x, J (Jadj y)⟫_ℝ
    rw [← hJadj_inner_r (Jadj x) y, ← hJadj_inner (Jadj y) x]
  have hK_nn : ∀ x : L2 O, 0 ≤ ⟪x, K x⟫_ℝ := fun x => by
    change 0 ≤ ⟪x, J (Jadj x)⟫_ℝ
    rw [← hJadj_inner (Jadj x) x, real_inner_self_eq_norm_sq]
    exact sq_nonneg _
  have hK_inj : Function.Injective K := by
    intro x y hxy
    have h0 : K (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    have hnorm : ‖Jadj (x - y)‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq, hJadj_inner]
      change ⟪x - y, K (x - y)⟫_ℝ = 0
      rw [h0, inner_zero_right]
    have hadj0 : Jadj (x - y) = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)
    have horth : ∀ v : H10Space n O, ⟪J v, x - y⟫_ℝ = 0 := fun v => by
      rw [← hJadj_inner_r v (x - y), hadj0, inner_zero_right]
    have hsub_orth : x - y ∈ (J.range.topologicalClosure)ᗮ := by
      rw [Submodule.mem_orthogonal]
      intro z hz
      have hcl : IsClosed {w : L2 O | ⟪w, x - y⟫_ℝ = 0} :=
        isClosed_eq (continuous_id.inner continuous_const) continuous_const
      exact hcl.closure_subset_iff.mpr (by rintro _ ⟨v, rfl⟩; exact horth v) hz
    have htop : J.range.topologicalClosure = ⊤ := by
      rw [eq_top_iff]; intro w _; exact projH10_denseRange hopen hfin w
    rw [htop, Submodule.top_orthogonal_eq_bot] at hsub_orth
    exact sub_eq_zero.mp hsub_orth
  obtain ⟨ι, b0, μ, hμ_ne, hμ_eig, hμ_fin⟩ :=
    exists_hilbertBasis_compact_selfAdjoint K hK_comp hK_sym hK_inj
  have hμ_pos : ∀ i : ι, 0 < μ i := fun i =>
    eigenvalue_pos_of_nonneg K hK_nn (b0.orthonormal.1 i) (hμ_ne i) (hμ_eig i)
  -- Show each eigenvector `b0 i` is in `H¹₀(O)` with eigenvalue `λ_i = (μ i)⁻¹ - 1 > 0`.
  have heig_pair : ∀ i : ι,
      let v := (μ i)⁻¹ • Jadj (b0 i)
      J v = b0 i ∧
      (∀ (w : H10Space n O), ∑ j : Fin n, ⟪v.1.snd j, w.1.snd j⟫_ℝ =
        ((μ i)⁻¹ - 1) * ⟪b0 i, J w⟫_ℝ) ∧
      0 < (μ i)⁻¹ - 1 := fun i => by
    intro v
    have hJv : J v = b0 i := by
      simp only [v, map_smul]
      change (μ i)⁻¹ • K (b0 i) = b0 i
      rw [hμ_eig i, smul_smul, inv_mul_cancel₀ (hμ_pos i).ne', one_smul]
    have hweak : ∀ w : H10Space n O,
        ∑ j : Fin n, ⟪v.1.snd j, w.1.snd j⟫_ℝ = ((μ i)⁻¹ - 1) * ⟪b0 i, J w⟫_ℝ := fun w => by
      have hH1 : ⟪v, w⟫_ℝ = (μ i)⁻¹ * ⟪b0 i, J w⟫_ℝ := by
        have h1 : ⟪(μ i)⁻¹ • Jadj (b0 i), w⟫_ℝ = (μ i)⁻¹ * ⟪Jadj (b0 i), w⟫_ℝ :=
          real_inner_smul_left (Jadj (b0 i)) w (μ i)⁻¹
        exact h1.trans (congrArg ((μ i)⁻¹ * ·) (hJadj_inner w (b0 i)))
      have hsplit : ⟪v, w⟫_ℝ = ⟪v.1.fst, w.1.fst⟫_ℝ + ∑ j : Fin n, ⟪v.1.snd j, w.1.snd j⟫_ℝ := by
        change ⟪v.1, w.1⟫_ℝ = _
        rw [WithLp.prod_inner_apply]
        exact congrArg (⟪v.1.fst, w.1.fst⟫_ℝ + ·) (PiLp.inner_apply v.1.snd w.1.snd)
      have hfst : ⟪v.1.fst, w.1.fst⟫_ℝ = ⟪b0 i, J w⟫_ℝ := by
        have h := inner_ext_eq hopen v.2
          ((restrictL2_ae (O := O) v.1.fst).mono fun _ h => h.symm)
          ((restrictL2_ae (O := O) w.1.fst).mono fun _ h => h.symm)
        have h' : ⟪v.1.fst, w.1.fst⟫_ℝ = ⟪restrictL2 O v.1.fst, restrictL2 O w.1.fst⟫_ℝ := h
        rw [h', show restrictL2 O v.1.fst = b0 i from hJv]; rfl
      linarith
    have hpos : 0 < (μ i)⁻¹ - 1 := by
      have hself := hweak v
      rw [hJv, real_inner_self_eq_norm_sq, b0.orthonormal.1 i, one_pow, mul_one] at hself
      have hnn : 0 ≤ ∑ j : Fin n, ‖v.1.snd j‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have heq : ∑ j : Fin n, ⟪v.1.snd j, v.1.snd j⟫_ℝ = ∑ j : Fin n, ‖v.1.snd j‖ ^ 2 :=
        Finset.sum_congr rfl fun _ _ => real_inner_self_eq_norm_sq _
      rw [heq] at hself
      by_contra hle; push Not at hle
      have he0 : ∑ j : Fin n, ‖v.1.snd j‖ ^ 2 = 0 := le_antisymm (by linarith) hnn
      have ⟨hu0, _⟩ := isH10_zero_of_energy_zero hn v.2 he0
      have hb0_zero : b0 i = 0 := by
        rw [← hJv]; change restrictL2 O (WithLp.fst v.1) = 0
        rw [show WithLp.fst v.1 = 0 from hu0, map_zero]
      have := b0.orthonormal.1 i; rw [hb0_zero, norm_zero] at this; norm_num at this
    exact ⟨hJv, hweak, hpos⟩
  -- Show `ι` is infinite (since `O` contains infinitely many disjoint open balls).
  have : Infinite ι := by
    by_contra hnot
    have : Finite ι := not_infinite_iff_finite.mp hnot
    haveI : Fintype ι := Fintype.ofFinite ι
    obtain ⟨x0, hx0⟩ := hne
    obtain ⟨r0, hr0_pos, hr0_sub⟩ := Metric.isOpen_iff.mp hopen x0 hx0
    -- Disjoint balls `B_k = B(x0 + (r0 / 2^(k+1)) e_0, r0 / 2^(k+3)) ⊆ B(x0, r0) ⊆ O`.
    let e0 : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, by omega⟩ 1
    let c (k : ℕ) : EuclideanSpace ℝ (Fin n) := x0 + (r0 / 2 ^ (k + 1)) • e0
    let rk (k : ℕ) : ℝ := r0 / 2 ^ (k + 3)
    have hsub : ∀ k, Metric.ball (c k) (rk k) ⊆ O := fun k y hy => by
      apply hr0_sub; rw [Metric.mem_ball] at hy ⊢
      have hdist_c : dist (c k) x0 = r0 / 2 ^ (k + 1) := by
        have he0_norm : ‖e0‖ = 1 := by
          simp [e0, EuclideanSpace.norm_eq, Finset.sum_ite_eq']
        rw [dist_eq_norm, show c k - x0 = (r0 / 2 ^ (k + 1)) • e0 by simp [c],
          norm_smul, he0_norm, mul_one, Real.norm_eq_abs, abs_of_pos (by positivity)]
      have h1 : rk k + r0 / 2 ^ (k + 1) < r0 := by
        simp only [rk]
        have hpow : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
        have hcalc : r0 / 2 ^ (k + 3) + r0 / 2 ^ (k + 1) = (5 / 8) * (r0 / 2 ^ k) := by ring
        have hle : r0 / 2 ^ k ≤ r0 := div_le_self hr0_pos.le hpow
        rw [hcalc]; linarith
      linarith [dist_triangle y (c k) x0]
    have hdisj : Pairwise fun j k => Disjoint (Metric.ball (c j) (rk j)) (Metric.ball (c k) (rk k)) := by
      have hlt_disj : ∀ {j k : ℕ}, j < k →
          Disjoint (Metric.ball (c j) (rk j)) (Metric.ball (c k) (rk k)) := by
        intro j k hlt; rw [Set.disjoint_left]; intro y hy1 hy2
        rw [Metric.mem_ball] at hy1 hy2
        have hcd : dist (c j) (c k) = r0 / 2 ^ (j + 1) - r0 / 2 ^ (k + 1) := by
          have he0_norm : ‖e0‖ = 1 := by
            simp [e0, EuclideanSpace.norm_eq, Finset.sum_ite_eq']
          have hdiff : c j - c k = (r0 / 2 ^ (j + 1) - r0 / 2 ^ (k + 1)) • e0 := by
            simp [c, sub_smul]
          rw [dist_eq_norm, hdiff, norm_smul, he0_norm, mul_one, Real.norm_eq_abs, abs_of_pos]
          have : (2 : ℝ) ^ (j + 1) < 2 ^ (k + 1) := pow_lt_pow_right₀ (by norm_num) (by omega)
          exact sub_pos.mpr (by gcongr)
        have hjk_le : (2 : ℝ) ^ (j + 2) ≤ 2 ^ (k + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
        have hgap : rk j + rk k < r0 / 2 ^ (j + 1) - r0 / 2 ^ (k + 1) := by
          have h1 : r0 / 2 ^ (k + 1) ≤ r0 / 2 ^ (j + 2) := by gcongr
          have h2 : rk k ≤ r0 / 2 ^ (j + 4) := by
            simp only [rk]
            exact div_le_div_of_nonneg_left hr0_pos.le (by positivity)
              (pow_le_pow_right₀ (by norm_num) (by omega))
          simp only [rk]
          have : r0 / 2 ^ (j + 3) + r0 / 2 ^ (j + 4) < r0 / 2 ^ (j + 1) - r0 / 2 ^ (j + 2) := by
            have hp : 0 < r0 / 2 ^ j := by positivity
            have ha : r0 / 2 ^ (j + 3) + r0 / 2 ^ (j + 4) = (3 / 16) * (r0 / 2 ^ j) := by ring
            have hb : r0 / 2 ^ (j + 1) - r0 / 2 ^ (j + 2) = (4 / 16) * (r0 / 2 ^ j) := by ring
            rw [ha, hb]; linarith
          linarith
        linarith [dist_triangle_left (c j) (c k) y]
      intro j k hjk
      rcases lt_or_gt_of_ne hjk with hlt | hgt
      · exact hlt_disj hlt
      · exact (hlt_disj hgt).symm
    have : IsFiniteMeasure (volume.restrict O) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hfin⟩
    let f (k : ℕ) : L2 O :=
      (MemLp.indicator Metric.isOpen_ball.measurableSet.nullMeasurableSet
        (memLp_const (1 : ℝ))).toLp ((Metric.ball (c k) (rk k)).indicator (fun _ => (1 : ℝ)))
    have hli : LinearIndependent ℝ f := by
      rw [linearIndependent_iff']
      intro s coeff hsum k hk
      have hpos_m : 0 < volume (Metric.ball (c k) (rk k)) :=
        Metric.measure_ball_pos volume (c k) (by positivity)
      have hfin_m : volume (Metric.ball (c k) (rk k)) < ⊤ := measure_ball_lt_top
      have hinner0 : ⟪f k, ∑ j ∈ s, coeff j • f j⟫_ℝ = 0 := by rw [hsum, inner_zero_right]
      rw [inner_sum] at hinner0
      have hterm : ∀ j ∈ s, ⟪f k, coeff j • f j⟫_ℝ =
          if j = k then coeff k * (volume (Metric.ball (c k) (rk k))).toReal else 0 := fun j _ => by
        rw [inner_smul_right, L2.inner_def]
        have h1 : ∀ m : ℕ, (f m : _ → ℝ) =ᵐ[volume.restrict O]
            (Metric.ball (c m) (rk m)).indicator (fun _ => (1 : ℝ)) := fun m =>
          (MemLp.indicator (Metric.isOpen_ball (x := c m) (ε := rk m)).measurableSet.nullMeasurableSet
            (memLp_const (1 : ℝ))).coeFn_toLp
        by_cases hjk : j = k
        · subst hjk
          rw [ite_eq_left rfl]
          congr 1
          have heq : ∫ x in O, inner ℝ (f j x) (f j x) =
              ∫ x in O, (Metric.ball (c j) (rk j)).indicator (fun _ => (1 : ℝ)) x := by
            refine integral_congr_ae ?_
            filter_upwards [h1 j] with x hx
            rw [hx]; by_cases hxB : x ∈ Metric.ball (c j) (rk j) <;> simp [hxB]
          rw [heq, setIntegral_indicator Metric.isOpen_ball.measurableSet,
            Set.inter_eq_self_of_subset_right (hsub j)]
          simp [Measure.real_def]
        · rw [ite_eq_right hjk]
          have h0 : ∫ x in O, inner ℝ (f k x) (f j x) = 0 := by
            refine integral_eq_zero_of_ae ?_
            filter_upwards [h1 k, h1 j] with x hxk hxj
            rw [hxk, hxj]
            by_cases hmem : x ∈ Metric.ball (c k) (rk k)
            · have hnot : x ∉ Metric.ball (c j) (rk j) := Set.disjoint_left.mp (hdisj (Ne.symm hjk)) hmem
              rw [Set.indicator_of_mem hmem, Set.indicator_of_notMem hnot, inner_zero_right]; rfl
            · rw [Set.indicator_of_notMem hmem, inner_zero_left]; rfl
          rw [h0, mul_zero]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' s k, ite_eq_left hk] at hinner0
      have hv_pos : 0 < (volume (Metric.ball (c k) (rk k))).toReal :=
        ENNReal.toReal_pos hpos_m.ne' hfin_m.ne
      exact (mul_eq_zero.mp hinner0).resolve_right hv_pos.ne'
    haveI hfd_span : FiniteDimensional ℝ (Submodule.span ℝ (Set.range b0)) :=
      Module.Finite.span_of_finite ℝ (Set.finite_range b0)
    have hzero_of_orth : ∀ x : L2 O, (∀ i : ι, ⟪b0 i, x⟫_ℝ = 0) → x = 0 := fun x hx =>
      b0.repr.injective (by
        rw [map_zero]; ext i
        change b0.repr x i = 0
        rw [b0.repr_apply_apply]; exact hx i)
    have hclosed_span : IsClosed (Submodule.span ℝ (Set.range b0) : Set (L2 O)) :=
      Submodule.isClosed_of_finiteDimensional (Submodule.span ℝ (Set.range b0))
    have hcl_span : (Submodule.span ℝ (Set.range b0)).topologicalClosure = Submodule.span ℝ (Set.range b0) :=
      SetLike.ext fun x => by
        change x ∈ closure (Submodule.span ℝ (Set.range b0) : Set (L2 O)) ↔
          x ∈ (Submodule.span ℝ (Set.range b0) : Set (L2 O))
        rw [hclosed_span.closure_eq]
    have hspan_top : Submodule.span ℝ (Set.range b0) = ⊤ := by
      have horth : (Submodule.span ℝ (Set.range b0))ᗮ = ⊥ :=
        (Submodule.eq_bot_iff _).mpr fun x hx =>
          hzero_of_orth x fun i =>
            (Submodule.mem_orthogonal _ _).mp hx (b0 i) (Submodule.subset_span ⟨i, rfl⟩)
      have hcl_top : (Submodule.span ℝ (Set.range b0)).topologicalClosure = ⊤ := by
        rw [← Submodule.orthogonal_eq_bot_iff]
        refine (Submodule.eq_bot_iff _).mpr fun x hx =>
          hzero_of_orth x fun i =>
            (Submodule.mem_orthogonal _ _).mp hx (b0 i)
              (subset_closure (Submodule.subset_span ⟨i, rfl⟩))
      rw [← hcl_span]; exact hcl_top
    have hrank_le : Fintype.card ι + 1 ≤ Fintype.card ι := by
      let b : Module.Basis ι ℝ (L2 O) :=
        Module.Basis.mk b0.orthonormal.linearIndependent (by rw [hspan_top])
      haveI : FiniteDimensional ℝ (L2 O) := Module.Finite.of_basis b
      have hle := (hli.comp (fun k : Fin (Fintype.card ι + 1) => k.val) Fin.val_injective).fintype_card_le_finrank
      rwa [Fintype.card_fin, Module.finrank_eq_card_basis b] at hle
    omega
  -- Enumerate the eigenvalues `λ_i = (μ i)⁻¹ - 1` in nondecreasing order.
  let lam : ι → ℝ := fun i => (μ i)⁻¹ - 1
  have hlam_pos : ∀ i : ι, 0 < lam i := fun i => (heig_pair i).2.2
  have hlam_fin : ∀ t : ℝ, {i : ι | lam i < t}.Finite := fun t => by
    by_cases ht : t ≤ 0
    · exact Set.finite_empty.subset fun i hi => absurd (hlam_pos i) (not_lt.mpr (hi.le.trans ht))
    · push Not at ht
      refine (hμ_fin ((t + 1)⁻¹) (by positivity)).subset fun i hi => ?_
      change (t + 1)⁻¹ ≤ |μ i|
      rw [abs_of_pos (hμ_pos i)]
      have h1 : (μ i)⁻¹ < t + 1 := by change (μ i)⁻¹ - 1 < t at hi; linarith
      have h2 := inv_anti₀ (inv_pos.mpr (hμ_pos i)) h1.le
      rwa [inv_inv] at h2
  obtain ⟨e, he_mono⟩ := exists_monotone_equiv_nat lam (fun i => (hlam_pos i).le) hlam_fin
  -- Reindex `b0` by `e`.
  have hbn_orth : Orthonormal ℝ (fun j : ℕ => b0 (e j)) :=
    b0.orthonormal.comp e e.injective
  have hbn_bot : (Submodule.span ℝ (Set.range (fun j : ℕ => b0 (e j))))ᗮ = ⊥ := by
    have hr : Set.range (fun j : ℕ => b0 (e j)) = Set.range b0 := by
      ext x; simp only [Set.mem_range]
      exact ⟨fun ⟨j, hj⟩ => ⟨e j, hj⟩, fun ⟨i, hi⟩ => ⟨e.symm i, by simp [hi]⟩⟩
    rw [hr]
    exact (Submodule.eq_bot_iff _).mpr fun x hx =>
      b0.repr.injective (by
        rw [map_zero]; ext i
        simpa [b0.repr_apply_apply] using
          (Submodule.mem_orthogonal _ _).mp hx (b0 i) (Submodule.subset_span ⟨i, rfl⟩))
  let bn : HilbertBasis ℕ ℝ (L2 O) := HilbertBasis.mkOfOrthogonalEqBot hbn_orth hbn_bot
  have hbn_eq : ∀ j : ℕ, bn j = b0 (e j) := fun j => by
    simp [bn, HilbertBasis.coe_mkOfOrthogonalEqBot]
  refine ⟨{
    basis := bn
    eig := fun j => lam (e j)
    eig_pos := fun j => hlam_pos (e j)
    eig_mono := he_mono
    finite_sublevel := fun L => by
      have hf := hlam_fin L
      have hsub : e '' {j : ℕ | lam (e j) < L} ⊆ {i : ι | lam i < L} := by
        rintro _ ⟨j, hj, rfl⟩; exact hj
      exact (hf.subset hsub).of_finite_image e.injective.injOn
    extU := fun j => ((μ (e j))⁻¹ • Jadj (b0 (e j))).1.fst
    grad := fun j => fun k => ((μ (e j))⁻¹ • Jadj (b0 (e j))).1.snd k
    isH10 := fun j => ((μ (e j))⁻¹ • Jadj (b0 (e j))).2
    ext_eq := fun j => by
      have h1 := restrictL2_ae (O := O) ((μ (e j))⁻¹ • Jadj (b0 (e j))).1.fst
      have h2 : restrictL2 O ((μ (e j))⁻¹ • Jadj (b0 (e j))).1.fst = bn j := by
        rw [hbn_eq]; exact (heig_pair (e j)).1
      rw [h2] at h1
      exact h1.mono fun _ h => h.symm
    weak_eq := fun j u g hu => by
      let vj : H10Space n O := (μ (e j))⁻¹ • Jadj (b0 (e j))
      let w : H10Space n O := ⟨WithLp.toLp 2 (u, WithLp.toLp 2 g), hu⟩
      have h1 : ∑ i : Fin n, ⟪vj.1.snd i, w.1.snd i⟫_ℝ = lam (e j) * ⟪b0 (e j), J w⟫_ℝ :=
        (heig_pair (e j)).2.1 w
      have h2 : ⟪b0 (e j), J w⟫_ℝ = ⟪vj.1.fst, u⟫_ℝ := by
        rw [← (heig_pair (e j)).1]
        exact (inner_ext_eq hopen vj.2
          ((restrictL2_ae (O := O) vj.1.fst).mono fun _ h => h.symm)
          ((restrictL2_ae (O := O) u).mono fun _ h => h.symm)).symm
      rw [h2] at h1
      exact h1
  }⟩

/-! ### Part 4: Exact dilation laws (`lem:scale`) -/

/-- Exact scaling measure property: pushing `volume` forward by `x ↦ s • x` scales by `s^{-n}`. -/
private lemma map_smul_volume_eq {n : ℕ} {s : ℝ} (hs : 0 < s) :
    Measure.map (fun x : EuclideanSpace ℝ (Fin n) => s • x) volume =
      ENNReal.ofReal (s ^ (-(n : ℝ))) • volume := by
  ext A hA
  have hmeas : Measurable (fun x : EuclideanSpace ℝ (Fin n) => s • x) :=
    (continuous_const_smul s).measurable
  rw [Measure.map_apply hmeas hA]
  have hpre : (fun x : EuclideanSpace ℝ (Fin n) => s • x) ⁻¹' A = s⁻¹ • A := by
    ext x; simp only [Set.mem_preimage, Set.mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero hs.ne'),
      inv_inv]
  rw [hpre, Measure.addHaar_smul volume s⁻¹ A, smul_apply, smul_eq_mul]
  congr 1
  rw [finrank_euclideanSpace_fin, abs_of_pos (pow_pos (inv_pos.mpr hs) n),
    ENNReal.ofReal_eq_ofReal_iff (by positivity) (by positivity)]
  rw [inv_pow, Real.rpow_neg hs.le, Real.rpow_natCast]

private lemma ennreal_mul_iInf {α : Sort*} {c : ℝ≥0∞} (hc0 : c ≠ 0) (hct : c ≠ ⊤)
    (f : α → ℝ≥0∞) : c * (⨅ a, f a) = ⨅ a, c * f a := by
  refine le_antisymm (le_iInf fun a => mul_le_mul_right (iInf_le f a) c) ?_
  have h : (⨅ a, c * f a) * c⁻¹ ≤ ⨅ a, f a := le_iInf fun a => by
    calc (⨅ a, c * f a) * c⁻¹
        ≤ (c * f a) * c⁻¹ := mul_le_mul_left (iInf_le (fun a => c * f a) a) c⁻¹
      _ = f a := by rw [mul_comm c, mul_assoc, ENNReal.mul_inv_cancel hc0 hct, mul_one]
  calc ⨅ a, c * f a
      = c * ((⨅ a, c * f a) * c⁻¹) := by
        rw [← mul_assoc, mul_comm c, mul_assoc, ENNReal.mul_inv_cancel hc0 hct, mul_one]
    _ ≤ c * (⨅ a, f a) := mul_le_mul_right h c

set_option maxHeartbeats 800000 in
/-- Exact scaling of Dirichlet eigenvalues: `λ_k(s • O) = s⁻² λ_k(O)` for `s > 0` (`lem:scale`). -/
theorem dirichletEigenvalue_smul {n : ℕ} {O : Set (EuclideanSpace ℝ (Fin n))}
    {s : ℝ} (hs : 0 < s) (k : ℕ) :
    dirichletEigenvalue ((s • ·) '' O) k = ENNReal.ofReal (s ^ (-2 : ℝ)) * dirichletEigenvalue O k := by
  let sO : Set (EuclideanSpace ℝ (Fin n)) := (s • ·) '' O
  have hvol_smul : ∀ (r : ℝ), 0 < r → ∀ (A : Set (EuclideanSpace ℝ (Fin n))),
      MeasurableSet A → volume ((fun x => r • x) ⁻¹' A) = ENNReal.ofReal (r ^ (-(n : ℝ))) * volume A := by
    intro r hr A hA
    have h := congrArg (fun μ : Measure (EuclideanSpace ℝ (Fin n)) => μ A) (map_smul_volume_eq (n := n) hr)
    have hmeas : Measurable (fun x : EuclideanSpace ℝ (Fin n) => r • x) :=
      (continuous_const_smul r).measurable
    rw [Measure.map_apply hmeas hA, smul_apply, smul_eq_mul] at h
    exact h
  have hmp_smul : ∀ (r : ℝ), 0 < r →
      MeasurePreserving (fun x : EuclideanSpace ℝ (Fin n) => r • x)
        (ENNReal.ofReal (r ^ (n : ℝ)) • volume) volume := fun r hr => by
    refine ⟨(continuous_const_smul r).measurable, ?_⟩
    have hmap : Measure.map (fun x : EuclideanSpace ℝ (Fin n) => r • x)
        (ENNReal.ofReal (r ^ (n : ℝ)) • volume) =
        ENNReal.ofReal (r ^ (n : ℝ)) • Measure.map (fun x : EuclideanSpace ℝ (Fin n) => r • x) volume :=
      Measure.ext fun A hA => by
        rw [Measure.map_apply (continuous_const_smul r).measurable hA,
          smul_apply, smul_apply,
          Measure.map_apply (continuous_const_smul r).measurable hA]
    rw [hmap, map_smul_volume_eq hr, smul_smul,
      ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add hr, add_neg_cancel,
      Real.rpow_zero, ENNReal.ofReal_one, one_smul]
  -- Helper: `eLpNorm (fun x => r^(n/2) * f (r • x)) 2 μ = eLpNorm f 2 μ` for `volume` and `volume.restrict`.
  have hscale_norm_eq : ∀ (r : ℝ), 0 < r → ∀ (f : EuclideanSpace ℝ (Fin n) → ℝ)
      (S : Set (EuclideanSpace ℝ (Fin n))),
      AEStronglyMeasurable f (volume.restrict S) →
      eLpNorm (fun x => r ^ ((n : ℝ) / 2) * f (r • x)) 2 (volume.restrict ((fun x => r • x) ⁻¹' S)) =
        eLpNorm f 2 (volume.restrict S) := by
    intro r hr f S hf_meas
    have hmp := (hmp_smul r hr).restrict_preimage_emb (Homeomorph.smul (Units.mk0 r hr.ne')).measurableEmbedding S
    have hmeas_sm : (ENNReal.ofReal (r ^ (n : ℝ)) • volume).restrict ((fun x => r • x) ⁻¹' S) =
        ENNReal.ofReal (r ^ (n : ℝ)) • volume.restrict ((fun x => r • x) ⁻¹' S) :=
      Measure.restrict_smul _ _ _
    have h1 : eLpNorm (f ∘ fun x => r • x) 2 (volume.restrict ((fun x => r • x) ⁻¹' S)) *
        ENNReal.ofReal (r ^ ((n : ℝ) / 2)) = eLpNorm f 2 (volume.restrict S) := by
      have h := eLpNorm_comp_measurePreserving (p := 2) hf_meas hmp
      rw [hmeas_sm, eLpNorm_smul_measure_of_ne_zero (ENNReal.ofReal_pos.mpr (by positivity)).ne'
        (f ∘ fun x => r • x) 2 _] at h
      have hpow : ENNReal.ofReal (r ^ (n : ℝ)) ^ (1 / 2 : ENNReal).toReal =
          ENNReal.ofReal (r ^ ((n : ℝ) / 2)) := by
        rw [show (1 / 2 : ENNReal).toReal = (1 / 2 : ℝ) by norm_num,
          ENNReal.ofReal_rpow_of_nonneg (by positivity : 0 ≤ r ^ (n : ℝ)) (by norm_num : (0 : ℝ) ≤ 1 / 2),
          ← Real.rpow_mul hr.le, show (n : ℝ) * (1 / 2) = (n : ℝ) / 2 by ring]
      rw [hpow, smul_eq_mul, mul_comm] at h
      exact h
    rw [← h1, mul_comm]
    have hsm : (fun x => r ^ ((n : ℝ) / 2) * f (r • x)) =
        r ^ ((n : ℝ) / 2) • (f ∘ fun x => r • x) := rfl
    rw [hsm, eLpNorm_const_smul, Real.eNorm_eq_ofReal (by positivity)]
  -- Construct isometric linear equivalences `U_all : L2R n ≃ₗᵢ[ℝ] L2R n` and `U_O : L2 O ≃ₗᵢ[ℝ] L2 sO`.
  have hpre_sO : (fun x : EuclideanSpace ℝ (Fin n) => s⁻¹ • x) ⁻¹' O = sO := by
    ext x; simp only [sO, Set.mem_preimage, Set.mem_image]
    constructor
    · intro hx; exact ⟨s⁻¹ • x, hx, smul_inv_smul₀ hs.ne' x⟩
    · rintro ⟨y, hy, rfl⟩; simpa [inv_smul_smul₀ hs.ne'] using hy
  have hpre_O : (fun x : EuclideanSpace ℝ (Fin n) => s • x) ⁻¹' sO = O := by
    ext x; simp only [sO, Set.mem_preimage, Set.mem_image]
    constructor
    · rintro ⟨y, hy, heq⟩; exact (smul_right_inj hs.ne').mp heq ▸ hy
    · intro hx; exact ⟨x, hx, rfl⟩
  let scaleFn (r : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ) : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun x => r ^ ((n : ℝ) / 2) * f (r • x)
  have hmem_scale : ∀ (r : ℝ), 0 < r → ∀ (S : Set (EuclideanSpace ℝ (Fin n))) (f : EuclideanSpace ℝ (Fin n) → ℝ),
      AEStronglyMeasurable f (volume.restrict S) →
      MemLp f 2 (volume.restrict S) →
      MemLp (scaleFn r f) 2 (volume.restrict ((fun x => r • x) ⁻¹' S)) := by
    intro r hr S f hf_meas hf
    rw [memLp_iff] at hf ⊢
    rwa [hscale_norm_eq r hr f S hf_meas]
  -- Forward map `L2R n →ₗ[ℝ] L2R n` and inverse.
  have hmem_all : ∀ (r : ℝ), 0 < r → ∀ u : L2R n, MemLp (scaleFn r u) 2 volume := fun r hr u => by
    have h := hmem_scale r hr Set.univ u
      (by simpa [Measure.restrict_univ] using Lp.aestronglyMeasurable u)
      (by simpa [Measure.restrict_univ] using Lp.memLp u)
    simpa [Set.preimage_univ, Measure.restrict_univ] using h
  let scaleR (r : ℝ) (hr : 0 < r) : L2R n →ₗᵢ[ℝ] L2R n :=
    { toFun := fun u => (hmem_all r hr u).toLp (scaleFn r u)
      map_add' := fun u v => by
        apply Lp.ext
        have hq := ae_of_smul_ae (ENNReal.ofReal_pos.mpr (by positivity : 0 < r ^ (n : ℝ))).ne'
          ((hmp_smul r hr).quasiMeasurePreserving.ae (Lp.coeFn_add u v))
        filter_upwards [(hmem_all r hr (u + v)).coeFn_toLp, (hmem_all r hr u).coeFn_toLp,
          (hmem_all r hr v).coeFn_toLp, hq,
          Lp.coeFn_add ((hmem_all r hr u).toLp (scaleFn r u)) ((hmem_all r hr v).toLp (scaleFn r v))]
          with x h1 h2 h3 h4 h5
        rw [h1, h5, Pi.add_apply, h2, h3]; dsimp only [scaleFn]; rw [h4, Pi.add_apply]; ring
      map_smul' := fun c u => by
        apply Lp.ext
        have hq := ae_of_smul_ae (ENNReal.ofReal_pos.mpr (by positivity : 0 < r ^ (n : ℝ))).ne'
          ((hmp_smul r hr).quasiMeasurePreserving.ae (Lp.coeFn_smul c u))
        filter_upwards [(hmem_all r hr (c • u)).coeFn_toLp, (hmem_all r hr u).coeFn_toLp,
          hq, Lp.coeFn_smul c ((hmem_all r hr u).toLp (scaleFn r u))] with x h1 h2 h3 h4
        rw [h1, RingHom.id_apply, h4, Pi.smul_apply, h2]; dsimp only [scaleFn]; rw [h3, Pi.smul_apply]; simp [mul_left_comm]
      norm_map' := fun u => by
        rw [Lp.norm_def, Lp.norm_def]
        have h1 := hscale_norm_eq r hr u Set.univ
          (by simpa [Measure.restrict_univ] using Lp.aestronglyMeasurable u)
        rw [Set.preimage_univ, Measure.restrict_univ] at h1
        exact congrArg ENNReal.toReal
          ((eLpNorm_congr_ae (hmem_all r hr u).coeFn_toLp).trans h1) }
  have hscaleR_ae : ∀ (r : ℝ) (hr : 0 < r) (u : L2R n),
      ∀ᵐ x ∂volume, (scaleR r hr u : _ → ℝ) x = r ^ ((n : ℝ) / 2) * u (r • x) :=
    fun r hr u => (hmem_all r hr u).coeFn_toLp
  have hscaleR_inv : ∀ (u : L2R n), scaleR s hs (scaleR s⁻¹ (inv_pos.mpr hs) u) = u := fun u => by
    apply Lp.ext
    have hq := ae_of_smul_ae (ENNReal.ofReal_pos.mpr (by positivity : 0 < s ^ (n : ℝ))).ne'
      ((hmp_smul s hs).quasiMeasurePreserving.ae (hscaleR_ae s⁻¹ (inv_pos.mpr hs) u))
    filter_upwards [hscaleR_ae s hs (scaleR s⁻¹ (inv_pos.mpr hs) u), hq] with x h1 h2
    rw [h1, h2, inv_smul_smul₀ hs.ne', ← mul_assoc, ← Real.mul_rpow hs.le (inv_pos.mpr hs).le,
      mul_inv_cancel₀ hs.ne', Real.one_rpow, one_mul]
  -- Scaling preserves `IsH10Pair` with gradient multiplied by `r`.
  have hH10_scale : ∀ (r : ℝ) (hr : 0 < r) (S : Set (EuclideanSpace ℝ (Fin n)))
      (u : L2R n) (g : Fin n → L2R n),
      IsH10Pair S u g →
      IsH10Pair ((fun x => r • x) ⁻¹' S) (scaleR r hr u) (fun i => r • scaleR r hr (g i)) := by
    intro r hr S u g h
    let mapH : H1Ambient n →L[ℝ] H1Ambient n :=
      LinearMap.mkContinuous
        { toFun := fun p => WithLp.toLp 2 (scaleR r hr p.fst, WithLp.toLp 2 fun i => r • scaleR r hr (p.snd i))
          map_add' := fun p q => (WithLp.equiv 2 (L2R n × _)).injective
            (Prod.ext ((scaleR r hr).map_add _ _)
              ((WithLp.equiv 2 (Fin n → L2R n)).injective (funext fun i => by
                change r • scaleR r hr (p.snd i + q.snd i) = r • scaleR r hr (p.snd i) + r • scaleR r hr (q.snd i)
                rw [(scaleR r hr).map_add, smul_add])))
          map_smul' := fun c p => (WithLp.equiv 2 (L2R n × _)).injective
            (Prod.ext ((scaleR r hr).map_smul _ _)
              ((WithLp.equiv 2 (Fin n → L2R n)).injective (funext fun i => by
                change r • scaleR r hr (c • p.snd i) = c • (r • scaleR r hr (p.snd i))
                rw [(scaleR r hr).map_smul, smul_comm r c]))) }
        (max 1 r) (fun p => by
          change ‖WithLp.toLp 2 (scaleR r hr p.fst, WithLp.toLp 2 fun i => r • scaleR r hr (p.snd i))‖ ≤
            max 1 r * ‖p‖
          have hsq : ‖WithLp.toLp 2 (scaleR r hr p.fst, WithLp.toLp 2 fun i => r • scaleR r hr (p.snd i))‖ ^ 2 ≤
              (max 1 r * ‖p‖) ^ 2 := by
            rw [WithLp.prod_norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, mul_pow,
              WithLp.prod_norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
            change ‖scaleR r hr p.fst‖ ^ 2 + ∑ i : Fin n, ‖r • scaleR r hr (p.snd i)‖ ^ 2 ≤
              max 1 r ^ 2 * (‖p.fst‖ ^ 2 + ∑ i : Fin n, ‖p.snd i‖ ^ 2)
            simp only [(scaleR r hr).norm_map, norm_smul, Real.norm_eq_abs, abs_of_pos hr,
              mul_pow, ← Finset.mul_sum]
            have h1 : (1 : ℝ) ≤ (max 1 r) ^ 2 := by nlinarith [le_max_left (1 : ℝ) r]
            have h2 : r ^ 2 ≤ (max 1 r) ^ 2 := pow_le_pow_left₀ hr.le (le_max_right (1 : ℝ) r) 2
            nlinarith [sq_nonneg ‖p.fst‖,
              show 0 ≤ ∑ i : Fin n, ‖p.snd i‖ ^ 2 from Finset.sum_nonneg fun _ _ => sq_nonneg _]
          nlinarith [norm_nonneg (WithLp.toLp 2 (scaleR r hr p.fst, WithLp.toLp 2 fun i => r • scaleR r hr (p.snd i))),
            norm_nonneg p, show 0 ≤ max 1 r by positivity,
            mul_nonneg (show 0 ≤ max 1 r by positivity) (norm_nonneg p)])
    have hmem_map : mapH (WithLp.toLp 2 (u, WithLp.toLp 2 g)) ∈
        closure (testPairSet ((fun x => r • x) ⁻¹' S)) := by
      refine (image_closure_subset_closure_image mapH.continuous ⟨_, h, rfl⟩) |>
        closure_mono ?_
      rintro _ ⟨p, ⟨φ, hφ, hp_u, hp_g⟩, rfl⟩
      let ψ : EuclideanSpace ℝ (Fin n) → ℝ := fun x => r ^ ((n : ℝ) / 2) * φ (r • x)
      have hψ_test : TestFunction ((fun x => r • x) ⁻¹' S) ψ := by
        refine ⟨contDiff_const.mul (hφ.1.comp (contDiff_id.const_smul r)), ?_, ?_⟩
        · have h1 := hφ.2.1.comp_homeomorph (Homeomorph.smul (Units.mk0 r hr.ne'))
          exact h1.comp_left (by simp)
        · have hts : tsupport ψ ⊆ (fun x => r • x) ⁻¹' tsupport φ := by
            refine closure_minimal ?_ ((isClosed_tsupport φ).preimage (by fun_prop))
            intro x hx
            have : φ (r • x) ≠ 0 := by
              intro h0; exact hx (by simp [ψ, h0])
            exact subset_tsupport φ (Function.mem_support.mpr this)
          exact hts.trans (Set.preimage_mono hφ.2.2)
      refine ⟨ψ, hψ_test, ?_, fun i => ?_⟩
      · have hq := ae_of_smul_ae (ENNReal.ofReal_pos.mpr (by positivity : 0 < r ^ (n : ℝ))).ne'
          ((hmp_smul r hr).quasiMeasurePreserving.ae hp_u)
        filter_upwards [hscaleR_ae r hr p.fst, hq] with x h1 h2
        change (scaleR r hr p.fst : _ → ℝ) x = ψ x
        rw [h1, h2]
      · have hq := ae_of_smul_ae (ENNReal.ofReal_pos.mpr (by positivity : 0 < r ^ (n : ℝ))).ne'
          ((hmp_smul r hr).quasiMeasurePreserving.ae (hp_g i))
        filter_upwards [Lp.coeFn_smul r (scaleR r hr (p.snd i)), hscaleR_ae r hr (p.snd i), hq] with x h1 h2 h3
        change (r • scaleR r hr (p.snd i) : _ → ℝ) x = fderiv ℝ ψ x (EuclideanSpace.single i 1)
        rw [h1, Pi.smul_apply, smul_eq_mul, h2, h3]
        have hfd_sm : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) => r • y)
            (r • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) x :=
          (hasFDerivAt_id x).const_smul r
        have hfd_comp := ((hφ.1.differentiable (by simp) (r • x)).hasFDerivAt.comp x hfd_sm).const_mul
          (r ^ ((n : ℝ) / 2))
        have hψ_eq : ψ = fun y => r ^ ((n : ℝ) / 2) * (φ ∘ fun z => r • z) y := rfl
        rw [hψ_eq, hfd_comp.fderiv]
        simp [mul_left_comm]
    exact hmem_map
  -- Helper to cast `L2 S` along set equality `S₁ = S₂` without `▸` motive headaches.
  let castL2 {S₁ S₂ : Set (EuclideanSpace ℝ (Fin n))} (hS : S₁ = S₂) : L2 S₁ ≃ₗᵢ[ℝ] L2 S₂ :=
    by subst hS; exact LinearIsometryEquiv.refl ℝ (L2 S₁)
  have hcastL2_ae : ∀ {S₁ S₂ : Set (EuclideanSpace ℝ (Fin n))} (hS : S₁ = S₂)
      (v : L2 S₁) (f : EuclideanSpace ℝ (Fin n) → ℝ),
      (∀ᵐ x ∂(volume.restrict S₁), v x = f x) →
      ∀ᵐ x ∂(volume.restrict S₂), (castL2 hS v : _ → ℝ) x = f x := by
    intro S₁ S₂ hS v f h; subst hS; exact h
  have henergy_cast : ∀ {S₁ S₂ : Set (EuclideanSpace ℝ (Fin n))} (hS : S₁ = S₂) (v : L2 S₁),
      dirichletEnergy S₂ (castL2 hS v) = dirichletEnergy S₁ v := by
    intro S₁ S₂ hS v; subst hS; rfl
  -- Isometric equivalence `scaleO : L2 O ≃ₗᵢ[ℝ] L2 sO`.
  let scaleOMap (r : ℝ) (hr : 0 < r) (S : Set (EuclideanSpace ℝ (Fin n))) :
      L2 S →ₗᵢ[ℝ] L2 ((fun x => r • x) ⁻¹' S) :=
    { toFun := fun u => (hmem_scale r hr S u (Lp.aestronglyMeasurable u) (Lp.memLp u)).toLp (scaleFn r u)
      map_add' := fun u v => by
        apply Lp.ext
        have hmp := (hmp_smul r hr).restrict_preimage_emb (Homeomorph.smul (Units.mk0 r hr.ne')).measurableEmbedding S
        have hq0 := hmp.quasiMeasurePreserving.ae (Lp.coeFn_add u v)
        rw [Measure.restrict_smul] at hq0
        have hq := ae_of_smul_ae (ENNReal.ofReal_pos.mpr (by positivity : 0 < r ^ (n : ℝ))).ne' hq0
        let mu := hmem_scale r hr S u (Lp.aestronglyMeasurable u) (Lp.memLp u)
        let mv := hmem_scale r hr S v (Lp.aestronglyMeasurable v) (Lp.memLp v)
        let muv := hmem_scale r hr S ((u + v : L2 S) : _ → ℝ)
          (Lp.aestronglyMeasurable (u + v)) (Lp.memLp (u + v))
        filter_upwards [muv.coeFn_toLp, mu.coeFn_toLp, mv.coeFn_toLp, hq,
          Lp.coeFn_add (mu.toLp (scaleFn r u)) (mv.toLp (scaleFn r v))] with x h1 h2 h3 h4 h5
        change (muv.toLp (scaleFn r ((u + v : L2 S) : _ → ℝ)) : _ → ℝ) x =
          (mu.toLp (scaleFn r u) + mv.toLp (scaleFn r v) : _ → ℝ) x
        rw [h1, h5, Pi.add_apply, h2, h3]; dsimp only [scaleFn]; rw [h4, Pi.add_apply]; ring
      map_smul' := fun c u => by
        apply Lp.ext
        have hmp := (hmp_smul r hr).restrict_preimage_emb (Homeomorph.smul (Units.mk0 r hr.ne')).measurableEmbedding S
        have hq0 := hmp.quasiMeasurePreserving.ae (Lp.coeFn_smul c u)
        rw [Measure.restrict_smul] at hq0
        have hq := ae_of_smul_ae (ENNReal.ofReal_pos.mpr (by positivity : 0 < r ^ (n : ℝ))).ne' hq0
        let mu := hmem_scale r hr S u (Lp.aestronglyMeasurable u) (Lp.memLp u)
        let mcu := hmem_scale r hr S ((c • u : L2 S) : _ → ℝ)
          (Lp.aestronglyMeasurable (c • u)) (Lp.memLp (c • u))
        filter_upwards [mcu.coeFn_toLp, mu.coeFn_toLp, hq,
          Lp.coeFn_smul c (mu.toLp (scaleFn r u))] with x h1 h2 h3 h4
        change (mcu.toLp (scaleFn r ((c • u : L2 S) : _ → ℝ)) : _ → ℝ) x =
          (c • mu.toLp (scaleFn r u) : _ → ℝ) x
        rw [h1, h4, Pi.smul_apply, h2]; dsimp only [scaleFn]; rw [h3, Pi.smul_apply]; simp [mul_left_comm]
      norm_map' := fun u => by
        rw [Lp.norm_def, Lp.norm_def]
        exact congrArg ENNReal.toReal
          ((eLpNorm_congr_ae (hmem_scale r hr S u (Lp.aestronglyMeasurable u) (Lp.memLp u)).coeFn_toLp).trans
            (hscale_norm_eq r hr u S (Lp.aestronglyMeasurable u))) }
  -- Energy scaling inequality in one direction for any `(r, S)`.
  have henergy_le : ∀ (r : ℝ) (hr : 0 < r) (S : Set (EuclideanSpace ℝ (Fin n))) (u : L2 S),
      dirichletEnergy ((fun x => r • x) ⁻¹' S) (scaleOMap r hr S u) ≤
        ENNReal.ofReal (r ^ 2) * dirichletEnergy S u := fun r hr S u => by
    have hr2_0 : ENNReal.ofReal (r ^ 2) ≠ 0 := (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hr)).ne'
    change (⨅ p : L2R n × (Fin n → L2R n), ⨅ (_ : IsH10Pair _ p.1 p.2), ⨅ (_ : _), _) ≤
      ENNReal.ofReal (r ^ 2) * (⨅ p : L2R n × (Fin n → L2R n), ⨅ (_ : IsH10Pair S p.1 p.2), ⨅ (_ : _), _)
    rw [ennreal_mul_iInf hr2_0 ENNReal.ofReal_ne_top]
    refine le_iInf fun p => ?_
    rw [ennreal_mul_iInf hr2_0 ENNReal.ofReal_ne_top]
    refine le_iInf fun hp => ?_
    rw [ennreal_mul_iInf hr2_0 ENNReal.ofReal_ne_top]
    refine le_iInf fun hpu => ?_
    refine iInf_le_of_le (scaleR r hr p.1, fun i => r • scaleR r hr (p.2 i)) ?_
    refine iInf_le_of_le (hH10_scale r hr S p.1 p.2 hp) ?_
    have hae : ∀ᵐ x ∂(volume.restrict ((fun x => r • x) ⁻¹' S)),
        (scaleR r hr p.1 : _ → ℝ) x = (scaleOMap r hr S u : _ → ℝ) x := by
      have hmp := (hmp_smul r hr).restrict_preimage_emb (Homeomorph.smul (Units.mk0 r hr.ne')).measurableEmbedding S
      have hq0 := hmp.quasiMeasurePreserving.ae hpu
      rw [Measure.restrict_smul] at hq0
      have hq := ae_of_smul_ae (ENNReal.ofReal_pos.mpr (by positivity : 0 < r ^ (n : ℝ))).ne' hq0
      filter_upwards [ae_restrict_of_ae (hscaleR_ae r hr p.1),
        (hmem_scale r hr S u (Lp.aestronglyMeasurable u) (Lp.memLp u)).coeFn_toLp, hq] with x h1 h2 h3
      change (scaleR r hr p.1 : _ → ℝ) x =
        ((hmem_scale r hr S u (Lp.aestronglyMeasurable u) (Lp.memLp u)).toLp (scaleFn r u) : _ → ℝ) x
      rw [h1, h2]; dsimp only [scaleFn]; rw [h3]
    refine iInf_le_of_le hae (le_of_eq ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal,
      coe_nnNorm, coe_nnNorm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_pow (norm_nonneg _),
      ← ENNReal.ofReal_mul (sq_nonneg r), norm_smul, (scaleR r hr).norm_map,
      Real.norm_eq_abs, abs_of_pos hr, mul_pow]
  -- Construct `eO : L2 O ≃ₗᵢ[ℝ] L2 sO` from `scaleOMap s⁻¹` and `scaleOMap s`.
  have hcast_eq : ∀ (r : ℝ) (hr : 0 < r) (S : Set (EuclideanSpace ℝ (Fin n))) (v : L2 S),
      ∀ᵐ x ∂(volume.restrict ((fun x => r • x) ⁻¹' S)),
        (scaleOMap r hr S v : _ → ℝ) x = r ^ ((n : ℝ) / 2) * v (r • x) :=
    fun r hr S v => (hmem_scale r hr S v (Lp.aestronglyMeasurable v) (Lp.memLp v)).coeFn_toLp
  let toFunO : L2 O →ₗᵢ[ℝ] L2 sO :=
    (castL2 hpre_sO).toLinearIsometry.comp (scaleOMap s⁻¹ (inv_pos.mpr hs) O)
  let invFunO : L2 sO →ₗᵢ[ℝ] L2 O :=
    (castL2 hpre_O).toLinearIsometry.comp (scaleOMap s hs sO)
  have hleft_inv : ∀ u : L2 O, invFunO (toFunO u) = u := fun u => by
    apply Lp.ext
    have h1 : ∀ᵐ x ∂(volume.restrict O), (invFunO (toFunO u) : _ → ℝ) x =
        s ^ ((n : ℝ) / 2) * (toFunO u : _ → ℝ) (s • x) :=
      hcastL2_ae hpre_O (scaleOMap s hs sO (toFunO u)) _ (hcast_eq s hs sO (toFunO u))
    have h2 : ∀ᵐ y ∂(volume.restrict sO), (toFunO u : _ → ℝ) y =
        (s⁻¹) ^ ((n : ℝ) / 2) * u (s⁻¹ • y) :=
      hcastL2_ae hpre_sO (scaleOMap s⁻¹ (inv_pos.mpr hs) O u) _ (hcast_eq s⁻¹ (inv_pos.mpr hs) O u)
    have hmp := (hmp_smul s hs).restrict_preimage_emb (Homeomorph.smul (Units.mk0 s hs.ne')).measurableEmbedding sO
    have hq0 := hmp.quasiMeasurePreserving.ae h2
    rw [hpre_O, Measure.restrict_smul] at hq0
    have hq := ae_of_smul_ae (ENNReal.ofReal_pos.mpr (by positivity : 0 < s ^ (n : ℝ))).ne' hq0
    filter_upwards [h1, hq] with x hx1 hx2
    rw [hx1, hx2, inv_smul_smul₀ hs.ne', ← mul_assoc, ← Real.mul_rpow hs.le (inv_pos.mpr hs).le,
      mul_inv_cancel₀ hs.ne', Real.one_rpow, one_mul]
  have hright_inv : ∀ v : L2 sO, toFunO (invFunO v) = v := fun v => by
    apply Lp.ext
    have h1 : ∀ᵐ y ∂(volume.restrict sO), (toFunO (invFunO v) : _ → ℝ) y =
        (s⁻¹) ^ ((n : ℝ) / 2) * (invFunO v : _ → ℝ) (s⁻¹ • y) :=
      hcastL2_ae hpre_sO (scaleOMap s⁻¹ (inv_pos.mpr hs) O (invFunO v)) _
        (hcast_eq s⁻¹ (inv_pos.mpr hs) O (invFunO v))
    have h2 : ∀ᵐ x ∂(volume.restrict O), (invFunO v : _ → ℝ) x =
        s ^ ((n : ℝ) / 2) * v (s • x) :=
      hcastL2_ae hpre_O (scaleOMap s hs sO v) _ (hcast_eq s hs sO v)
    have hmp := (hmp_smul s⁻¹ (inv_pos.mpr hs)).restrict_preimage_emb
      (Homeomorph.smul (Units.mk0 s⁻¹ (inv_ne_zero hs.ne'))).measurableEmbedding O
    have hq0 := hmp.quasiMeasurePreserving.ae h2
    rw [hpre_sO, Measure.restrict_smul] at hq0
    have hq := ae_of_smul_ae (ENNReal.ofReal_pos.mpr (by positivity : 0 < s⁻¹ ^ (n : ℝ))).ne' hq0
    filter_upwards [h1, hq] with y hy1 hy2
    rw [hy1, hy2, smul_inv_smul₀ hs.ne', ← mul_assoc, ← Real.mul_rpow (inv_pos.mpr hs).le hs.le,
      inv_mul_cancel₀ hs.ne', Real.one_rpow, one_mul]
  let eO : L2 O ≃ₗᵢ[ℝ] L2 sO :=
    { toLinearMap := toFunO.toLinearMap
      invFun := invFunO
      left_inv := hleft_inv
      right_inv := hright_inv
      norm_map' := toFunO.norm_map }
  have hray_eq : ∀ u : L2 O,
      rayleigh sO (eO u) = ENNReal.ofReal (s ^ (-2 : ℝ)) * rayleigh O u := fun u => by
    have hs2 : ENNReal.ofReal (s ^ (-2 : ℝ)) = ENNReal.ofReal ((s⁻¹) ^ 2) := by
      congr 1; rw [inv_pow, Real.rpow_neg hs.le, Real.rpow_two]
    have hE1 : dirichletEnergy sO (eO u) ≤ ENNReal.ofReal (s ^ (-2 : ℝ)) * dirichletEnergy O u := by
      rw [hs2]
      change dirichletEnergy sO (castL2 hpre_sO (scaleOMap s⁻¹ (inv_pos.mpr hs) O u)) ≤ _
      rw [henergy_cast hpre_sO]
      exact henergy_le s⁻¹ (inv_pos.mpr hs) O u
    have hE2 : dirichletEnergy O u ≤ ENNReal.ofReal (s ^ 2) * dirichletEnergy sO (eO u) := by
      have h := henergy_le s hs sO (eO u)
      calc dirichletEnergy O u
          = dirichletEnergy O (invFunO (toFunO u)) := by rw [hleft_inv u]
        _ = dirichletEnergy O (castL2 hpre_O (scaleOMap s hs sO (eO u))) := rfl
        _ = dirichletEnergy ((fun x => s • x) ⁻¹' sO) (scaleOMap s hs sO (eO u)) := henergy_cast hpre_O _
        _ ≤ ENNReal.ofReal (s ^ 2) * dirichletEnergy sO (eO u) := h
    have hE_eq : dirichletEnergy sO (eO u) = ENNReal.ofReal (s ^ (-2 : ℝ)) * dirichletEnergy O u := by
      refine le_antisymm hE1 ?_
      have hmul := mul_le_mul_right hE2 (ENNReal.ofReal (s ^ (-2 : ℝ)))
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_two,
        ← Real.rpow_add hs, neg_add_cancel, Real.rpow_zero, ENNReal.ofReal_one, one_mul] at hmul
      exact hmul
    unfold rayleigh
    rw [hE_eq, eO.nnnorm_map, mul_div_assoc]
  -- Conclude via Courant–Fischer min–max!
  have hs2_0 : ENNReal.ofReal (s ^ (-2 : ℝ)) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hs (-2))).ne'
  change (⨅ W : Submodule ℝ (L2 sO), ⨅ (_ : Module.finrank ℝ W = k),
      ⨆ u ∈ W, ⨆ (_ : u ≠ 0), rayleigh sO u) =
    ENNReal.ofReal (s ^ (-2 : ℝ)) *
      (⨅ W : Submodule ℝ (L2 O), ⨅ (_ : Module.finrank ℝ W = k),
        ⨆ u ∈ W, ⨆ (_ : u ≠ 0), rayleigh O u)
  rw [ennreal_mul_iInf hs2_0 ENNReal.ofReal_ne_top]
  refine le_antisymm ?_ ?_
  · refine le_iInf fun W => ?_
    rw [ennreal_mul_iInf hs2_0 ENNReal.ofReal_ne_top]
    refine le_iInf fun hW => ?_
    let W' : Submodule ℝ (L2 sO) := W.map eO.toLinearMap
    have hW' : Module.finrank ℝ W' = k := by
      rw [LinearEquiv.finrank_map_eq eO.toLinearEquiv W, hW]
    refine iInf_le_of_le W' (iInf_le_of_le hW' ?_)
    refine iSup_le fun v => iSup_le fun hv => iSup_le fun hv0 => ?_
    obtain ⟨u, hu, rfl⟩ := hv
    have hu0 : u ≠ 0 := fun h => hv0 (by simp [h])
    change rayleigh sO (eO u) ≤ _
    rw [hray_eq u]
    have hle : rayleigh O u ≤ ⨆ w ∈ W, ⨆ (_ : w ≠ 0), rayleigh O w :=
      le_iSup_of_le u (le_iSup_of_le hu (le_iSup_of_le hu0 le_rfl))
    exact mul_le_mul_right hle (ENNReal.ofReal (s ^ (-2 : ℝ)))
  · refine le_iInf fun W' => le_iInf fun hW' => ?_
    let W : Submodule ℝ (L2 O) := W'.map eO.symm.toLinearMap
    have hW : Module.finrank ℝ W = k := by
      rw [LinearEquiv.finrank_map_eq eO.symm.toLinearEquiv W', hW']
    refine iInf_le_of_le W ?_
    rw [ennreal_mul_iInf hs2_0 ENNReal.ofReal_ne_top]
    refine iInf_le_of_le hW ?_
    rw [ENNReal.mul_iSup]
    refine iSup_le fun u => ?_
    rw [ENNReal.mul_iSup]
    refine iSup_le fun hu => ?_
    rw [ENNReal.mul_iSup]
    refine iSup_le fun hu0 => ?_
    obtain ⟨v, hv, rfl⟩ := hu
    have hv0 : v ≠ 0 := fun h => hu0 (by simp [h])
    have heq : rayleigh sO v = ENNReal.ofReal (s ^ (-2 : ℝ)) * rayleigh O (eO.symm v) := by
      simpa using hray_eq (eO.symm v)
    change ENNReal.ofReal (s ^ (-2 : ℝ)) * rayleigh O (eO.symm v) ≤ _
    rw [← heq]
    exact le_iSup_of_le v (le_iSup_of_le hv (le_iSup_of_le hv0 le_rfl))

end DirichletHalfOrder