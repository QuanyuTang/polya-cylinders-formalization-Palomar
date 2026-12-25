module

public import DirichletHalfOrder.Section

/-!
# Section inequality assembly (prop:section)

Standalone helpers and final proof of DirichletHalfOrder.section_ineq, split out from
DirichletHalfOrder.Section to keep module size and peak compile memory well within limits.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Real BigOperators Matrix InnerProductSpace Topology FourierTransform

namespace DirichletHalfOrder

section SectionIneqFinalProof

private theorem section_xKer_mixed_eq {m N : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin m))} (hD : MeasurableSet D) (hD_fin : volume D < ⊤)
    (T : Matrix (Fin N) (Fin N) ℝ) (hT : T.IsHermitian)
    (A : Fin N → EuclideanSpace ℝ (Fin m) → ℝ)
    (hA : ∀ i, Integrable (A i) volume) (hA2 : ∀ i, MemLp (A i) 2 volume)
    (hAS : ∀ i, MemLp (fun ξ => (sWt ξ : ℂ) * Ahat (A i) ξ) 2 volume)
    (hA_L2 : ∀ i, MemLp (Ahat (A i)) 2 volume)
    (hA_neg : ∀ i ξ, Ahat (A i) (-ξ) = starRingEnd ℂ (Ahat (A i) ξ)) :
    let c_m : ℝ := ((2 * Real.pi) ^ m)⁻¹
    let B₁ : Set (EuclideanSpace ℝ (Fin m)) := Metric.ball 0 1
    let q := matQ T hT
    c_m ^ 2 * ∫ p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) in B₁ ×ˢ B₁ᶜ,
      cWt p.1 * sWt p.2 * ‖xKer T hT A p.1 p.2‖ ^ 2 =
    (q * gramC A * q * gramS1 A).trace := by
  intro c_m B₁ q
  have hB_m : MeasurableSet B₁ := Metric.isOpen_ball.measurableSet
  have hC_int : ∀ i k, IntegrableOn (fun ξ => cWt ξ * (Ahat (A i) ξ * starRingEnd ℂ (Ahat (A k) ξ)).re) B₁ volume :=
    fun i k => ((cWt_continuous.mul (Complex.continuous_re.comp
      ((Ahat_continuous (hA i)).mul (Complex.continuous_conj.comp (Ahat_continuous (hA k)))))).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 1)).mono_set Metric.ball_subset_closedBall
  have hC_int_c : ∀ i k, IntegrableOn (fun ξ => (cWt ξ : ℂ) * (Ahat (A i) ξ * starRingEnd ℂ (Ahat (A k) ξ))) B₁ volume :=
    fun i k => ((Complex.continuous_ofReal.comp cWt_continuous).mul
      ((Ahat_continuous (hA i)).mul (Complex.continuous_conj.comp (Ahat_continuous (hA k))))).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 1) |>.mono_set Metric.ball_subset_closedBall
  have hS_int_c : ∀ j l, IntegrableOn (fun ζ => (sWt ζ : ℂ) * (starRingEnd ℂ (Ahat (A j) ζ) * Ahat (A l) ζ)) B₁ᶜ volume :=
    fun j l => (((memLp_conj (hAS j)).integrable_mul (hA_L2 l)).congr (Eventually.of_forall fun ζ => by
      simp [map_mul, Complex.conj_ofReal, mul_assoc])).integrableOn
  have hC_eq : ∀ i k, c_m * ∫ ξ in B₁, (cWt ξ : ℂ) * (Ahat (A i) ξ * starRingEnd ℂ (Ahat (A k) ξ)) = (gramC A i k : ℂ) := fun i k => by
    have him0 : (∫ ξ in B₁, (cWt ξ : ℂ) * (Ahat (A i) ξ * starRingEnd ℂ (Ahat (A k) ξ))).im = 0 := by
      have hconj : starRingEnd ℂ (∫ ξ in B₁, (cWt ξ : ℂ) * (Ahat (A i) ξ * starRingEnd ℂ (Ahat (A k) ξ))) =
          ∫ ξ in B₁, (cWt ξ : ℂ) * (Ahat (A i) ξ * starRingEnd ℂ (Ahat (A k) ξ)) := by
        rw [← integral_conj, ← integral_indicator hB_m, ← integral_indicator hB_m,
          ← (Measure.measurePreserving_neg volume).integral_comp (Homeomorph.neg _).measurableEmbedding]
        refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
        have hm : -ξ ∈ B₁ ↔ ξ ∈ B₁ := by simp [B₁, Metric.mem_ball]
        by_cases hξ : ξ ∈ B₁
        · simp only [Set.indicator_of_mem (hm.mpr hξ), Set.indicator_of_mem hξ, map_mul,
            Complex.conj_ofReal, starRingEnd_self_apply, hA_neg i ξ, hA_neg k ξ]
          have : cWt (-ξ) = cWt ξ := by unfold cWt; simp
          rw [this]
        · simp [Set.indicator_of_notMem (mt hm.mp hξ), Set.indicator_of_notMem hξ]
      have := congrArg Complex.im hconj; simp only [Complex.conj_im] at this; linarith
    have hre : (∫ ξ in B₁, (cWt ξ : ℂ) * (Ahat (A i) ξ * starRingEnd ℂ (Ahat (A k) ξ))).re =
        ∫ ξ, cWt ξ * (Ahat (A i) ξ * starRingEnd ℂ (Ahat (A k) ξ)).re := by
      rw [show (∫ ξ in B₁, (cWt ξ : ℂ) * (Ahat (A i) ξ * starRingEnd ℂ (Ahat (A k) ξ))).re =
          ∫ ξ in B₁, ((cWt ξ : ℂ) * (Ahat (A i) ξ * starRingEnd ℂ (Ahat (A k) ξ))).re from
          (Complex.reCLM.integral_comp_comm (hC_int_c i k)).symm, ← integral_indicator hB_m]
      refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
      by_cases hξ : ξ ∈ B₁
      · simp [Set.indicator_of_mem hξ, Complex.re_ofReal_mul]
      · have h0 : cWt ξ = 0 := cWt_eq_zero_of_one_le (by simpa [B₁, Metric.mem_ball] using hξ)
        simp [Set.indicator_of_notMem hξ, h0]
    unfold gramC; simp only [Matrix.of_apply]; apply Complex.ext
    · rw [Complex.re_ofReal_mul, hre, Complex.ofReal_re]
    · rw [Complex.im_ofReal_mul, him0, mul_zero, Complex.ofReal_im]
  have hS_eq : ∀ j l, c_m * ∫ ζ in B₁ᶜ, (sWt ζ : ℂ) * (starRingEnd ℂ (Ahat (A j) ζ) * Ahat (A l) ζ) = (gramS1 A l j : ℂ) := fun j l => by
    have hfull : ∫ ζ in B₁ᶜ, (sWt ζ : ℂ) * (starRingEnd ℂ (Ahat (A j) ζ) * Ahat (A l) ζ) =
        ∫ ζ, (sWt ζ : ℂ) * (starRingEnd ℂ (Ahat (A j) ζ) * Ahat (A l) ζ) := by
      rw [← integral_indicator hB_m.compl]; refine integral_congr_ae (Eventually.of_forall fun ζ => ?_)
      by_cases hζ : ζ ∈ B₁ᶜ
      · simp [Set.indicator_of_mem hζ]
      · have hlt : ‖ζ‖ < 1 := by simpa [B₁, Metric.mem_ball] using hζ
        have hs0 : sWt ζ = 0 := by
          unfold sWt; rw [max_eq_right (by nlinarith [norm_nonneg ζ]), Real.sqrt_zero]
        simp [Set.indicator_of_notMem hζ, hs0]
    rw [hfull]
    have him0 : (∫ ζ, (sWt ζ : ℂ) * (starRingEnd ℂ (Ahat (A j) ζ) * Ahat (A l) ζ)).im = 0 := by
      have hconj : starRingEnd ℂ (∫ ζ, (sWt ζ : ℂ) * (starRingEnd ℂ (Ahat (A j) ζ) * Ahat (A l) ζ)) =
          ∫ ζ, (sWt ζ : ℂ) * (starRingEnd ℂ (Ahat (A j) ζ) * Ahat (A l) ζ) := by
        rw [← integral_conj, ← (Measure.measurePreserving_neg volume).integral_comp (Homeomorph.neg _).measurableEmbedding]
        refine integral_congr_ae (Eventually.of_forall fun ζ => ?_)
        simp [map_mul, Complex.conj_ofReal, hA_neg j ζ, hA_neg l ζ, show sWt (-ζ) = sWt ζ by unfold sWt; simp]
      have := congrArg Complex.im hconj; simp only [Complex.conj_im] at this; linarith
    have hre : (∫ ζ, (sWt ζ : ℂ) * (starRingEnd ℂ (Ahat (A j) ζ) * Ahat (A l) ζ)).re =
        ∫ ζ, sWt ζ * (Ahat (A l) ζ * starRingEnd ℂ (Ahat (A j) ζ)).re := by
      have hsi : Integrable (fun ζ => (sWt ζ : ℂ) * (starRingEnd ℂ (Ahat (A j) ζ) * Ahat (A l) ζ)) volume :=
        ((memLp_conj (hAS j)).integrable_mul (hA_L2 l)).congr (Eventually.of_forall fun ζ => by
          simp [map_mul, Complex.conj_ofReal, mul_assoc])
      rw [show (∫ ζ, (sWt ζ : ℂ) * (starRingEnd ℂ (Ahat (A j) ζ) * Ahat (A l) ζ)).re =
          ∫ ζ, ((sWt ζ : ℂ) * (starRingEnd ℂ (Ahat (A j) ζ) * Ahat (A l) ζ)).re from
          (Complex.reCLM.integral_comp_comm hsi).symm]
      refine integral_congr_ae (Eventually.of_forall fun ζ => ?_)
      dsimp only; rw [Complex.re_ofReal_mul, mul_comm (starRingEnd ℂ _)]
    unfold gramS1; simp only [Matrix.of_apply]; apply Complex.ext
    · rw [Complex.re_ofReal_mul, hre, Complex.ofReal_re]
    · rw [Complex.im_ofReal_mul, him0, mul_zero, Complex.ofReal_im]
  have hvol_prod : (volume : Measure (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m))).restrict (B₁ ×ˢ B₁ᶜ) =
      (volume.restrict B₁).prod (volume.restrict B₁ᶜ) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  have hlhs_c : ((c_m ^ 2 * ∫ p in B₁ ×ˢ B₁ᶜ, cWt p.1 * sWt p.2 * ‖xKer T hT A p.1 p.2‖ ^ 2 : ℝ) : ℂ) =
      ((q * gramC A * q * gramS1 A).trace : ℂ) := by
    rw [Complex.ofReal_mul]
    rw [show ((∫ p in B₁ ×ˢ B₁ᶜ, cWt p.1 * sWt p.2 * ‖xKer T hT A p.1 p.2‖ ^ 2 : ℝ) : ℂ) =
        ∫ p in B₁ ×ˢ B₁ᶜ, ((cWt p.1 * sWt p.2 * ‖xKer T hT A p.1 p.2‖ ^ 2 : ℝ) : ℂ) from
      (integral_ofReal (f := fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) =>
        cWt p.1 * sWt p.2 * ‖xKer T hT A p.1 p.2‖ ^ 2)).symm]
    have hexp : ∀ p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m),
        ((cWt p.1 * sWt p.2 * ‖xKer T hT A p.1 p.2‖ ^ 2 : ℝ) : ℂ) =
        ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N,
          ((q i j * q k l : ℝ) : ℂ) *
          (((cWt p.1 : ℂ) * (Ahat (A i) p.1 * starRingEnd ℂ (Ahat (A k) p.1))) *
           ((sWt p.2 : ℂ) * (starRingEnd ℂ (Ahat (A j) p.2) * Ahat (A l) p.2))) := fun p => by
      have hnorm : ((‖xKer T hT A p.1 p.2‖ ^ 2 : ℝ) : ℂ) =
          xKer T hT A p.1 p.2 * starRingEnd ℂ (xKer T hT A p.1 p.2) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [Complex.ofReal_mul, Complex.ofReal_mul, hnorm]
      unfold xKer; simp only [map_sum, map_mul, Complex.conj_ofReal, starRingEnd_self_apply,
        Finset.sum_mul, Finset.mul_sum]
      have hswap4 : ∀ g : Fin N → Fin N → Fin N → Fin N → ℂ,
          ∑ i, ∑ j, ∑ k, ∑ l, g i j k l = ∑ k, ∑ l, ∑ i, ∑ j, g i j k l := fun g => by
        calc ∑ i, ∑ j, ∑ k, ∑ l, g i j k l
            = ∑ i, ∑ k, ∑ j, ∑ l, g i j k l := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ k, ∑ i, ∑ j, ∑ l, g i j k l := Finset.sum_comm
          _ = ∑ k, ∑ i, ∑ l, ∑ j, g i j k l := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ k, ∑ l, ∑ i, ∑ j, g i j k l := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      rw [hswap4]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by
          dsimp only [q]; push_cast; ring
    simp_rw [hexp]
    rw [show (∫ p in B₁ ×ˢ B₁ᶜ, _) = ∫ p, _ ∂((volume.restrict B₁).prod (volume.restrict B₁ᶜ)) by rw [← hvol_prod]]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
        integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ =>
          ((hC_int_c i k).mul_prod (hS_int_c j l)).const_mul _]
    have hpull : ∀ i j k l,
        (∫ p, ((q i j * q k l : ℝ) : ℂ) *
          (((cWt p.1 : ℂ) * (Ahat (A i) p.1 * starRingEnd ℂ (Ahat (A k) p.1))) *
           ((sWt p.2 : ℂ) * (starRingEnd ℂ (Ahat (A j) p.2) * Ahat (A l) p.2)))
          ∂((volume.restrict B₁).prod (volume.restrict B₁ᶜ))) =
        ((q i j * q k l : ℝ) : ℂ) *
          ((∫ ξ in B₁, (cWt ξ : ℂ) * (Ahat (A i) ξ * starRingEnd ℂ (Ahat (A k) ξ))) *
           (∫ ζ in B₁ᶜ, (sWt ζ : ℂ) * (starRingEnd ℂ (Ahat (A j) ζ) * Ahat (A l) ζ))) := fun i j k l => by
      rw [integral_const_mul]
      congr 1
      exact integral_prod_mul (μ := volume.restrict B₁) (ν := volume.restrict B₁ᶜ)
        (f := fun ξ => (cWt ξ : ℂ) * (Ahat (A i) ξ * starRingEnd ℂ (Ahat (A k) ξ)))
        (g := fun ζ => (sWt ζ : ℂ) * (starRingEnd ℂ (Ahat (A j) ζ) * Ahat (A l) ζ))
    simp_rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ =>
        integrable_finsetSum _ fun l _ => ((hC_int_c _ k).mul_prod (hS_int_c j l)).const_mul _,
      integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ =>
        ((hC_int_c _ k).mul_prod (hS_int_c _ l)).const_mul _,
      integral_finsetSum _ fun l _ => ((hC_int_c _ _).mul_prod (hS_int_c _ l)).const_mul _,
      hpull]
    rw [Complex.ofReal_pow, sq, mul_assoc, Finset.mul_sum, Finset.mul_sum]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul]
    have hq_sym : ∀ i j, q j i = q i j := fun i j => by
      have hs : qᵀ = q := by unfold q matQ; rw [Matrix.transpose_smul]; congr 1; exact (symMatFun_isSymm _ hT).eq
      have := congrFun (congrFun hs i) j; rwa [Matrix.transpose_apply] at this
    rw [show ∑ i : Fin N, (∑ x : Fin N, (∑ x_1 : Fin N, (∑ x_2 : Fin N, (q i x_2 : ℂ) * (gramC A x_2 x_1 : ℂ)) * (q x_1 x : ℂ)) * (gramS1 A x i : ℂ)) =
        ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N,
          (q i k : ℂ) * (gramC A k l : ℂ) * (q l j : ℂ) * (gramS1 A j i : ℂ) by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp_rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]]
    rw [show ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N,
          (q i k : ℂ) * (gramC A k l : ℂ) * (q l j : ℂ) * (gramS1 A j i : ℂ) =
        ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N,
          (q i j : ℂ) * (q k l : ℂ) * (gramC A i k : ℂ) * (gramS1 A l j : ℂ) by
      calc ∑ i, ∑ j, ∑ k, ∑ l, (q i k : ℂ) * (gramC A k l : ℂ) * (q l j : ℂ) * (gramS1 A j i : ℂ)
          = ∑ i, ∑ k, ∑ j, ∑ l, (q i k : ℂ) * (gramC A k l : ℂ) * (q l j : ℂ) * (gramS1 A j i : ℂ) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ k, ∑ i, ∑ j, ∑ l, (q i k : ℂ) * (gramC A k l : ℂ) * (q l j : ℂ) * (gramS1 A j i : ℂ) := Finset.sum_comm
        _ = ∑ k, ∑ i, ∑ l, ∑ j, (q i k : ℂ) * (gramC A k l : ℂ) * (q l j : ℂ) * (gramS1 A j i : ℂ) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ i, ∑ j, ∑ k, ∑ l, (q i j : ℂ) * (q k l : ℂ) * (gramC A i k : ℂ) * (gramS1 A l j : ℂ) :=
              Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
                Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by
                  rw [hq_sym i j]; ring]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [show (c_m : ℂ) * ((c_m : ℂ) * (((q i j : ℂ) * (q k l : ℂ)) *
          ((∫ ξ in B₁, (cWt ξ : ℂ) * (Ahat (A i) ξ * starRingEnd ℂ (Ahat (A k) ξ))) *
           (∫ ζ in B₁ᶜ, (sWt ζ : ℂ) * (starRingEnd ℂ (Ahat (A j) ζ) * Ahat (A l) ζ))))) =
        ((q i j : ℂ) * (q k l : ℂ)) *
          ((c_m : ℂ) * ∫ ξ in B₁, (cWt ξ : ℂ) * (Ahat (A i) ξ * starRingEnd ℂ (Ahat (A k) ξ))) *
          ((c_m : ℂ) * ∫ ζ in B₁ᶜ, (sWt ζ : ℂ) * (starRingEnd ℂ (Ahat (A j) ζ) * Ahat (A l) ζ)) by ring,
      hC_eq i k, hS_eq j l]
  have hre_c := congrArg Complex.re hlhs_c
  simpa only [Complex.ofReal_re] using hre_c


private theorem section_bessel_G_le_CQ {m N : ℕ} {ι : Type*} [DecidableEq ι]
    {D : Set (EuclideanSpace ℝ (Fin m))} (hD : MeasurableSet D) (hD_fin : volume D < ⊤)
    (A : Fin N → EuclideanSpace ℝ (Fin m) → ℝ)
    (hA : ∀ i, Integrable (A i) volume)
    (e : ι → Lp ℝ 2 (volume.restrict D)) (μ : ι → ℝ)
    (he_orth : Orthonormal ℝ e) (hμ_bd : ∀ α, 0 < μ α ∧ μ α ≤ 1)
    (hlCheck_ex : ∀ α : ι,
      MemLp (lCheckFun (e α)) 2 volume ∧
      (∀ β : ι, ∫ y, lCheckFun (e α) y * lCheckFun (e β) y = if α = β then μ α else 0) ∧
      (lCheckFun (e α) =ᵐ[volume.restrict D] fun y => μ α * e α y))
    (F : Finset ι) :
    let vVec : ι → Fin N → ℝ := fun α i => (Real.sqrt (μ α))⁻¹ * ∫ y in D, e α y * cFun (A i) y
    let gramCQ : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i j => ∫ y in Dᶜ, cFun (A i) y * cFun (A j) y
    ∀ u : Fin N → ℝ,
      ∑ α ∈ F, gFun (μ α) * (u ⬝ᵥ vVec α) ^ 2 ≤ u ⬝ᵥ gramCQ.mulVec u := by
  intro vVec gramCQ u
  let μD : Measure (EuclideanSpace ℝ (Fin m)) := volume.restrict D
  haveI : IsFiniteMeasure μD := ⟨by simp [μD, hD_fin]⟩
  let f (y : EuclideanSpace ℝ (Fin m)) : ℝ := ∑ i, u i * cFun (A i) y
  have hf2 : MemLp f 2 volume := by
    have : ∀ t : Finset (Fin N), MemLp (fun y => ∑ i ∈ t, u i * cFun (A i) y) 2 volume := fun t => by
      classical induction t using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        exact MemLp.ae_eq (Eventually.of_forall fun y => (Finset.sum_insert (f := fun i => u i * cFun (A i) y) ha).symm)
          (((cFun_memLp (hA a)).const_mul _).add ih)
    exact this Finset.univ
  have hdot_eq : ∀ α, u ⬝ᵥ vVec α = (Real.sqrt (μ α))⁻¹ * ∫ y in D, e α y * f y := fun α => by
    dsimp only [dotProduct, vVec, f]
    rw [show (fun y => e α y * ∑ i, u i * cFun (A i) y) =
      fun y => ∑ i, u i * (e α y * cFun (A i) y) by ext y; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring,
      integral_finsetSum _ fun i _ => (by
        obtain ⟨Mf, hMf⟩ := cFun_bounded (hA i)
        exact (((Lp.memLp (e α)).integrable one_le_two).norm.const_mul Mf).mono'
          ((Lp.aestronglyMeasurable (e α)).mul (cFun_continuous (hA i)).aestronglyMeasurable)
          (Eventually.of_forall fun y => by
            change ‖e α y * cFun (A i) y‖ ≤ Mf * ‖e α y‖
            rw [norm_mul, Real.norm_eq_abs, mul_comm Mf]
            exact mul_le_mul_of_nonneg_left (hMf y) (abs_nonneg _)) |>.const_mul _),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by rw [integral_const_mul]; ring
  have hg_le : ∀ α, gFun (μ α) * (u ⬝ᵥ vVec α) ^ 2 ≤
      (1 - μ α) * (u ⬝ᵥ vVec α) ^ 2 := fun α =>
    mul_le_mul_of_nonneg_right (gFun_le_one_sub (hμ_bd α).1.le (hμ_bd α).2) (sq_nonneg _)
  -- Apply `W_finite_ineq`? No, just use `0 ≤ ∫ (f - ∑_{α ∈ F} c_α g_α)² - (1) ∫_D ...`?
  -- Actually `h_α = D.indicator (e α) - lCheckFun (e α)` gives `∫ h_α² = 1 - μ α` and `∫ h_α * f = (1 - μ α) ∫_D e α * f`!
  -- Even simpler: `∑_{α ∈ F} (1 - μ α) * (u · v_α)² ≤ ∫_{Dᶜ} f²` by Bessel on `Dᶜ`!
  -- Wait: `∫_D f * lCheckFun (e α) = μ α * ∫_D f * e α`, AND `∫_{ℝ^m} f * lCheckFun (e α) = ∫_D f * e α`!
  -- So `∫_{Dᶜ} f * lCheckFun (e α) = (1 - μ α) * ∫_D f * e α`!
  -- AND `∫_{Dᶜ} lCheckFun (e α) * lCheckFun (e β) = μ α * (1 - μ α) * δ_{αβ}`!
  let φ (α : ι) (y : EuclideanSpace ℝ (Fin m)) : ℝ :=
    (Real.sqrt (μ α * (1 - μ α)))⁻¹ * lCheckFun (e α) y
  have hD_in : ∀ α β, ∫ y in D, lCheckFun (e α) y * lCheckFun (e β) y =
      if α = β then μ α ^ 2 else 0 := fun α β => by
    have hc : ∫ y in D, lCheckFun (e α) y * lCheckFun (e β) y =
        ∫ y in D, (μ α * μ β) * (e α y * e β y) :=
      integral_congr_ae (by
        filter_upwards [(hlCheck_ex α).2.2, (hlCheck_ex β).2.2] with y h1 h2; rw [h1, h2]; ring)
    rw [hc, integral_const_mul]
    have hinner : ∫ a in D, e α a * e β a = ⟪e β, e α⟫_ℝ := by
      rw [L2.inner_def]; rfl
    rw [hinner]
    have hor := orthonormal_iff_ite.mp he_orth β α
    rw [hor]; by_cases h : α = β <;> simp [h, eq_comm, sq]
  have hDc_in : ∀ α β, ∫ y in Dᶜ, lCheckFun (e α) y * lCheckFun (e β) y =
      if α = β then μ α * (1 - μ α) else 0 := fun α β => by
    have htot := (hlCheck_ex α).2.1 β
    have hadd := integral_add_compl hD ((hlCheck_ex α).1.integrable_mul (hlCheck_ex β).1)
    dsimp only [Pi.mul_apply] at hadd
    rw [hD_in α β] at hadd; rw [htot] at hadd
    by_cases h : α = β <;> simp [h] at hadd ⊢ <;> linarith
  have hf_lCheck : ∀ α, ∫ y in Dᶜ, f y * lCheckFun (e α) y = (1 - μ α) * ∫ y in D, e α y * f y := fun α => by
    have hsum_all : ∫ y, f y * lCheckFun (e α) y = ∫ y in D, e α y * f y := by
      -- `f = ∑ u_i cFun (A i)` has Fourier transform supported in `B₁`, and `lCheckFun (e α)` is `Ahat (D.indicator (e α))` on `B₁`!
      have hstep : ∀ i, ∫ y, cFun (A i) y * lCheckFun (e α) y = ∫ y in D, e α y * cFun (A i) y := fun i => by
        rw [cFun_inner_lCheck_eq hD hD_fin (hA i) (e α), ← spatial_inner_cFun_eq_D hD hD_fin (e α) (hA i)]
      dsimp only [f]
      rw [show (fun y => (∑ i, u i * cFun (A i) y) * lCheckFun (e α) y) =
        fun y => ∑ i, u i * (cFun (A i) y * lCheckFun (e α) y) by
          ext y; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring]
      rw [integral_finsetSum (s := Finset.univ) (f := fun i y => u i * (cFun (A i) y * lCheckFun (e α) y))
        fun i _ => ((cFun_memLp (hA i)).integrable_mul (hlCheck_ex α).1).const_mul _]
      rw [show (fun y => e α y * ∑ i, u i * cFun (A i) y) =
        fun y => ∑ i, u i * (e α y * cFun (A i) y) by
          ext y; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring,
        integral_finsetSum _ fun i _ => (by
          obtain ⟨Mf, hMf⟩ := cFun_bounded (hA i)
          exact (((Lp.memLp (e α)).integrable one_le_two).norm.const_mul Mf).mono'
            ((Lp.aestronglyMeasurable (e α)).mul (cFun_continuous (hA i)).aestronglyMeasurable)
            (Eventually.of_forall fun y => by
              change ‖e α y * cFun (A i) y‖ ≤ Mf * ‖e α y‖
              rw [norm_mul, Real.norm_eq_abs, mul_comm Mf]
              exact mul_le_mul_of_nonneg_left (hMf y) (abs_nonneg _)) |>.const_mul _)]
      exact Finset.sum_congr rfl fun i _ => by rw [integral_const_mul, integral_const_mul, hstep i]
    have hD_f : ∫ y in D, f y * lCheckFun (e α) y = μ α * ∫ y in D, e α y * f y := by
      have hc : ∫ y in D, f y * lCheckFun (e α) y = ∫ y in D, μ α * (e α y * f y) :=
        integral_congr_ae (((hlCheck_ex α).2.2).mono fun y hy => by dsimp only; rw [hy]; ring)
      rw [hc, integral_const_mul]
    have hadd := integral_add_compl hD (hf2.integrable_mul (hlCheck_ex α).1)
    change (∫ y in D, f y * lCheckFun (e α) y) + (∫ y in Dᶜ, f y * lCheckFun (e α) y) =
      ∫ y, f y * lCheckFun (e α) y at hadd
    linarith
  -- Finite Bessel inequality on `Dᶜ`: `0 ≤ ∫_{Dᶜ} (f - ∑_{α ∈ F'} c_α lCheckFun (e α))²` with `c_α = (1/μ_α) ∫_D e_α f`!
  let F' : Finset ι := F.filter (fun α => μ α < 1)
  have hnn : 0 ≤ ∫ y in Dᶜ, (f y - ∑ α ∈ F', ((μ α)⁻¹ * ∫ z in D, e α z * f z) * lCheckFun (e α) y) ^ 2 :=
    setIntegral_nonneg hD.compl fun _ _ => sq_nonneg _
  have hsum_l2 : MemLp (fun y => ∑ α ∈ F', ((μ α)⁻¹ * ∫ z in D, e α z * f z) * lCheckFun (e α) y) 2 (volume.restrict Dᶜ) := by
    have : ∀ t : Finset ι, MemLp (fun y => ∑ α ∈ t, ((μ α)⁻¹ * ∫ z in D, e α z * f z) * lCheckFun (e α) y) 2 (volume.restrict Dᶜ) := fun t => by
      classical induction t using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        exact MemLp.ae_eq (Eventually.of_forall fun y => (Finset.sum_insert (f := fun α => ((μ α)⁻¹ * ∫ z in D, e α z * f z) * lCheckFun (e α) y) ha).symm)
          ((((hlCheck_ex a).1.mono_measure Measure.restrict_le_self).const_mul _).add ih)
    exact this F'
  have hfDc := hf2.mono_measure (Measure.restrict_le_self (s := Dᶜ))
  have hexp : ∫ y in Dᶜ, (f y - ∑ α ∈ F', ((μ α)⁻¹ * ∫ z in D, e α z * f z) * lCheckFun (e α) y) ^ 2 =
      (∫ y in Dᶜ, f y ^ 2) - ∑ α ∈ F', (1 - μ α) * (u ⬝ᵥ vVec α) ^ 2 := by
    let c (α : ι) : ℝ := (μ α)⁻¹ * ∫ z in D, e α z * f z
    have hcross : ∫ y in Dᶜ, f y * ∑ α ∈ F', c α * lCheckFun (e α) y =
        ∑ α ∈ F', (1 - μ α) * (u ⬝ᵥ vVec α) ^ 2 := by
      rw [show (fun y => f y * ∑ α ∈ F', c α * lCheckFun (e α) y) =
        fun y => ∑ α ∈ F', c α * (f y * lCheckFun (e α) y) by ext y; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring]
      rw [integral_finsetSum (s := F') (f := fun α y => c α * (f y * lCheckFun (e α) y))
        fun α _ => (hfDc.integrable_mul ((hlCheck_ex α).1.mono_measure Measure.restrict_le_self)).const_mul _]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [integral_const_mul, hf_lCheck α, hdot_eq α, mul_pow, inv_pow,
        Real.sq_sqrt (hμ_bd α).1.le]; dsimp only [c]; ring
    have hsq : ∫ y in Dᶜ, (∑ α ∈ F', c α * lCheckFun (e α) y) ^ 2 =
        ∑ α ∈ F', (1 - μ α) * (u ⬝ᵥ vVec α) ^ 2 := by
      rw [show (fun y => (∑ α ∈ F', c α * lCheckFun (e α) y) ^ 2) =
        fun y => ∑ α ∈ F', ∑ β ∈ F', c α * c β * (lCheckFun (e α) y * lCheckFun (e β) y) by
          ext y; rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun α _ => ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun β _ => by ring]
      rw [integral_finsetSum (s := F') (f := fun α y => ∑ β ∈ F', c α * c β * (lCheckFun (e α) y * lCheckFun (e β) y))
        fun α _ => integrable_finsetSum _ fun β _ =>
          (((hlCheck_ex α).1.mono_measure Measure.restrict_le_self).integrable_mul
            ((hlCheck_ex β).1.mono_measure Measure.restrict_le_self)).const_mul _]
      refine Finset.sum_congr rfl fun α hα => ?_
      rw [integral_finsetSum (s := F') (f := fun β y => c α * c β * (lCheckFun (e α) y * lCheckFun (e β) y))
        fun β _ =>
          (((hlCheck_ex α).1.mono_measure Measure.restrict_le_self).integrable_mul
            ((hlCheck_ex β).1.mono_measure Measure.restrict_le_self)).const_mul _]
      have : ∑ β ∈ F', ∫ y in Dᶜ, c α * c β * (lCheckFun (e α) y * lCheckFun (e β) y) =
          ∑ β ∈ F', if α = β then c α ^ 2 * (μ α * (1 - μ α)) else 0 :=
        Finset.sum_congr rfl fun β _ => by
          rw [integral_const_mul, hDc_in α β]; by_cases h : α = β <;> simp [h, sq]
      rw [this, Finset.sum_ite_eq F' α, if_pos hα, hdot_eq α]
      simp only [mul_pow, inv_pow, Real.sq_sqrt (hμ_bd α).1.le, c]
      have hne : μ α ≠ 0 := (hμ_bd α).1.ne'
      field_simp [hne]
    have ha1 := integral_add (hfDc.integrable_sq.sub ((hfDc.integrable_mul hsum_l2).const_mul 2)) hsum_l2.integrable_sq
    have hs1 := integral_sub hfDc.integrable_sq ((hfDc.integrable_mul hsum_l2).const_mul 2)
    have hm1 := integral_const_mul (2 : ℝ) (fun y => f y * ∑ α ∈ F', c α * lCheckFun (e α) y) (μ := volume.restrict Dᶜ)
    change (∫ y in Dᶜ, (f y ^ 2 - 2 * (f y * ∑ α ∈ F', c α * lCheckFun (e α) y)) + (∑ α ∈ F', c α * lCheckFun (e α) y) ^ 2) =
      (∫ y in Dᶜ, f y ^ 2 - 2 * (f y * ∑ α ∈ F', c α * lCheckFun (e α) y)) +
      ∫ y in Dᶜ, (∑ α ∈ F', c α * lCheckFun (e α) y) ^ 2 at ha1
    change (∫ y in Dᶜ, f y ^ 2 - 2 * (f y * ∑ α ∈ F', c α * lCheckFun (e α) y)) =
      (∫ y in Dᶜ, f y ^ 2) - ∫ y in Dᶜ, 2 * (f y * ∑ α ∈ F', c α * lCheckFun (e α) y) at hs1
    rw [show (fun y => (f y - ∑ α ∈ F', c α * lCheckFun (e α) y) ^ 2) =
      fun y => (f y ^ 2 - 2 * (f y * ∑ α ∈ F', c α * lCheckFun (e α) y)) +
        (∑ α ∈ F', c α * lCheckFun (e α) y) ^ 2 by ext y; ring,
      ha1, hs1, hm1, hcross, hsq]; ring
  have hF_eq_F' : ∑ α ∈ F, (1 - μ α) * (u ⬝ᵥ vVec α) ^ 2 =
      ∑ α ∈ F', (1 - μ α) * (u ⬝ᵥ vVec α) ^ 2 := by
    rw [show F' = F.filter (fun α => μ α < 1) from rfl]
    symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun α hα hnot => ?_
    have : μ α = 1 := le_antisymm (hμ_bd α).2 (by simpa [hα] using hnot)
    simp [this]
  have hCQ_eq : u ⬝ᵥ gramCQ.mulVec u = ∫ y in Dᶜ, f y ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, gramCQ, Matrix.of_apply]
    have hpt : (fun y => f y ^ 2) = fun y => ∑ i, ∑ j, u i * u j * (cFun (A i) y * cFun (A j) y) := funext fun y => by
      dsimp only [f]; rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    symm
    rw [hpt, integral_finsetSum (s := Finset.univ) (f := fun i y => ∑ j, u i * u j * (cFun (A i) y * cFun (A j) y))
      fun i _ => integrable_finsetSum _ fun j _ =>
        (((cFun_memLp (hA i)).mono_measure Measure.restrict_le_self).integrable_mul
          ((cFun_memLp (hA j)).mono_measure Measure.restrict_le_self)).const_mul _]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum (s := Finset.univ) (f := fun j y => u i * u j * (cFun (A i) y * cFun (A j) y))
      fun j _ =>
        (((cFun_memLp (hA i)).mono_measure Measure.restrict_le_self).integrable_mul
          ((cFun_memLp (hA j)).mono_measure Measure.restrict_le_self)).const_mul _, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [integral_const_mul]; ring
  calc ∑ α ∈ F, gFun (μ α) * (u ⬝ᵥ vVec α) ^ 2
      ≤ ∑ α ∈ F, (1 - μ α) * (u ⬝ᵥ vVec α) ^ 2 := Finset.sum_le_sum fun α _ => hg_le α
    _ = ∑ α ∈ F', (1 - μ α) * (u ⬝ᵥ vVec α) ^ 2 := hF_eq_F'
    _ ≤ ∫ y in Dᶜ, f y ^ 2 := by linarith [hnn, hexp]
    _ = u ⬝ᵥ gramCQ.mulVec u := hCQ_eq.symm


private theorem section_bessel_R_minus_Rsq {m : ℕ} {ι : Type*} [DecidableEq ι]
    {D : Set (EuclideanSpace ℝ (Fin m))} (hD : MeasurableSet D) (hD_fin : volume D < ⊤)
    (e : ι → Lp ℝ 2 (volume.restrict D)) (μ : ι → ℝ)
    (he_orth : Orthonormal ℝ e) (hμ_bd : ∀ α, 0 < μ α ∧ μ α ≤ 1)
    (hlCheck_ex : ∀ α : ι,
      MemLp (lCheckFun (e α)) 2 volume ∧
      (∀ β : ι, ∫ y, lCheckFun (e α) y * lCheckFun (e β) y = if α = β then μ α else 0) ∧
      (lCheckFun (e α) =ᵐ[volume.restrict D] fun y => μ α * e α y))
    (hbHat_orth : ∀ α β : ι,
      ((2 * Real.pi) ^ m)⁻¹ * ∫ ξ in Metric.ball (0 : EuclideanSpace ℝ (Fin m)) 1,
        (((Real.sqrt (μ α))⁻¹ : ℂ) * Ahat (D.indicator (e α)) ξ) *
        starRingEnd ℂ (((Real.sqrt (μ β))⁻¹ : ℂ) * Ahat (D.indicator (e β)) ξ) =
      if α = β then 1 else 0)
    (F : Finset ι) :
    let c_m : ℝ := ((2 * Real.pi) ^ m)⁻¹
    let B₁ : Set (EuclideanSpace ℝ (Fin m)) := Metric.ball 0 1
    let bHat : ι → EuclideanSpace ℝ (Fin m) → ℂ := fun α ξ => ((Real.sqrt (μ α))⁻¹ : ℂ) * Ahat (D.indicator (e α)) ξ
    ∑ α ∈ F, μ α * (1 - μ α) * (c_m * ∫ ξ in B₁, cSqWt ξ * ‖bHat α ξ‖ ^ 2) ≤
      c_m ^ 2 * ∫ p in B₁ ×ˢ B₁ᶜ, cSqWt p.1 * ‖chiHat D (p.1 - p.2)‖ ^ 2 := by
  intro c_m B₁ bHat
  have hc_pos : 0 < c_m := by positivity [Real.pi_pos]
  have hB_m : MeasurableSet B₁ := Metric.isOpen_ball.measurableSet
  have hB_fin : volume B₁ < ⊤ := measure_ball_lt_top
  let μD : Measure (EuclideanSpace ℝ (Fin m)) := volume.restrict D
  haveI : IsFiniteMeasure μD := ⟨by simp [μD, hD_fin]⟩
  let F' : Finset ι := F.filter (fun α => μ α < 1)
  have hpt : ∀ ξ ∈ B₁,
      ∑ α ∈ F, μ α * (1 - μ α) * ‖bHat α ξ‖ ^ 2 ≤
      c_m * ∫ ζ in B₁ᶜ, ‖chiHat D (ξ - ζ)‖ ^ 2 := fun ξ hξ => by
    have hF_eq_F' : ∑ α ∈ F, μ α * (1 - μ α) * ‖bHat α ξ‖ ^ 2 =
        ∑ α ∈ F', (1 - μ α) * ‖Ahat (D.indicator (e α)) ξ‖ ^ 2 := by
      have h1 : ∀ α : ι, μ α * (1 - μ α) * ‖bHat α ξ‖ ^ 2 = (1 - μ α) * ‖Ahat (D.indicator (e α)) ξ‖ ^ 2 := fun α => by
        dsimp only [bHat]
        rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
          mul_pow, inv_pow, Real.sq_sqrt (hμ_bd α).1.le]
        have hne : μ α ≠ 0 := (hμ_bd α).1.ne'
        field_simp [hne]
      simp_rw [h1]; symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun α hα hnot => ?_
      have : μ α = 1 := le_antisymm (hμ_bd α).2 (not_lt.mp (by simpa [F', hα] using hnot))
      simp [this]
    -- `h_α = D.indicator (e α) - lCheckFun (e α)` has Fourier transform `B₁ᶜ.indicator (Ahat (D.indicator (e α)))`!
    -- Pair in `L²(ℝ^m, ℂ)` with `g_ξ(y) := D.indicator (fun y => exp(-i ⟨ξ, y⟩)) y`:
    -- `∫ h_α(y) g_ξ(y) = (1 - μ_α) Ahat (D.indicator (e α)) ξ`!
    -- Orthonormalize `u_α := h_α / √(1 - μ_α)` in `L²(ℝ^m, ℂ)` and apply Bessel to `g_ξ` (whose Fourier transform is `chiHat D (ξ - ζ)`)!
    let uFun (α : ι) (y : EuclideanSpace ℝ (Fin m)) : ℝ :=
      (Real.sqrt (1 - μ α))⁻¹ * (D.indicator (e α) y - lCheckFun (e α) y)
    have he_ind_L2 : ∀ α : ι, MemLp (D.indicator (e α)) 2 volume := fun α =>
      (memLp_indicator_iff_restrict hD.nullMeasurableSet).mpr (Lp.memLp (e α))
    have hsub_in : ∀ α β : ι,
        ∫ y, (D.indicator (e α) y - lCheckFun (e α) y) * (D.indicator (e β) y - lCheckFun (e β) y) =
        if α = β then 1 - μ α else 0 := fun α β => by
      have h1 := (he_ind_L2 α).integrable_mul (he_ind_L2 β)
      have h2 := (he_ind_L2 α).integrable_mul (hlCheck_ex β).1
      have h3 := (hlCheck_ex α).1.integrable_mul (he_ind_L2 β)
      have h4 := (hlCheck_ex α).1.integrable_mul (hlCheck_ex β).1
      have he1 : ∫ y, D.indicator (e α) y * D.indicator (e β) y = if α = β then 1 else 0 := by
        rw [show (fun y => D.indicator (e α) y * D.indicator (e β) y) = D.indicator (fun y => e α y * e β y) by
          ext y; by_cases hy : y ∈ D <;> simp [Set.indicator, hy], integral_indicator hD,
          show (∫ y in D, e α y * e β y) = ⟪e β, e α⟫_ℝ from (L2.inner_def (e β) (e α)).symm]
        simpa [eq_comm] using orthonormal_iff_ite.mp he_orth β α
      have he2 : ∫ y, D.indicator (e α) y * lCheckFun (e β) y = if α = β then μ α else 0 := by
        rw [show (fun y => D.indicator (e α) y * lCheckFun (e β) y) = D.indicator (fun y => e α y * lCheckFun (e β) y) by
          ext y; by_cases hy : y ∈ D <;> simp [Set.indicator, hy], integral_indicator hD,
          integral_congr_ae (((hlCheck_ex β).2.2).mono fun y hy => by rw [hy]),
          show (fun y => e α y * (μ β * e β y)) = fun y => μ β * (e α y * e β y) by ext y; ring,
          integral_const_mul,
          show (∫ y in D, e α y * e β y) = ⟪e β, e α⟫_ℝ from (L2.inner_def (e β) (e α)).symm,
          orthonormal_iff_ite.mp he_orth β α]
        by_cases h : α = β <;> simp [h, eq_comm]
      have he3 : ∫ y, lCheckFun (e α) y * D.indicator (e β) y = if α = β then μ α else 0 := by
        rw [show (fun y => lCheckFun (e α) y * D.indicator (e β) y) = D.indicator (fun y => e β y * lCheckFun (e α) y) by
          ext y; by_cases hy : y ∈ D <;> simp [Set.indicator, hy, mul_comm], integral_indicator hD,
          integral_congr_ae (((hlCheck_ex α).2.2).mono fun y hy => by rw [hy]),
          show (fun y => e β y * (μ α * e α y)) = fun y => μ α * (e β y * e α y) by ext y; ring,
          integral_const_mul,
          show (∫ y in D, e β y * e α y) = ⟪e α, e β⟫_ℝ from (L2.inner_def (e α) (e β)).symm,
          orthonormal_iff_ite.mp he_orth α β]
        by_cases h : α = β <;> simp [h]
      have hs1 := integral_sub (h1.sub h2) (h3.sub h4)
      have hs2 := integral_sub h1 h2
      have hs3 := integral_sub h3 h4
      dsimp only [Pi.sub_apply, Pi.mul_apply] at hs1 hs2 hs3
      rw [show (fun y => (D.indicator (e α) y - lCheckFun (e α) y) * (D.indicator (e β) y - lCheckFun (e β) y)) =
        fun y => (D.indicator (e α) y * D.indicator (e β) y - D.indicator (e α) y * lCheckFun (e β) y) -
          (lCheckFun (e α) y * D.indicator (e β) y - lCheckFun (e α) y * lCheckFun (e β) y) by ext y; ring,
        hs1, hs2, hs3, he1, he2, he3, (hlCheck_ex α).2.1 β]
      by_cases h : α = β <;> simp [h]
    -- Use Fourier transform of `g_ξ(y) = D.indicator (e^{-i ⟨ξ, ·⟩}) y`: `Ahat g_ξ ζ = chiHat D (ξ + ζ)`,
    -- and `uFun α` is orthonormal in `L²(ℝ^m)` with Fourier transform supported in `B₁ᶜ`!
    -- Apply Bessel in `L²(B₁ᶜ, c_m dζ)` via `B₁ᶜ.indicator (Ahat g_ξ)`!
    let wFun (α : ι) (ζ : EuclideanSpace ℝ (Fin m)) : ℂ :=
      ((Real.sqrt (1 - μ α))⁻¹ : ℂ) * B₁ᶜ.indicator (fun ζ => starRingEnd ℂ (Ahat (D.indicator (e α)) ζ)) ζ
    let cα (α : ι) : ℂ := ((Real.sqrt (1 - μ α)) : ℂ) * Ahat (D.indicator (e α)) ξ
    have hA_L2_e : ∀ α : ι, MemLp (Ahat (D.indicator (e α))) 2 volume := fun α =>
      Ahat_memLp (integrable_indicator_of_lp hD hD_fin (e α)) (he_ind_L2 α)
    have hchi_L2_ξ : MemLp (fun ζ => chiHat D (ξ - ζ)) 2 volume := by
      have htr : MeasurePreserving (fun ζ : EuclideanSpace ℝ (Fin m) => ξ - ζ) volume volume := by
        simpa [Function.comp_def, sub_eq_add_neg] using
          (measurePreserving_add_left (volume : Measure (EuclideanSpace ℝ (Fin m))) ξ).comp
            (Measure.measurePreserving_neg volume)
      exact ((memLp_two_iff_integrable_sq_norm (chiHat_continuous hD hD_fin).aestronglyMeasurable).mpr
        (chiHat_norm_sq_integrable hD hD_fin)).comp_measurePreserving htr
    have hw_L2 : ∀ α : ι, MemLp (wFun α) 2 (volume.restrict B₁ᶜ) := fun α => by
      have h1 : MemLp (fun ζ => ((Real.sqrt (1 - μ α))⁻¹ : ℂ) * starRingEnd ℂ (B₁ᶜ.indicator (Ahat (D.indicator (e α))) ζ)) 2 volume :=
        (memLp_conj ((hA_L2_e α).indicator hB_m.compl.nullMeasurableSet)).const_mul _
      exact (h1.ae_eq (Eventually.of_forall fun ζ => by
        dsimp only [wFun]; by_cases hζ : ζ ∈ B₁ᶜ <;> simp [Set.indicator, hζ])).mono_measure Measure.restrict_le_self
    have hw_orth : ∀ α ∈ F', ∀ β ∈ F',
        (c_m : ℂ) * ∫ ζ in B₁ᶜ, wFun α ζ * starRingEnd ℂ (wFun β ζ) = if α = β then 1 else 0 := fun α hα β hβ => by
      have hα1 : 0 < 1 - μ α := sub_pos.mpr (Finset.mem_filter.mp hα).2
      have hβ1 : 0 < 1 - μ β := sub_pos.mpr (Finset.mem_filter.mp hβ).2
      have htot : (c_m : ℂ) * ∫ ζ, Ahat (D.indicator (e α)) ζ * starRingEnd ℂ (Ahat (D.indicator (e β)) ζ) =
          if α = β then 1 else 0 := by
        have hsq : ∀ f : EuclideanSpace ℝ (Fin m) → ℝ, Integrable f volume → MemLp f 2 volume →
            c_m * ∫ ζ, ‖Ahat f ζ‖ ^ 2 = ∫ y, f y ^ 2 := fun f hf1 hf2 => by
          have := plancherel_fourierBar (Complex.ofRealCLM.integrable_comp hf1) (Complex.ofRealCLM.comp_memLp' hf2)
          simpa [Ahat, Complex.norm_real, Real.norm_eq_abs, sq_abs] using this
        have hadd := hsq (fun y => D.indicator (e α) y + D.indicator (e β) y)
          ((integrable_indicator_of_lp hD hD_fin (e α)).add
            (integrable_indicator_of_lp hD hD_fin (e β)))
          ((he_ind_L2 α).add (he_ind_L2 β))
        have hA_add : ∀ ζ, Ahat (fun y => D.indicator (e α) y + D.indicator (e β) y) ζ =
            Ahat (D.indicator (e α)) ζ + Ahat (D.indicator (e β)) ζ := fun ζ => by
          unfold Ahat fourierBar
          have hi : ∀ γ : ι, Integrable (fun y => Complex.exp (-Complex.I * (inner ℝ ζ y : ℂ)) * ((D.indicator (e γ) y : ℝ) : ℂ)) volume :=
            fun γ => (Complex.ofRealCLM.integrable_comp (integrable_indicator_of_lp hD hD_fin (e γ))).norm.mono'
              ((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
                (continuous_const.inner continuous_id)))).aestronglyMeasurable.mul
                (Complex.ofRealCLM.integrable_comp (integrable_indicator_of_lp hD hD_fin (e γ))).aestronglyMeasurable)
              (Eventually.of_forall fun y => by rw [norm_mul, norm_exp_neg_I_mul, one_mul]; exact le_rfl)
          rw [show (fun y => Complex.exp (-Complex.I * (inner ℝ ζ y : ℂ)) * (((D.indicator (e α) y + D.indicator (e β) y : ℝ)) : ℂ)) =
            fun y => Complex.exp (-Complex.I * (inner ℝ ζ y : ℂ)) * ((D.indicator (e α) y : ℝ) : ℂ) +
              Complex.exp (-Complex.I * (inner ℝ ζ y : ℂ)) * ((D.indicator (e β) y : ℝ) : ℂ) by ext y; push_cast; ring,
            integral_add (hi α) (hi β)]
        simp_rw [hA_add] at hadd
        have h1 := hsq (D.indicator (e α)) (integrable_indicator_of_lp hD hD_fin (e α)) (he_ind_L2 α)
        have h2 := hsq (D.indicator (e β)) (integrable_indicator_of_lp hD hD_fin (e β)) (he_ind_L2 β)
        have hre_val : c_m * ∫ ζ, (Ahat (D.indicator (e α)) ζ * starRingEnd ℂ (Ahat (D.indicator (e β)) ζ)).re =
            if α = β then 1 else 0 := by
          have heq_s : ∫ y, (D.indicator (e α) y + D.indicator (e β) y) ^ 2 =
              (∫ y, D.indicator (e α) y ^ 2) + 2 * (∫ y, D.indicator (e α) y * D.indicator (e β) y) + (∫ y, D.indicator (e β) y ^ 2) := by
            have ha1 := integral_add ((he_ind_L2 α).integrable_sq.add
                (((he_ind_L2 α).integrable_mul (he_ind_L2 β)).const_mul 2)) (he_ind_L2 β).integrable_sq
            have ha2 := integral_add (he_ind_L2 α).integrable_sq
                (((he_ind_L2 α).integrable_mul (he_ind_L2 β)).const_mul 2)
            dsimp only [Pi.add_apply, Pi.mul_apply] at ha1 ha2
            rw [show (fun y => (D.indicator (e α) y + D.indicator (e β) y) ^ 2) =
              fun y => (D.indicator (e α) y ^ 2 + 2 * (D.indicator (e α) y * D.indicator (e β) y)) + D.indicator (e β) y ^ 2 by ext y; ring,
              ha1, ha2, integral_const_mul]
          have heq_f : ∫ ζ, ‖Ahat (D.indicator (e α)) ζ + Ahat (D.indicator (e β)) ζ‖ ^ 2 =
              (∫ ζ, ‖Ahat (D.indicator (e α)) ζ‖ ^ 2) +
              2 * (∫ ζ, (Ahat (D.indicator (e α)) ζ * starRingEnd ℂ (Ahat (D.indicator (e β)) ζ)).re) +
              (∫ ζ, ‖Ahat (D.indicator (e β)) ζ‖ ^ 2) := by
            have hpt_f : (fun ζ => ‖Ahat (D.indicator (e α)) ζ + Ahat (D.indicator (e β)) ζ‖ ^ 2) =
                fun ζ => (‖Ahat (D.indicator (e α)) ζ‖ ^ 2 +
                  2 * (Ahat (D.indicator (e α)) ζ * starRingEnd ℂ (Ahat (D.indicator (e β)) ζ)).re) +
                  ‖Ahat (D.indicator (e β)) ζ‖ ^ 2 := funext fun ζ => by
              simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
                Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
            have hi_re : Integrable (fun ζ => (Ahat (D.indicator (e α)) ζ * starRingEnd ℂ (Ahat (D.indicator (e β)) ζ)).re) volume :=
              Complex.reCLM.integrable_comp ((hA_L2_e α).integrable_mul (memLp_conj (hA_L2_e β)))
            have ha1 := integral_add ((integrable_norm_sq (hA_L2_e α)).add (hi_re.const_mul 2)) (integrable_norm_sq (hA_L2_e β))
            have ha2 := integral_add (integrable_norm_sq (hA_L2_e α)) (hi_re.const_mul 2)
            dsimp only [Pi.add_apply] at ha1 ha2
            rw [hpt_f, ha1, ha2, integral_const_mul]
          have hD_in_ab : ∫ y, D.indicator (e α) y * D.indicator (e β) y = if α = β then 1 else 0 := by
            rw [show (fun y => D.indicator (e α) y * D.indicator (e β) y) = D.indicator (fun y => e α y * e β y) by
              ext y; by_cases hy : y ∈ D <;> simp [Set.indicator, hy], integral_indicator hD,
              show (∫ y in D, e α y * e β y) = ⟪e β, e α⟫_ℝ from (L2.inner_def (e β) (e α)).symm]
            simpa [eq_comm] using orthonormal_iff_ite.mp he_orth β α
          rw [heq_f, heq_s, hD_in_ab] at hadd
          linarith [h1, h2, hadd]
        have him0 : (∫ ζ, Ahat (D.indicator (e α)) ζ * starRingEnd ℂ (Ahat (D.indicator (e β)) ζ)).im = 0 := by
          have hconj : starRingEnd ℂ (∫ ζ, Ahat (D.indicator (e α)) ζ * starRingEnd ℂ (Ahat (D.indicator (e β)) ζ)) =
              ∫ ζ, Ahat (D.indicator (e α)) ζ * starRingEnd ℂ (Ahat (D.indicator (e β)) ζ) := by
            rw [← integral_conj, ← (Measure.measurePreserving_neg volume).integral_comp (Homeomorph.neg _).measurableEmbedding]
            refine integral_congr_ae (Eventually.of_forall fun ζ => ?_)
            have hneg : ∀ γ : ι, Ahat (D.indicator (e γ)) (-ζ) = starRingEnd ℂ (Ahat (D.indicator (e γ)) ζ) := fun γ => by
              unfold Ahat fourierBar; rw [← integral_conj]
              refine integral_congr_ae (Eventually.of_forall fun z => ?_)
              by_cases hz : z ∈ D
              · simp only [Set.indicator_of_mem hz, map_mul, Complex.conj_ofReal, inner_neg_left, ← Complex.exp_conj]
                congr 2; simp [map_mul, Complex.conj_I, Complex.conj_ofReal]
              · simp [Set.indicator_of_notMem hz]
            simp [hneg α, hneg β]
          have := congrArg Complex.im hconj; simp only [Complex.conj_im] at this; linarith
        apply Complex.ext
        · rw [Complex.re_ofReal_mul,
            show (∫ ζ, Ahat (D.indicator (e α)) ζ * starRingEnd ℂ (Ahat (D.indicator (e β)) ζ)).re =
              ∫ ζ, (Ahat (D.indicator (e α)) ζ * starRingEnd ℂ (Ahat (D.indicator (e β)) ζ)).re from
              (Complex.reCLM.integral_comp_comm ((hA_L2_e α).integrable_mul (memLp_conj (hA_L2_e β)))).symm,
            hre_val]
          by_cases h : α = β <;> simp [h]
        · rw [Complex.im_ofReal_mul, him0, mul_zero]
          by_cases h : α = β <;> simp [h]
      have hB_in : (c_m : ℂ) * ∫ ζ in B₁, Ahat (D.indicator (e α)) ζ * starRingEnd ℂ (Ahat (D.indicator (e β)) ζ) =
          if α = β then (μ α : ℂ) else 0 := by
        have horth := hbHat_orth α β
        have hc_eq_cm : ((((2 * Real.pi) ^ m)⁻¹ : ℝ) : ℂ) = (c_m : ℂ) := rfl
        have hpos : 0 < Real.sqrt (μ α) := Real.sqrt_pos.mpr (hμ_bd α).1
        have hpos2 : 0 < Real.sqrt (μ β) := Real.sqrt_pos.mpr (hμ_bd β).1
        have hpull : ∫ ζ in B₁, (((Real.sqrt (μ α))⁻¹ : ℂ) * Ahat (D.indicator (e α)) ζ) *
            starRingEnd ℂ (((Real.sqrt (μ β))⁻¹ : ℂ) * Ahat (D.indicator (e β)) ζ) =
            (((Real.sqrt (μ α))⁻¹ * (Real.sqrt (μ β))⁻¹ : ℝ) : ℂ) *
            ∫ ζ in B₁, Ahat (D.indicator (e α)) ζ * starRingEnd ℂ (Ahat (D.indicator (e β)) ζ) := by
          rw [← integral_const_mul]; refine setIntegral_congr_fun hB_m fun ζ _ => ?_
          simp [map_mul, Complex.conj_ofReal]; ring
        rw [hpull] at horth
        change (c_m : ℂ) * _ = _ at horth
        by_cases h : α = β
        · subst h; simp only [↓reduceIte] at horth ⊢
          have hinv : ((((Real.sqrt (μ α))⁻¹ * (Real.sqrt (μ α))⁻¹ : ℝ) : ℂ)) * (μ α : ℂ) = 1 := by
            rw [show (Real.sqrt (μ α))⁻¹ * (Real.sqrt (μ α))⁻¹ = (μ α)⁻¹ by
              rw [← mul_inv, Real.mul_self_sqrt (hμ_bd α).1.le]]
            exact_mod_cast inv_mul_cancel₀ (hμ_bd α).1.ne'
          have hne : ((((Real.sqrt (μ α))⁻¹ * (Real.sqrt (μ α))⁻¹ : ℝ) : ℂ)) ≠ 0 := by
            exact_mod_cast (mul_ne_zero (inv_ne_zero hpos.ne') (inv_ne_zero hpos.ne'))
          exact mul_left_cancel₀ hne (by
            have h1 : ((((Real.sqrt (μ α))⁻¹ * (Real.sqrt (μ α))⁻¹ : ℝ) : ℂ)) *
                ((c_m : ℂ) * ∫ ζ in B₁, Ahat (D.indicator (e α)) ζ * starRingEnd ℂ (Ahat (D.indicator (e α)) ζ)) = 1 := by
              rw [mul_left_comm]; exact horth
            exact h1.trans hinv.symm)
        · simp only [h, ↓reduceIte] at horth ⊢
          have hne : ((((Real.sqrt (μ α))⁻¹ * (Real.sqrt (μ β))⁻¹ : ℝ) : ℂ)) ≠ 0 := by
            exact_mod_cast (mul_ne_zero (inv_ne_zero hpos.ne') (inv_ne_zero hpos2.ne'))
          exact mul_left_cancel₀ hne (by
            rw [mul_left_comm, mul_zero]; exact horth)
      have hadd := integral_add_compl hB_m ((hA_L2_e α).integrable_mul (memLp_conj (hA_L2_e β)))
      have hBc : (c_m : ℂ) * ∫ ζ in B₁ᶜ, Ahat (D.indicator (e α)) ζ * starRingEnd ℂ (Ahat (D.indicator (e β)) ζ) =
          if α = β then ((1 - μ α : ℝ) : ℂ) else 0 := by
        have := congrArg (fun z : ℂ => (c_m : ℂ) * z) hadd
        dsimp only [Pi.mul_apply] at this
        simp only [mul_add] at this
        rw [htot, hB_in] at this
        by_cases h : α = β
        · subst h; simp only [↓reduceIte] at this ⊢; rw [Complex.ofReal_sub, Complex.ofReal_one]; exact eq_sub_of_add_eq' this
        · simp only [h, ↓reduceIte, zero_add] at this ⊢; exact this
      have hpull : ∫ ζ in B₁ᶜ, wFun α ζ * starRingEnd ℂ (wFun β ζ) =
          (((Real.sqrt (1 - μ α))⁻¹ * (Real.sqrt (1 - μ β))⁻¹ : ℝ) : ℂ) *
          starRingEnd ℂ (∫ ζ in B₁ᶜ, Ahat (D.indicator (e α)) ζ * starRingEnd ℂ (Ahat (D.indicator (e β)) ζ)) := by
        rw [← integral_conj, ← integral_const_mul]; refine setIntegral_congr_fun hB_m.compl fun ζ hζ => ?_
        simp [wFun, Set.indicator_of_mem hζ, map_mul, Complex.conj_ofReal]; ring
      rw [hpull, show (c_m : ℂ) * ((((Real.sqrt (1 - μ α))⁻¹ * (Real.sqrt (1 - μ β))⁻¹ : ℝ) : ℂ) * starRingEnd ℂ _) =
        (((Real.sqrt (1 - μ α))⁻¹ * (Real.sqrt (1 - μ β))⁻¹ : ℝ) : ℂ) *
          starRingEnd ℂ ((c_m : ℂ) * ∫ ζ in B₁ᶜ, Ahat (D.indicator (e α)) ζ * starRingEnd ℂ (Ahat (D.indicator (e β)) ζ)) by
            simp [map_mul, Complex.conj_ofReal]; ring, hBc]
      by_cases h : α = β
      · subst h; simp only [↓reduceIte, Complex.conj_ofReal]
        rw [show (Real.sqrt (1 - μ α))⁻¹ * (Real.sqrt (1 - μ α))⁻¹ = (1 - μ α)⁻¹ by
          rw [← mul_inv, Real.mul_self_sqrt hα1.le]]
        exact_mod_cast inv_mul_cancel₀ hα1.ne'
      · simp [h]
    have hcross : ∀ α ∈ F',
        (c_m : ℂ) * ∫ ζ in B₁ᶜ, chiHat D (ξ - ζ) * starRingEnd ℂ (wFun α ζ) = cα α := fun α hα => by
      have hα1 : 0 < 1 - μ α := sub_pos.mpr (Finset.mem_filter.mp hα).2
      have htot_eq := conv_chiHat_Ahat_eq hD hD_fin
        (integrable_indicator_of_lp hD hD_fin (e α))
        (he_ind_L2 α) (fun y hy => Set.indicator_of_notMem hy _) ξ
      have hB_in : (c_m : ℂ) * ∫ ζ in B₁, chiHat D (ξ - ζ) * Ahat (D.indicator (e α)) ζ =
          (μ α : ℂ) * Ahat (D.indicator (e α)) ξ := by
        unfold Ahat fourierBar
        have hcongr : ∫ y, Complex.exp (-Complex.I * (inner ℝ ξ y : ℂ)) * ((D.indicator (fun y => μ α * e α y) y : ℝ) : ℂ) =
            ∫ y, Complex.exp (-Complex.I * (inner ℝ ξ y : ℂ)) * ((D.indicator (lCheckFun (e α)) y : ℝ) : ℂ) := by
          rw [show (fun y => Complex.exp (-Complex.I * (inner ℝ ξ y : ℂ)) * ((D.indicator (fun y => μ α * e α y) y : ℝ) : ℂ)) =
              D.indicator (fun y => Complex.exp (-Complex.I * (inner ℝ ξ y : ℂ)) * ((μ α * e α y : ℝ) : ℂ)) by
                ext y; by_cases hz : y ∈ D <;> simp [Set.indicator, hz],
            show (fun y => Complex.exp (-Complex.I * (inner ℝ ξ y : ℂ)) * ((D.indicator (lCheckFun (e α)) y : ℝ) : ℂ)) =
              D.indicator (fun y => Complex.exp (-Complex.I * (inner ℝ ξ y : ℂ)) * ((lCheckFun (e α) y : ℝ) : ℂ)) by
                ext y; by_cases hz : y ∈ D <;> simp [Set.indicator, hz],
            integral_indicator hD, integral_indicator hD]
          exact integral_congr_ae (((hlCheck_ex α).2.2).mono fun y hy => by dsimp only; rw [hy])
        symm
        rw [← integral_const_mul,
          show (fun y => (μ α : ℂ) * (Complex.exp (-Complex.I * (inner ℝ ξ y : ℂ)) * ((D.indicator (e α) y : ℝ) : ℂ))) =
            fun y => Complex.exp (-Complex.I * (inner ℝ ξ y : ℂ)) * ((D.indicator (fun y => μ α * e α y) y : ℝ) : ℂ) by
              ext y; by_cases hy : y ∈ D <;> simp [Set.indicator, hy]; ring,
          hcongr,
          show (fun y => Complex.exp (-Complex.I * (inner ℝ ξ y : ℂ)) * ((D.indicator (lCheckFun (e α)) y : ℝ) : ℂ)) =
            D.indicator (fun y => Complex.exp (-Complex.I * (inner ℝ ξ y : ℂ)) * ((lCheckFun (e α) y : ℝ) : ℂ)) by
              ext y; by_cases hy : y ∈ D <;> simp [Set.indicator, hy]]
        symm
        have hswap := MeasureTheory.integral_integral_swap (μ := μD) (ν := volume.restrict B₁)
          (f := fun y ζ => Complex.exp (-Complex.I * (inner ℝ (ξ - ζ) y : ℂ)) * Ahat (D.indicator (e α)) ζ)
          (by
            have hA_bd : ∀ ζ, ‖Ahat (D.indicator (e α)) ζ‖ ≤ ∫ z, ‖D.indicator (e α) z‖ :=
              Ahat_norm_le (integrable_indicator_of_lp hD hD_fin (e α))
            exact ((integrableOn_const (hs := hD_fin.ne) (C := (1 : ℝ))).mul_prod
              (integrableOn_const (hs := hB_fin.ne) (C := ∫ z, ‖D.indicator (e α) z‖) (hC := eNorm_ne_top))).mono'
              ((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
                ((continuous_const.sub continuous_snd).inner continuous_fst)))).mul
                ((Ahat_continuous (integrable_indicator_of_lp hD hD_fin (e α))).comp continuous_snd)).aestronglyMeasurable
              (Eventually.of_forall fun p => by
                dsimp only [Function.uncurry]
                rw [norm_mul, norm_exp_neg_I_mul, one_mul, one_mul]; exact hA_bd p.2))
        have hleft : ∫ y in D, Complex.exp (-Complex.I * (inner ℝ ξ y : ℂ)) * (lCheckFun (e α) y : ℂ) =
            (c_m : ℂ) * ∫ y in D, ∫ ζ in B₁,
              Complex.exp (-Complex.I * (inner ℝ (ξ - ζ) y : ℂ)) * Ahat (D.indicator (e α)) ζ := by
          rw [← integral_const_mul]; refine integral_congr_ae (Eventually.of_forall fun y => ?_)
          dsimp only
          have hconj : starRingEnd ℂ (∫ ζ in B₁, Complex.exp (Complex.I * (inner ℝ ζ y : ℂ)) * Ahat (D.indicator (e α)) ζ) =
              ∫ ζ in B₁, Complex.exp (Complex.I * (inner ℝ ζ y : ℂ)) * Ahat (D.indicator (e α)) ζ := by
            rw [← integral_conj, ← integral_indicator hB_m, ← integral_indicator hB_m,
              ← (Measure.measurePreserving_neg volume).integral_comp (Homeomorph.neg _).measurableEmbedding]
            refine integral_congr_ae (Eventually.of_forall fun ζ => ?_)
            have hm : -ζ ∈ B₁ ↔ ζ ∈ B₁ := by simp [B₁, Metric.mem_ball]
            by_cases hζ : ζ ∈ B₁
            · simp only [Set.indicator_of_mem (hm.mpr hζ), Set.indicator_of_mem hζ, map_mul,
                ← Complex.exp_conj, inner_neg_left]
              congr 1
              · congr 1; simp [map_mul, Complex.conj_I, Complex.conj_ofReal]
              · unfold Ahat fourierBar; rw [← integral_conj]
                refine integral_congr_ae (Eventually.of_forall fun z => ?_)
                by_cases hz : z ∈ D
                · simp only [Set.indicator_of_mem hz, map_mul, Complex.conj_ofReal, inner_neg_left, ← Complex.exp_conj]
                  congr 2; simp [map_mul, Complex.conj_I, Complex.conj_ofReal]
                · simp [Set.indicator_of_notMem hz]
            · simp [Set.indicator_of_notMem (mt hm.mp hζ), Set.indicator_of_notMem hζ]
          have hle : (lCheckFun (e α) y : ℂ) = (c_m : ℂ) *
              ∫ ζ in B₁, Complex.exp (Complex.I * (inner ℝ ζ y : ℂ)) * Ahat (D.indicator (e α)) ζ := by
            have hci : IntegrableOn (fun ζ => Complex.exp (Complex.I * (inner ℝ ζ y : ℂ)) * Ahat (D.indicator (e α)) ζ) B₁ volume :=
              ((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
                (continuous_id.inner continuous_const)))).mul
                (Ahat_continuous (integrable_indicator_of_lp hD hD_fin (e α)))).continuousOn.integrableOn_compact
                (isCompact_closedBall 0 1) |>.mono_set Metric.ball_subset_closedBall
            have him : (∫ ζ in B₁, Complex.exp (Complex.I * (inner ℝ ζ y : ℂ)) * Ahat (D.indicator (e α)) ζ).im = 0 := by
              have := congrArg Complex.im hconj; simp only [Complex.conj_im] at this; linarith
            rw [lCheckFun_eq_fourier hD hD_fin (e α) y]
            change _ = (c_m : ℂ) * _
            apply Complex.ext
            · rw [Complex.re_ofReal_mul, Complex.ofReal_re]
              change _ = c_m * Complex.reCLM (∫ ζ in B₁, Complex.exp (Complex.I * (inner ℝ ζ y : ℂ)) * Ahat (D.indicator (e α)) ζ)
              rw [← Complex.reCLM.integral_comp_comm hci]; rfl
            · rw [Complex.im_ofReal_mul, Complex.ofReal_im, him, mul_zero]
          rw [hle, ← mul_assoc, mul_comm (Complex.exp _) (c_m : ℂ), mul_assoc]; congr 1
          rw [← integral_const_mul]; refine setIntegral_congr_fun hB_m fun ζ _ => ?_
          rw [← mul_assoc, ← Complex.exp_add]; congr 2; rw [inner_sub_left]; push_cast; ring
        rw [show (∫ y, D.indicator (fun y => Complex.exp (-Complex.I * (inner ℝ ξ y : ℂ)) * (lCheckFun (e α) y : ℂ)) y) =
          ∫ y in D, Complex.exp (-Complex.I * (inner ℝ ξ y : ℂ)) * (lCheckFun (e α) y : ℂ) from integral_indicator hD,
          hleft, hswap]
        congr 1; refine setIntegral_congr_fun hB_m fun ζ _ => ?_
        rw [integral_mul_const]; congr 1
        unfold chiHat fourierBar; rw [← integral_indicator hD]
        exact integral_congr_ae (Eventually.of_forall fun y => by by_cases hy : y ∈ D <;> simp [Set.indicator, hy])
      have hadd := integral_add_compl hB_m (hchi_L2_ξ.integrable_mul (hA_L2_e α))
      have hBc : (c_m : ℂ) * ∫ ζ in B₁ᶜ, chiHat D (ξ - ζ) * Ahat (D.indicator (e α)) ζ =
          ((1 - μ α : ℝ) : ℂ) * Ahat (D.indicator (e α)) ξ := by
        have := congrArg (fun z : ℂ => (c_m : ℂ) * z) hadd
        dsimp only [Pi.mul_apply] at this
        simp only [mul_add] at this
        have ht : (c_m : ℂ) * ∫ ζ, chiHat D (ξ - ζ) * Ahat (D.indicator (e α)) ζ = Ahat (D.indicator (e α)) ξ := by
          dsimp only [c_m]
          convert htot_eq using 2
          push_cast; rfl
        rw [ht, hB_in] at this
        have hsub : ((1 - μ α : ℝ) : ℂ) * Ahat (D.indicator (e α)) ξ =
            Ahat (D.indicator (e α)) ξ - (μ α : ℂ) * Ahat (D.indicator (e α)) ξ := by
          rw [Complex.ofReal_sub, Complex.ofReal_one, sub_mul, one_mul]
        rw [hsub]; exact eq_sub_of_add_eq' this
      have hpull : ∫ ζ in B₁ᶜ, chiHat D (ξ - ζ) * starRingEnd ℂ (wFun α ζ) =
          ((Real.sqrt (1 - μ α))⁻¹ : ℂ) * ∫ ζ in B₁ᶜ, chiHat D (ξ - ζ) * Ahat (D.indicator (e α)) ζ := by
        rw [← integral_const_mul]; refine setIntegral_congr_fun hB_m.compl fun ζ hζ => ?_
        simp [wFun, Set.indicator_of_mem hζ, map_mul, Complex.conj_ofReal]; ring
      rw [hpull, mul_left_comm (c_m : ℂ), hBc]; dsimp only [cα]
      rw [← mul_assoc]; congr 1
      have hne : Real.sqrt (1 - μ α) ≠ 0 := (Real.sqrt_pos.mpr hα1).ne'
      have hsq := Real.sq_sqrt hα1.le
      exact_mod_cast (show (Real.sqrt (1 - μ α))⁻¹ * (1 - μ α) = Real.sqrt (1 - μ α) by
        field_simp [hne]; linarith)
    have hsum_w_L2 : MemLp (fun ζ => ∑ α ∈ F', cα α * wFun α ζ) 2 (volume.restrict B₁ᶜ) := by
      induction F' using Finset.induction_on with
      | empty => simp
      | @insert a t ha ih =>
        exact MemLp.ae_eq (Eventually.of_forall fun ζ =>
          (Finset.sum_insert (f := fun α => cα α * wFun α ζ) ha).symm)
          (((hw_L2 a).const_mul (cα a)).add ih)
    have hchi_Bc := hchi_L2_ξ.mono_measure (Measure.restrict_le_self (s := B₁ᶜ))
    have hnn : 0 ≤ c_m * ∫ ζ in B₁ᶜ, ‖chiHat D (ξ - ζ) - ∑ α ∈ F', cα α * wFun α ζ‖ ^ 2 :=
      mul_nonneg hc_pos.le (setIntegral_nonneg hB_m.compl fun _ _ => sq_nonneg _)
    have hre_cross : c_m * ∫ ζ in B₁ᶜ, (chiHat D (ξ - ζ) * starRingEnd ℂ (∑ α ∈ F', cα α * wFun α ζ)).re =
        ∑ α ∈ F', (1 - μ α) * ‖Ahat (D.indicator (e α)) ξ‖ ^ 2 := by
      have hci : IntegrableOn (fun ζ => chiHat D (ξ - ζ) * starRingEnd ℂ (∑ α ∈ F', cα α * wFun α ζ)) B₁ᶜ volume :=
        hchi_Bc.integrable_mul (memLp_conj hsum_w_L2)
      have hc_eq : (c_m : ℂ) * ∫ ζ in B₁ᶜ, chiHat D (ξ - ζ) * starRingEnd ℂ (∑ α ∈ F', cα α * wFun α ζ) =
          ∑ α ∈ F', ((1 - μ α : ℝ) : ℂ) * ((‖Ahat (D.indicator (e α)) ξ‖ ^ 2 : ℝ) : ℂ) := by
        rw [show (fun ζ => chiHat D (ξ - ζ) * starRingEnd ℂ (∑ α ∈ F', cα α * wFun α ζ)) =
          fun ζ => ∑ α ∈ F', starRingEnd ℂ (cα α) * (chiHat D (ξ - ζ) * starRingEnd ℂ (wFun α ζ)) by
            ext ζ; simp [map_sum, map_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring,
          integral_finsetSum (s := F') (f := fun α ζ => starRingEnd ℂ (cα α) * (chiHat D (ξ - ζ) * starRingEnd ℂ (wFun α ζ)))
            fun α _ => (hchi_Bc.integrable_mul (memLp_conj (hw_L2 α))).const_mul _,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun α hα => ?_
        rw [integral_const_mul, mul_left_comm (c_m : ℂ), hcross α hα]
        have hnorm : starRingEnd ℂ (cα α) * cα α = ((‖cα α‖ ^ 2 : ℝ) : ℂ) := by
          rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        rw [hnorm]; dsimp only [cα]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
          Real.sq_sqrt (sub_pos.mpr (Finset.mem_filter.mp hα).2).le]; push_cast; ring
      have hre_eq := congrArg Complex.re hc_eq
      rw [Complex.re_ofReal_mul,
        show (∫ ζ in B₁ᶜ, chiHat D (ξ - ζ) * starRingEnd ℂ (∑ α ∈ F', cα α * wFun α ζ)).re =
          ∫ ζ in B₁ᶜ, (chiHat D (ξ - ζ) * starRingEnd ℂ (∑ α ∈ F', cα α * wFun α ζ)).re from
          (Complex.reCLM.integral_comp_comm hci).symm] at hre_eq
      convert hre_eq using 1
      simp only [Complex.re_sum, ← Complex.ofReal_mul, Complex.ofReal_re]
    have hsq_sum : c_m * ∫ ζ in B₁ᶜ, ‖∑ α ∈ F', cα α * wFun α ζ‖ ^ 2 =
        ∑ α ∈ F', (1 - μ α) * ‖Ahat (D.indicator (e α)) ξ‖ ^ 2 := by
      have hc_eq : (c_m : ℂ) * ∫ ζ in B₁ᶜ, (∑ α ∈ F', cα α * wFun α ζ) * starRingEnd ℂ (∑ β ∈ F', cα β * wFun β ζ) =
          ∑ α ∈ F', ((1 - μ α : ℝ) : ℂ) * ((‖Ahat (D.indicator (e α)) ξ‖ ^ 2 : ℝ) : ℂ) := by
        rw [show (fun ζ => (∑ α ∈ F', cα α * wFun α ζ) * starRingEnd ℂ (∑ β ∈ F', cα β * wFun β ζ)) =
          fun ζ => ∑ α ∈ F', ∑ β ∈ F', cα α * starRingEnd ℂ (cα β) * (wFun α ζ * starRingEnd ℂ (wFun β ζ)) by
            ext ζ; simp only [map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring,
          integral_finsetSum (s := F') (f := fun α ζ => ∑ β ∈ F', cα α * starRingEnd ℂ (cα β) * (wFun α ζ * starRingEnd ℂ (wFun β ζ)))
            fun α _ => integrable_finsetSum _ fun β _ =>
              ((hw_L2 α).integrable_mul (memLp_conj (hw_L2 β))).const_mul _, Finset.mul_sum]
        refine Finset.sum_congr rfl fun α hα => ?_
        rw [integral_finsetSum (s := F') (f := fun β ζ => cα α * starRingEnd ℂ (cα β) * (wFun α ζ * starRingEnd ℂ (wFun β ζ)))
            fun β _ => ((hw_L2 α).integrable_mul (memLp_conj (hw_L2 β))).const_mul _,
          Finset.mul_sum]
        have : ∑ β ∈ F', (c_m : ℂ) * ∫ ζ in B₁ᶜ, cα α * starRingEnd ℂ (cα β) * (wFun α ζ * starRingEnd ℂ (wFun β ζ)) =
            ∑ β ∈ F', if α = β then cα α * starRingEnd ℂ (cα α) else 0 :=
          Finset.sum_congr rfl fun β hβ => by
            rw [integral_const_mul, mul_left_comm (c_m : ℂ), hw_orth α hα β hβ]
            by_cases h : α = β <;> simp [h]
        rw [this, Finset.sum_ite_eq F' α, if_pos hα, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        dsimp only [cα]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
          Real.sq_sqrt (sub_pos.mpr (Finset.mem_filter.mp hα).2).le]; push_cast; ring
      have hre_eq := congrArg Complex.re hc_eq
      rw [Complex.re_ofReal_mul] at hre_eq
      have hre_l : (∫ ζ in B₁ᶜ, (∑ α ∈ F', cα α * wFun α ζ) * starRingEnd ℂ (∑ β ∈ F', cα β * wFun β ζ)).re =
          ∫ ζ in B₁ᶜ, ‖∑ α ∈ F', cα α * wFun α ζ‖ ^ 2 := by
        rw [show (∫ ζ in B₁ᶜ, (∑ α ∈ F', cα α * wFun α ζ) * starRingEnd ℂ (∑ β ∈ F', cα β * wFun β ζ)).re =
            ∫ ζ in B₁ᶜ, ((∑ α ∈ F', cα α * wFun α ζ) * starRingEnd ℂ (∑ β ∈ F', cα β * wFun β ζ)).re from
          (Complex.reCLM.integral_comp_comm (hsum_w_L2.integrable_mul (memLp_conj hsum_w_L2))).symm]
        exact setIntegral_congr_fun hB_m.compl fun ζ _ => by
          rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
      rw [hre_l] at hre_eq
      convert hre_eq using 1
      simp only [Complex.re_sum, ← Complex.ofReal_mul, Complex.ofReal_re]
    have hexp : c_m * ∫ ζ in B₁ᶜ, ‖chiHat D (ξ - ζ) - ∑ α ∈ F', cα α * wFun α ζ‖ ^ 2 =
        (c_m * ∫ ζ in B₁ᶜ, ‖chiHat D (ξ - ζ)‖ ^ 2) -
          2 * (c_m * ∫ ζ in B₁ᶜ, (chiHat D (ξ - ζ) * starRingEnd ℂ (∑ α ∈ F', cα α * wFun α ζ)).re) +
          (c_m * ∫ ζ in B₁ᶜ, ‖∑ α ∈ F', cα α * wFun α ζ‖ ^ 2) := by
      have hi_re : IntegrableOn (fun ζ => (chiHat D (ξ - ζ) * starRingEnd ℂ (∑ α ∈ F', cα α * wFun α ζ)).re) B₁ᶜ volume :=
        Complex.reCLM.integrable_comp (hchi_Bc.integrable_mul (memLp_conj hsum_w_L2))
      have ha1 := integral_add ((integrable_norm_sq hchi_Bc).sub (hi_re.const_mul 2)) (integrable_norm_sq hsum_w_L2)
      have hs1 := integral_sub (integrable_norm_sq hchi_Bc) (hi_re.const_mul 2)
      dsimp only [Pi.add_apply, Pi.sub_apply] at ha1 hs1
      rw [show (fun ζ => ‖chiHat D (ξ - ζ) - ∑ α ∈ F', cα α * wFun α ζ‖ ^ 2) =
        fun ζ => (‖chiHat D (ξ - ζ)‖ ^ 2 - 2 * (chiHat D (ξ - ζ) * starRingEnd ℂ (∑ α ∈ F', cα α * wFun α ζ)).re) +
          ‖∑ α ∈ F', cα α * wFun α ζ‖ ^ 2 by
            ext ζ; simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
              Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring,
        ha1, hs1, integral_const_mul]; ring
    linarith [hF_eq_F', hnn, hexp, hre_cross, hsq_sum]
  calc ∑ α ∈ F, μ α * (1 - μ α) * (c_m * ∫ ξ in B₁, cSqWt ξ * ‖bHat α ξ‖ ^ 2)
      = c_m * ∫ ξ in B₁, cSqWt ξ * ∑ α ∈ F, μ α * (1 - μ α) * ‖bHat α ξ‖ ^ 2 := by
          rw [show (fun ξ => cSqWt ξ * ∑ α ∈ F, μ α * (1 - μ α) * ‖bHat α ξ‖ ^ 2) =
            fun ξ => ∑ α ∈ F, μ α * (1 - μ α) * (cSqWt ξ * ‖bHat α ξ‖ ^ 2) by
              ext ξ; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring]
          rw [integral_finsetSum (s := F) (f := fun α ξ => μ α * (1 - μ α) * (cSqWt ξ * ‖bHat α ξ‖ ^ 2))
            fun α _ => (show IntegrableOn (fun ξ => μ α * (1 - μ α) * (cSqWt ξ * ‖bHat α ξ‖ ^ 2)) B₁ volume from
              ((continuous_const.mul (cSqWt_continuous.mul (((Ahat_continuous (integrable_indicator_of_lp hD hD_fin (e α))).const_mul
                ((Real.sqrt (μ α))⁻¹ : ℂ)).norm.pow 2))).continuousOn.integrableOn_compact
                (μ := volume) (isCompact_closedBall 0 1)).mono_set Metric.ball_subset_closedBall),
            Finset.mul_sum]
          refine Finset.sum_congr rfl fun α _ => ?_; rw [integral_const_mul]; ring
    _ ≤ c_m * ∫ ξ in B₁, cSqWt ξ * (c_m * ∫ ζ in B₁ᶜ, ‖chiHat D (ξ - ζ)‖ ^ 2) := by
          refine mul_le_mul_of_nonneg_left (setIntegral_mono_on ?_ ?_ hB_m fun ξ hξ =>
            mul_le_mul_of_nonneg_left (hpt ξ hξ) (cSqWt_nonneg ξ)) hc_pos.le
          · exact (cSqWt_continuous.mul (continuous_finsetSum _ fun α _ =>
              (((Ahat_continuous (integrable_indicator_of_lp hD hD_fin (e α))).const_mul
                ((Real.sqrt (μ α))⁻¹ : ℂ)).norm.pow 2).const_mul _)).continuousOn.integrableOn_compact
              (isCompact_closedBall 0 1) |>.mono_set Metric.ball_subset_closedBall
          · exact ((integrableOn_const (hs := hB_fin.ne) (C := (volume D).toReal) (hC := eNorm_ne_top)).mono'
            (cSqWt_continuous.aestronglyMeasurable.mul
              ((StronglyMeasurable.integral_prod_right
                (ν := volume.restrict B₁ᶜ) (f := fun ξ ζ => ‖chiHat D (ξ - ζ)‖ ^ 2)
                (by
                  have hc : Continuous (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) => ‖chiHat D (p.1 - p.2)‖ ^ 2) :=
                    ((chiHat_continuous hD hD_fin).comp (continuous_fst.sub continuous_snd)).norm.pow 2
                  exact hc.stronglyMeasurable)).aestronglyMeasurable.const_mul c_m))
              (Eventually.of_forall fun ξ => by
                rw [Real.norm_of_nonneg (mul_nonneg (cSqWt_nonneg ξ)
                  (mul_nonneg hc_pos.le (setIntegral_nonneg hB_m.compl fun _ _ => sq_nonneg _)))]
                have h1 : c_m * ∫ ζ in B₁ᶜ, ‖chiHat D (ξ - ζ)‖ ^ 2 ≤ (volume D).toReal := by
                  calc _ ≤ c_m * ∫ ζ, ‖chiHat D (ξ - ζ)‖ ^ 2 :=
                        mul_le_mul_of_nonneg_left (setIntegral_le_integral
                          ((chiHat_norm_sq_integrable hD hD_fin).comp_sub_left ξ) (Eventually.of_forall fun _ => sq_nonneg _)) hc_pos.le
                    _ = (volume D).toReal := chiHat_norm_sq_integral_eq hD hD_fin ξ
                exact (mul_le_of_le_one_left (by positivity [ENNReal.toReal_nonneg (a := volume D)])
                  (by rw [← cWt_sq]; exact pow_le_one₀ (cWt_nonneg _) (cWt_le_one _))).trans h1))
    _ = c_m ^ 2 * ∫ p in B₁ ×ˢ B₁ᶜ, cSqWt p.1 * ‖chiHat D (p.1 - p.2)‖ ^ 2 := by
          have hvol_prod : (volume : Measure (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m))).restrict (B₁ ×ˢ B₁ᶜ) =
              (volume.restrict B₁).prod (volume.restrict B₁ᶜ) := by
            rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
          have hprod_int : Integrable (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) =>
              cSqWt p.1 * ‖chiHat D (p.1 - p.2)‖ ^ 2) ((volume.restrict B₁).prod (volume.restrict B₁ᶜ)) := by
            refine integrable_prod_iff
              (((cSqWt_continuous.comp continuous_fst).mul
                (((chiHat_continuous hD hD_fin).comp (continuous_fst.sub continuous_snd)).norm.pow 2)).aestronglyMeasurable) |>.mpr ⟨?_, ?_⟩
            · exact Eventually.of_forall fun ξ =>
                ((chiHat_norm_sq_integrable hD hD_fin).comp_sub_left ξ).integrableOn.const_mul (cSqWt ξ)
            · exact (integrableOn_const (hs := hB_fin.ne) (C := (volume D).toReal / c_m) (hC := eNorm_ne_top)).mono'
                (StronglyMeasurable.integral_prod_right (ν := volume.restrict B₁ᶜ)
                  (f := fun ξ ζ => ‖cSqWt ξ * ‖chiHat D (ξ - ζ)‖ ^ 2‖)
                  (((cSqWt_continuous.comp continuous_fst).mul
                    (((chiHat_continuous hD hD_fin).comp (continuous_fst.sub continuous_snd)).norm.pow 2)).norm.stronglyMeasurable)).aestronglyMeasurable
                (Eventually.of_forall fun ξ => by
                  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
                  calc ∫ ζ in B₁ᶜ, ‖cSqWt ξ * ‖chiHat D (ξ - ζ)‖ ^ 2‖
                      = cSqWt ξ * ∫ ζ in B₁ᶜ, ‖chiHat D (ξ - ζ)‖ ^ 2 := by
                          rw [← integral_const_mul]; refine setIntegral_congr_fun hB_m.compl fun ζ _ => ?_
                          rw [Real.norm_of_nonneg (mul_nonneg (cSqWt_nonneg _) (sq_nonneg _))]
                    _ ≤ 1 * ∫ ζ, ‖chiHat D (ξ - ζ)‖ ^ 2 := mul_le_mul
                          (by rw [← cWt_sq]; exact pow_le_one₀ (cWt_nonneg _) (cWt_le_one _))
                          (setIntegral_le_integral ((chiHat_norm_sq_integrable hD hD_fin).comp_sub_left ξ)
                            (Eventually.of_forall fun _ => sq_nonneg _))
                          (setIntegral_nonneg hB_m.compl fun _ _ => sq_nonneg _) zero_le_one
                    _ = (volume D).toReal / c_m := by
                          rw [one_mul, ← chiHat_norm_sq_integral_eq hD hD_fin ξ]
                          dsimp only [c_m]
                          have hpos : (2 * Real.pi) ^ m ≠ 0 := by positivity [Real.pi_pos]
                          field_simp [hpos])
          rw [show (∫ p in B₁ ×ˢ B₁ᶜ, cSqWt p.1 * ‖chiHat D (p.1 - p.2)‖ ^ 2) =
            ∫ ξ in B₁, ∫ ζ in B₁ᶜ, cSqWt ξ * ‖chiHat D (ξ - ζ)‖ ^ 2 by
              change ∫ p, _ ∂((volume : Measure _).restrict (B₁ ×ˢ B₁ᶜ)) = _
              rw [hvol_prod]; exact integral_prod _ hprod_int]
          simp_rw [integral_const_mul, ← integral_const_mul]; ring


private theorem section_GF_DC {m : ℕ} {ι : Type*} [DecidableEq ι]
    {D : Set (EuclideanSpace ℝ (Fin m))} (hD : MeasurableSet D) (hD_fin : volume D < ⊤)
    (e : ι → Lp ℝ 2 (volume.restrict D)) (μ : ι → ℝ)
    (hμ_bd : ∀ α, 0 < μ α ∧ μ α ≤ 1)
    (hlCheck_ex : ∀ α : ι,
      MemLp (lCheckFun (e α)) 2 volume ∧
      (∀ β : ι, ∫ y, lCheckFun (e α) y * lCheckFun (e β) y = if α = β then μ α else 0) ∧
      (lCheckFun (e α) =ᵐ[volume.restrict D] fun y => μ α * e α y))
    (F : Finset ι)
    (hchi_neg : ∀ δ, chiHat D (-δ) = starRingEnd ℂ (chiHat D δ)) :
    let c_m : ℝ := ((2 * Real.pi) ^ m)⁻¹
    let B₁ : Set (EuclideanSpace ℝ (Fin m)) := Metric.ball 0 1
    let bHat : ι → EuclideanSpace ℝ (Fin m) → ℂ := fun α ξ => ((Real.sqrt (μ α))⁻¹ : ℂ) * Ahat (D.indicator (e α)) ξ
    let GF : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℂ :=
      fun ξ ζ => ∑ α ∈ F, (gFun (μ α) : ℂ) * bHat α ξ * starRingEnd ℂ (bHat α ζ)
    let H0D1 : ℝ := c_m ^ 2 * ∫ p in B₁ ×ˢ B₁, cWt p.1 * cWt p.2 * (chiHat D (p.1 - p.2) * starRingEnd ℂ (GF p.1 p.2)).re
    c_m ^ 2 * ∫ p in B₁ ×ˢ B₁, (cWt p.1 - cWt p.2) ^ 2 * (GF p.1 p.2 * starRingEnd ℂ (chiHat D (p.1 - p.2))).re =
    2 * ((∑ α ∈ F, gFun (μ α) * μ α * (c_m * ∫ ξ in B₁, cSqWt ξ * ‖bHat α ξ‖ ^ 2)) - H0D1) := by
  intro c_m B₁ bHat GF H0D1
  let μD : Measure (EuclideanSpace ℝ (Fin m)) := volume.restrict D
  haveI : IsFiniteMeasure μD := ⟨by simp [μD, hD_fin]⟩
  have hB_m : MeasurableSet B₁ := Metric.isOpen_ball.measurableSet
  have hB_fin : volume B₁ < ⊤ := measure_ball_lt_top
  have hvol_BB : (volume : Measure (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m))).restrict (B₁ ×ˢ B₁) =
      (volume.restrict B₁).prod (volume.restrict B₁) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  have hc_int_B1 : ∀ (f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) → ℝ), Continuous f →
      IntegrableOn f (B₁ ×ˢ B₁) volume := fun f hf =>
    (hf.continuousOn.integrableOn_compact ((isCompact_closedBall 0 1).prod (isCompact_closedBall 0 1))).mono_set
      (Set.prod_mono Metric.ball_subset_closedBall Metric.ball_subset_closedBall)
  have hGF_cont : Continuous (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) => GF p.1 p.2) :=
    continuous_finsetSum _ fun α _ =>
      (continuous_const.mul ((Ahat_continuous (integrable_indicator_of_lp hD hD_fin (e α))).comp continuous_fst |>.const_mul _)).mul
        (Complex.continuous_conj.comp ((Ahat_continuous (integrable_indicator_of_lp hD hD_fin (e α))).comp continuous_snd |>.const_mul _))
  have hGF_sym : ∀ ξ ζ, GF ζ ξ = starRingEnd ℂ (GF ξ ζ) := fun ξ ζ => by
    dsimp only [GF]; simp only [map_sum, map_mul, Complex.conj_ofReal, starRingEnd_self_apply]
    exact Finset.sum_congr rfl fun _ _ => by ring
  -- Wait: `GF ξ ζ = 0` for `ζ ∉ B₁`! So the `B₁ × B₁ᶜ` integral is ZERO!
  -- Actually in the paper `⟨GF, D_C⟩` integrates `cSqWt ξ * Re(GF ξ ζ * conj(chiHat D (ξ - ζ)))` over `B₁ × ℝ^m`,
  -- which equals `B₁ × B₁` because `GF` vanishes outside `B₁ × B₁`!
  have hGF_swap : ∫ p in B₁ ×ˢ B₁, cSqWt p.2 * (GF p.1 p.2 * starRingEnd ℂ (chiHat D (p.1 - p.2))).re =
      ∫ p in B₁ ×ˢ B₁, cSqWt p.1 * (GF p.1 p.2 * starRingEnd ℂ (chiHat D (p.1 - p.2))).re := by
    have hs := (Measure.measurePreserving_swap (μ := (volume : Measure (EuclideanSpace ℝ (Fin m))))
      (ν := (volume : Measure (EuclideanSpace ℝ (Fin m))))).setIntegral_preimage_emb
      (Homeomorph.prodComm _ _).measurableEmbedding
      (fun p => cSqWt p.1 * (GF p.1 p.2 * starRingEnd ℂ (chiHat D (p.1 - p.2))).re) (B₁ ×ˢ B₁)
    have hres : Prod.swap ⁻¹' (B₁ ×ˢ B₁) = B₁ ×ˢ B₁ := by ext ⟨x, y⟩; simp [and_comm]
    rw [hres, ← Measure.volume_eq_prod] at hs
    rw [← hs]; refine setIntegral_congr_fun (hB_m.prod hB_m) fun p _ => by
      dsimp only [Prod.swap]; congr 1
      rw [hGF_sym p.1 p.2, show p.2 - p.1 = -(p.1 - p.2) by abel, hchi_neg,
        show starRingEnd ℂ (GF p.1 p.2) * starRingEnd ℂ (starRingEnd ℂ (chiHat D (p.1 - p.2))) =
          starRingEnd ℂ (GF p.1 p.2 * starRingEnd ℂ (chiHat D (p.1 - p.2))) by simp, Complex.conj_re]
  have hGF_all : c_m ^ 2 * ∫ p in B₁ ×ˢ B₁, cSqWt p.1 * (GF p.1 p.2 * starRingEnd ℂ (chiHat D (p.1 - p.2))).re =
      ∑ α ∈ F, gFun (μ α) * μ α * (c_m * ∫ ξ in B₁, cSqWt ξ * ‖bHat α ξ‖ ^ 2) := by
    have h1 : ∀ α : ι, c_m ^ 2 * ∫ p in B₁ ×ˢ B₁,
        cSqWt p.1 * (bHat α p.1 * starRingEnd ℂ (bHat α p.2) * starRingEnd ℂ (chiHat D (p.1 - p.2))).re =
        μ α * (c_m * ∫ ξ in B₁, cSqWt ξ * ‖bHat α ξ‖ ^ 2) := fun α => by
      have hpr := integral_prod _ (show Integrable (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) =>
          (cSqWt p.1 : ℂ) * (bHat α p.1 * starRingEnd ℂ (bHat α p.2) * starRingEnd ℂ (chiHat D (p.1 - p.2))))
          ((volume.restrict B₁).prod (volume.restrict B₁)) by
        have hb : Continuous (bHat α) := (Ahat_continuous (integrable_indicator_of_lp hD hD_fin (e α))).const_mul ((Real.sqrt (μ α))⁻¹ : ℂ)
        have hcont : Continuous (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) =>
            (cSqWt p.1 : ℂ) * (bHat α p.1 * starRingEnd ℂ (bHat α p.2) * starRingEnd ℂ (chiHat D (p.1 - p.2)))) :=
          ((Complex.continuous_ofReal.comp cSqWt_continuous).comp continuous_fst).mul
            (((hb.comp continuous_fst).mul (Complex.continuous_conj.comp (hb.comp continuous_snd))).mul
              (Complex.continuous_conj.comp ((chiHat_continuous hD hD_fin).comp (continuous_fst.sub continuous_snd))))
        rw [← hvol_BB]
        exact (hcont.continuousOn.integrableOn_compact
          (μ := volume) ((isCompact_closedBall 0 1).prod (isCompact_closedBall 0 1))).mono_set
          (Set.prod_mono Metric.ball_subset_closedBall Metric.ball_subset_closedBall))
      have hc_eq : (c_m ^ 2 : ℂ) * ∫ p in B₁ ×ˢ B₁,
          (cSqWt p.1 : ℂ) * (bHat α p.1 * starRingEnd ℂ (bHat α p.2) * starRingEnd ℂ (chiHat D (p.1 - p.2))) =
          ((μ α * (c_m * ∫ ξ in B₁, cSqWt ξ * ‖bHat α ξ‖ ^ 2) : ℝ) : ℂ) := by
        rw [hvol_BB, hpr, sq, mul_assoc, ← integral_const_mul]
        have hinner_eq : ∀ ξ ∈ B₁, (c_m : ℂ) * ∫ ζ in B₁,
            (cSqWt ξ : ℂ) * (bHat α ξ * starRingEnd ℂ (bHat α ζ) * starRingEnd ℂ (chiHat D (ξ - ζ))) =
            ((μ α * cSqWt ξ * ‖bHat α ξ‖ ^ 2 : ℝ) : ℂ) := fun ξ _ => by
          rw [show (fun ζ => (cSqWt ξ : ℂ) * (bHat α ξ * starRingEnd ℂ (bHat α ζ) * starRingEnd ℂ (chiHat D (ξ - ζ)))) =
            fun ζ => (cSqWt ξ : ℂ) * bHat α ξ * starRingEnd ℂ (chiHat D (ξ - ζ) * bHat α ζ) by ext ζ; simp; ring,
            integral_const_mul, integral_conj, show (c_m : ℂ) * ((cSqWt ξ : ℂ) * bHat α ξ * starRingEnd ℂ _) =
              (cSqWt ξ : ℂ) * bHat α ξ * starRingEnd ℂ ((c_m : ℂ) * ∫ ζ in B₁, chiHat D (ξ - ζ) * bHat α ζ) by
                simp [map_mul, Complex.conj_ofReal]; ring]
          have hB_b : (c_m : ℂ) * ∫ ζ in B₁, chiHat D (ξ - ζ) * bHat α ζ = (μ α : ℂ) * bHat α ξ := by
            dsimp only [bHat]
            have : (c_m : ℂ) * ∫ ζ in B₁, chiHat D (ξ - ζ) * Ahat (D.indicator (e α)) ζ = (μ α : ℂ) * Ahat (D.indicator (e α)) ξ := by
              unfold Ahat fourierBar
              have hcongr : ∫ y, Complex.exp (-Complex.I * (inner ℝ ξ y : ℂ)) * ((D.indicator (fun y => μ α * e α y) y : ℝ) : ℂ) =
                  ∫ y, Complex.exp (-Complex.I * (inner ℝ ξ y : ℂ)) * ((D.indicator (lCheckFun (e α)) y : ℝ) : ℂ) := by
                rw [show (fun y => Complex.exp (-Complex.I * (inner ℝ ξ y : ℂ)) * ((D.indicator (fun y => μ α * e α y) y : ℝ) : ℂ)) =
                    D.indicator (fun y => Complex.exp (-Complex.I * (inner ℝ ξ y : ℂ)) * ((μ α * e α y : ℝ) : ℂ)) by
                      ext y; by_cases hz : y ∈ D <;> simp [Set.indicator, hz],
                  show (fun y => Complex.exp (-Complex.I * (inner ℝ ξ y : ℂ)) * ((D.indicator (lCheckFun (e α)) y : ℝ) : ℂ)) =
                    D.indicator (fun y => Complex.exp (-Complex.I * (inner ℝ ξ y : ℂ)) * ((lCheckFun (e α) y : ℝ) : ℂ)) by
                      ext y; by_cases hz : y ∈ D <;> simp [Set.indicator, hz],
                  integral_indicator hD, integral_indicator hD]
                exact integral_congr_ae (((hlCheck_ex α).2.2).mono fun y hy => by dsimp only; rw [hy])
              symm
              rw [← integral_const_mul,
                show (fun y => (μ α : ℂ) * (Complex.exp (-Complex.I * (inner ℝ ξ y : ℂ)) * ((D.indicator (e α) y : ℝ) : ℂ))) =
                  fun y => Complex.exp (-Complex.I * (inner ℝ ξ y : ℂ)) * ((D.indicator (fun y => μ α * e α y) y : ℝ) : ℂ) by
                    ext y; by_cases hy : y ∈ D <;> simp [Set.indicator, hy]; ring,
                hcongr,
                show (fun y => Complex.exp (-Complex.I * (inner ℝ ξ y : ℂ)) * ((D.indicator (lCheckFun (e α)) y : ℝ) : ℂ)) =
                  D.indicator (fun y => Complex.exp (-Complex.I * (inner ℝ ξ y : ℂ)) * ((lCheckFun (e α) y : ℝ) : ℂ)) by
                    ext y; by_cases hy : y ∈ D <;> simp [Set.indicator, hy]]
              symm
              have hswap := MeasureTheory.integral_integral_swap (μ := μD) (ν := volume.restrict B₁)
                (f := fun y ζ => Complex.exp (-Complex.I * (inner ℝ (ξ - ζ) y : ℂ)) * Ahat (D.indicator (e α)) ζ)
                (by
                  have hA_bd := Ahat_norm_le (integrable_indicator_of_lp hD hD_fin (e α))
                  exact ((integrableOn_const (hs := hD_fin.ne) (C := (1 : ℝ))).mul_prod
                    (integrableOn_const (hs := hB_fin.ne) (C := ∫ z, ‖D.indicator (e α) z‖) (hC := eNorm_ne_top))).mono'
                    ((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
                      ((continuous_const.sub continuous_snd).inner continuous_fst)))).mul
                      ((Ahat_continuous (integrable_indicator_of_lp hD hD_fin (e α))).comp continuous_snd)).aestronglyMeasurable
                    (Eventually.of_forall fun p => by
                      dsimp only [Function.uncurry]
                      rw [norm_mul, norm_exp_neg_I_mul, one_mul, one_mul]; exact hA_bd p.2))
              have hleft : ∫ y in D, Complex.exp (-Complex.I * (inner ℝ ξ y : ℂ)) * (lCheckFun (e α) y : ℂ) =
                  (c_m : ℂ) * ∫ y in D, ∫ ζ in B₁, Complex.exp (-Complex.I * (inner ℝ (ξ - ζ) y : ℂ)) * Ahat (D.indicator (e α)) ζ := by
                rw [← integral_const_mul]; refine integral_congr_ae (Eventually.of_forall fun y => ?_)
                dsimp only
                have hci : IntegrableOn (fun ζ => Complex.exp (Complex.I * (inner ℝ ζ y : ℂ)) * Ahat (D.indicator (e α)) ζ) B₁ volume :=
                  ((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
                    (continuous_id.inner continuous_const)))).mul
                    (Ahat_continuous (integrable_indicator_of_lp hD hD_fin (e α)))).continuousOn.integrableOn_compact
                    (isCompact_closedBall 0 1) |>.mono_set Metric.ball_subset_closedBall
                have hconj : starRingEnd ℂ (∫ ζ in B₁, Complex.exp (Complex.I * (inner ℝ ζ y : ℂ)) * Ahat (D.indicator (e α)) ζ) =
                    ∫ ζ in B₁, Complex.exp (Complex.I * (inner ℝ ζ y : ℂ)) * Ahat (D.indicator (e α)) ζ := by
                  rw [← integral_conj, ← integral_indicator hB_m, ← integral_indicator hB_m,
                    ← (Measure.measurePreserving_neg volume).integral_comp (Homeomorph.neg _).measurableEmbedding]
                  refine integral_congr_ae (Eventually.of_forall fun ζ => ?_)
                  have hm : -ζ ∈ B₁ ↔ ζ ∈ B₁ := by simp [B₁, Metric.mem_ball]
                  by_cases hζ : ζ ∈ B₁
                  · simp only [Set.indicator_of_mem (hm.mpr hζ), Set.indicator_of_mem hζ, map_mul, ← Complex.exp_conj, inner_neg_left]
                    congr 1
                    · congr 1; simp [map_mul, Complex.conj_I, Complex.conj_ofReal]
                    · unfold Ahat fourierBar; rw [← integral_conj]
                      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
                      by_cases hz : z ∈ D
                      · simp only [Set.indicator_of_mem hz, map_mul, Complex.conj_ofReal, inner_neg_left, ← Complex.exp_conj]
                        congr 2; simp [map_mul, Complex.conj_I, Complex.conj_ofReal]
                      · simp [Set.indicator_of_notMem hz]
                  · simp [Set.indicator_of_notMem (mt hm.mp hζ), Set.indicator_of_notMem hζ]
                have him : (∫ ζ in B₁, Complex.exp (Complex.I * (inner ℝ ζ y : ℂ)) * Ahat (D.indicator (e α)) ζ).im = 0 := by
                  have := congrArg Complex.im hconj; simp only [Complex.conj_im] at this; linarith
                have hle : (lCheckFun (e α) y : ℂ) = (c_m : ℂ) * ∫ ζ in B₁, Complex.exp (Complex.I * (inner ℝ ζ y : ℂ)) * Ahat (D.indicator (e α)) ζ := by
                  rw [lCheckFun_eq_fourier hD hD_fin (e α) y]
                  change _ = (c_m : ℂ) * _
                  apply Complex.ext
                  · rw [Complex.re_ofReal_mul, Complex.ofReal_re]
                    change _ = c_m * Complex.reCLM (∫ ζ in B₁, Complex.exp (Complex.I * (inner ℝ ζ y : ℂ)) * Ahat (D.indicator (e α)) ζ)
                    rw [← Complex.reCLM.integral_comp_comm hci]; rfl
                  · rw [Complex.im_ofReal_mul, Complex.ofReal_im, him, mul_zero]
                rw [hle, ← mul_assoc, mul_comm (Complex.exp _) (c_m : ℂ), mul_assoc]; congr 1
                rw [← integral_const_mul]; refine setIntegral_congr_fun hB_m fun ζ _ => ?_
                rw [← mul_assoc, ← Complex.exp_add]; congr 2; rw [inner_sub_left]; push_cast; ring
              rw [show (∫ y, D.indicator (fun y => Complex.exp (-Complex.I * (inner ℝ ξ y : ℂ)) * (lCheckFun (e α) y : ℂ)) y) =
                ∫ y in D, Complex.exp (-Complex.I * (inner ℝ ξ y : ℂ)) * (lCheckFun (e α) y : ℂ) from integral_indicator hD,
                hleft, hswap]
              congr 1; refine setIntegral_congr_fun hB_m fun ζ _ => ?_
              rw [integral_mul_const]; congr 1
              unfold chiHat fourierBar; rw [← integral_indicator hD]
              exact integral_congr_ae (Eventually.of_forall fun y => by by_cases hy : y ∈ D <;> simp [Set.indicator, hy])
            rw [show (fun ζ => chiHat D (ξ - ζ) * (((Real.sqrt (μ α))⁻¹ : ℂ) * Ahat (D.indicator (e α)) ζ)) =
              fun ζ => ((Real.sqrt (μ α))⁻¹ : ℂ) * (chiHat D (ξ - ζ) * Ahat (D.indicator (e α)) ζ) by ext ζ; ring,
              integral_const_mul, mul_left_comm (c_m : ℂ), this]; ring
          rw [hB_b, map_mul, Complex.conj_ofReal, show (cSqWt ξ : ℂ) * bHat α ξ * ((μ α : ℂ) * starRingEnd ℂ (bHat α ξ)) =
            (μ α : ℂ) * (cSqWt ξ : ℂ) * (bHat α ξ * starRingEnd ℂ (bHat α ξ)) by ring,
            Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
        rw [setIntegral_congr_fun hB_m hinner_eq, show (fun ξ => ((μ α * cSqWt ξ * ‖bHat α ξ‖ ^ 2 : ℝ) : ℂ)) =
          fun ξ => ((μ α : ℝ) : ℂ) * ((cSqWt ξ * ‖bHat α ξ‖ ^ 2 : ℝ) : ℂ) by ext ξ; push_cast; ring,
          integral_const_mul]
        rw [show (∫ ξ in B₁, ((cSqWt ξ * ‖bHat α ξ‖ ^ 2 : ℝ) : ℂ)) =
            ((∫ ξ in B₁, cSqWt ξ * ‖bHat α ξ‖ ^ 2 : ℝ) : ℂ) from
          integral_ofReal (f := fun ξ => cSqWt ξ * ‖bHat α ξ‖ ^ 2)]
        push_cast; ring
      have hre_eq := congrArg Complex.re hc_eq
      rw [show (c_m ^ 2 : ℂ) = ((c_m ^ 2 : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul,
        show (∫ p in B₁ ×ˢ B₁, (cSqWt p.1 : ℂ) * (bHat α p.1 * starRingEnd ℂ (bHat α p.2) * starRingEnd ℂ (chiHat D (p.1 - p.2)))).re =
          ∫ p in B₁ ×ˢ B₁, ((cSqWt p.1 : ℂ) * (bHat α p.1 * starRingEnd ℂ (bHat α p.2) * starRingEnd ℂ (chiHat D (p.1 - p.2)))).re from
          (Complex.reCLM.integral_comp_comm (by
            have hb : Continuous (bHat α) := (Ahat_continuous (integrable_indicator_of_lp hD hD_fin (e α))).const_mul ((Real.sqrt (μ α))⁻¹ : ℂ)
            exact ((((Complex.continuous_ofReal.comp cSqWt_continuous).comp continuous_fst).mul
              (((hb.comp continuous_fst).mul (Complex.continuous_conj.comp (hb.comp continuous_snd))).mul
                (Complex.continuous_conj.comp ((chiHat_continuous hD hD_fin).comp (continuous_fst.sub continuous_snd)))) :
              Continuous (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) =>
                (cSqWt p.1 : ℂ) * (bHat α p.1 * starRingEnd ℂ (bHat α p.2) * starRingEnd ℂ (chiHat D (p.1 - p.2))))).continuousOn.integrableOn_compact
              (μ := volume) ((isCompact_closedBall 0 1).prod (isCompact_closedBall 0 1))).mono_set
              (Set.prod_mono Metric.ball_subset_closedBall Metric.ball_subset_closedBall))).symm,
        Complex.ofReal_re] at hre_eq
      have hcongr_re : c_m ^ 2 * ∫ p in B₁ ×ˢ B₁, cSqWt p.1 * (bHat α p.1 * starRingEnd ℂ (bHat α p.2) * starRingEnd ℂ (chiHat D (p.1 - p.2))).re =
          c_m ^ 2 * ∫ p in B₁ ×ˢ B₁, ((cSqWt p.1 : ℂ) * (bHat α p.1 * starRingEnd ℂ (bHat α p.2) * starRingEnd ℂ (chiHat D (p.1 - p.2)))).re := by
        congr 1; exact setIntegral_congr_fun (hB_m.prod hB_m) fun p _ => (Complex.re_ofReal_mul _ _).symm
      exact hcongr_re.trans hre_eq
    dsimp only [GF]
    rw [show (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) =>
        cSqWt p.1 * ((∑ α ∈ F, (gFun (μ α) : ℂ) * bHat α p.1 * starRingEnd ℂ (bHat α p.2)) * starRingEnd ℂ (chiHat D (p.1 - p.2))).re) =
      fun p => ∑ α ∈ F, gFun (μ α) * (cSqWt p.1 * (bHat α p.1 * starRingEnd ℂ (bHat α p.2) * starRingEnd ℂ (chiHat D (p.1 - p.2))).re) by
        ext p; simp only [Finset.sum_mul, Complex.re_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun α _ => ?_
        rw [show (gFun (μ α) : ℂ) * bHat α p.1 * starRingEnd ℂ (bHat α p.2) * starRingEnd ℂ (chiHat D (p.1 - p.2)) =
          (gFun (μ α) : ℂ) * (bHat α p.1 * starRingEnd ℂ (bHat α p.2) * starRingEnd ℂ (chiHat D (p.1 - p.2))) by ring,
          Complex.re_ofReal_mul]; ring,
      integral_finsetSum (s := F) (f := fun α (p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) =>
        gFun (μ α) * (cSqWt p.1 * (bHat α p.1 * starRingEnd ℂ (bHat α p.2) * starRingEnd ℂ (chiHat D (p.1 - p.2))).re))
        fun α _ => hc_int_B1 _ (by
          have hb : Continuous (bHat α) := (Ahat_continuous (integrable_indicator_of_lp hD hD_fin (e α))).const_mul ((Real.sqrt (μ α))⁻¹ : ℂ)
          exact continuous_const.mul ((cSqWt_continuous.comp continuous_fst).mul
            (Complex.continuous_re.comp (((hb.comp continuous_fst).mul
              (Complex.continuous_conj.comp (hb.comp continuous_snd))).mul
              (Complex.continuous_conj.comp ((chiHat_continuous hD hD_fin).comp (continuous_fst.sub continuous_snd))))))),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [integral_const_mul, mul_left_comm (c_m ^ 2), h1 α]; ring
  have hGF_H0 : c_m ^ 2 * ∫ p in B₁ ×ˢ B₁, cWt p.1 * cWt p.2 * (GF p.1 p.2 * starRingEnd ℂ (chiHat D (p.1 - p.2))).re = H0D1 := by
    dsimp only [H0D1]; congr 1; refine setIntegral_congr_fun (hB_m.prod hB_m) fun p _ => ?_
    congr 1; rw [show GF p.1 p.2 * starRingEnd ℂ (chiHat D (p.1 - p.2)) =
      starRingEnd ℂ (chiHat D (p.1 - p.2) * starRingEnd ℂ (GF p.1 p.2)) by simp [mul_comm], Complex.conj_re]
  have hsq_exp : ∫ p in B₁ ×ˢ B₁, (cWt p.1 - cWt p.2) ^ 2 * (GF p.1 p.2 * starRingEnd ℂ (chiHat D (p.1 - p.2))).re =
      2 * (∫ p in B₁ ×ˢ B₁, cSqWt p.1 * (GF p.1 p.2 * starRingEnd ℂ (chiHat D (p.1 - p.2))).re) -
      2 * (∫ p in B₁ ×ˢ B₁, cWt p.1 * cWt p.2 * (GF p.1 p.2 * starRingEnd ℂ (chiHat D (p.1 - p.2))).re) := by
    have h_i1 := hc_int_B1 _ ((cSqWt_continuous.comp continuous_fst).mul (Complex.continuous_re.comp (hGF_cont.mul (Complex.continuous_conj.comp ((chiHat_continuous hD hD_fin).comp (continuous_fst.sub continuous_snd))))))
    have h_i2 := hc_int_B1 _ ((cSqWt_continuous.comp continuous_snd).mul (Complex.continuous_re.comp (hGF_cont.mul (Complex.continuous_conj.comp ((chiHat_continuous hD hD_fin).comp (continuous_fst.sub continuous_snd))))))
    have h_i3 := hc_int_B1 _ (((cWt_continuous.comp continuous_fst).mul (cWt_continuous.comp continuous_snd)).mul (Complex.continuous_re.comp (hGF_cont.mul (Complex.continuous_conj.comp ((chiHat_continuous hD hD_fin).comp (continuous_fst.sub continuous_snd))))))
    have hs := integral_sub (h_i1.add h_i2) (h_i3.const_mul 2)
    have ha := integral_add h_i1 h_i2
    dsimp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply, Function.comp_apply] at hs ha
    rw [show (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) =>
        (cWt p.1 - cWt p.2) ^ 2 * (GF p.1 p.2 * starRingEnd ℂ (chiHat D (p.1 - p.2))).re) =
      fun p => (cSqWt p.1 * (GF p.1 p.2 * starRingEnd ℂ (chiHat D (p.1 - p.2))).re +
        cSqWt p.2 * (GF p.1 p.2 * starRingEnd ℂ (chiHat D (p.1 - p.2))).re) -
        2 * (cWt p.1 * cWt p.2 * (GF p.1 p.2 * starRingEnd ℂ (chiHat D (p.1 - p.2))).re) by
          ext p; rw [← cWt_sq, ← cWt_sq]; ring,
      hs, ha, integral_const_mul]; linarith [hGF_swap]
  have h1 := congrArg (fun x => c_m ^ 2 * x) hsq_exp
  rw [mul_sub, mul_left_comm (c_m ^ 2) 2, mul_left_comm (c_m ^ 2) 2, hGF_all, hGF_H0] at h1
  linarith [h1]


private theorem section_xKer_DC {m N : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin m))} (hD : MeasurableSet D) (hD_fin : volume D < ⊤)
    (T : Matrix (Fin N) (Fin N) ℝ) (hT : T.IsHermitian)
    (A : Fin N → EuclideanSpace ℝ (Fin m) → ℝ)
    (hA : ∀ i, Integrable (A i) volume) (hA2 : ∀ i, MemLp (A i) 2 volume)
    (hsupp : ∀ i, ∀ y, y ∉ D → A i y = 0)
    (hA_neg : ∀ i ξ, Ahat (A i) (-ξ) = starRingEnd ℂ (Ahat (A i) ξ))
    (hchi_neg : ∀ δ, chiHat D (-δ) = starRingEnd ℂ (chiHat D δ)) :
    let c_m : ℝ := ((2 * Real.pi) ^ m)⁻¹
    let B₁ : Set (EuclideanSpace ℝ (Fin m)) := Metric.ball 0 1
    let q := matQ T hT
    let gramCQ : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i j => ∫ y in Dᶜ, cFun (A i) y * cFun (A j) y
    2 * (q * gramCQ).trace =
      (c_m ^ 2 * ∫ p in B₁ ×ˢ B₁, (cWt p.1 - cWt p.2) ^ 2 * (xKer T hT A p.1 p.2 * starRingEnd ℂ (chiHat D (p.1 - p.2))).re) +
      2 * (c_m ^ 2 * ∫ p in B₁ ×ˢ B₁ᶜ, cSqWt p.1 * (xKer T hT A p.1 p.2 * starRingEnd ℂ (chiHat D (p.1 - p.2))).re) := by
  intro c_m B₁ q gramCQ
  have hc_pos : 0 < c_m := by positivity [Real.pi_pos]
  let μD : Measure (EuclideanSpace ℝ (Fin m)) := volume.restrict D
  haveI : IsFiniteMeasure μD := ⟨by simp [μD, hD_fin]⟩
  have hB_m : MeasurableSet B₁ := Metric.isOpen_ball.measurableSet
  have hB_fin : volume B₁ < ⊤ := measure_ball_lt_top
  have hq_sym : qᵀ = q := by unfold q matQ; rw [Matrix.transpose_smul]; congr 1; exact (symMatFun_isSymm _ hT).eq
  have hvol_BB : (volume : Measure (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m))).restrict (B₁ ×ˢ B₁) =
      (volume.restrict B₁).prod (volume.restrict B₁) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  have hc_int_B1 : ∀ (f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) → ℝ), Continuous f →
      IntegrableOn f (B₁ ×ˢ B₁) volume := fun f hf =>
    (hf.continuousOn.integrableOn_compact ((isCompact_closedBall 0 1).prod (isCompact_closedBall 0 1))).mono_set
      (Set.prod_mono Metric.ball_subset_closedBall Metric.ball_subset_closedBall)
  have hxKer_cont : Continuous (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) => xKer T hT A p.1 p.2) :=
    continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      (continuous_const.mul ((Ahat_continuous (hA i)).comp continuous_fst)).mul
        (Complex.continuous_conj.comp ((Ahat_continuous (hA j)).comp continuous_snd))
  have hfull_int_c : ∀ i j, IntegrableOn (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) =>
      (cSqWt p.1 : ℂ) * (Ahat (A i) p.1 * (starRingEnd ℂ (Ahat (A j) p.2) * starRingEnd ℂ (chiHat D (p.1 - p.2)))))
      (B₁ ×ˢ Set.univ) volume := fun i j => by
    have hvol_BU : (volume : Measure (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m))).restrict (B₁ ×ˢ Set.univ) =
        (volume.restrict B₁).prod (volume.restrict Set.univ) := by
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    change Integrable _ ((volume : Measure _).restrict (B₁ ×ˢ Set.univ)); rw [hvol_BU]
    have hchi_L2_fn : ∀ ξ : EuclideanSpace ℝ (Fin m), MemLp (fun ζ => chiHat D (ξ - ζ)) 2 volume := fun ξ => by
      have htr : MeasurePreserving (fun ζ : EuclideanSpace ℝ (Fin m) => ξ - ζ) volume volume := by
        simpa [Function.comp_def, sub_eq_add_neg] using
          (measurePreserving_add_left (volume : Measure (EuclideanSpace ℝ (Fin m))) ξ).comp
            (Measure.measurePreserving_neg volume)
      exact ((memLp_two_iff_integrable_sq_norm (chiHat_continuous hD hD_fin).aestronglyMeasurable).mpr
        (chiHat_norm_sq_integrable hD hD_fin)).comp_measurePreserving htr
    have hmeas : AEStronglyMeasurable (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) =>
        (cSqWt p.1 : ℂ) * (Ahat (A i) p.1 * (starRingEnd ℂ (Ahat (A j) p.2) * starRingEnd ℂ (chiHat D (p.1 - p.2)))))
        ((volume.restrict B₁).prod (volume.restrict Set.univ)) :=
      (((Complex.continuous_ofReal.comp cSqWt_continuous).comp continuous_fst).mul
        (((Ahat_continuous (hA i)).comp continuous_fst).mul
          ((Complex.continuous_conj.comp ((Ahat_continuous (hA j)).comp continuous_snd)).mul
            (Complex.continuous_conj.comp ((chiHat_continuous hD hD_fin).comp (continuous_fst.sub continuous_snd)))))).aestronglyMeasurable
    refine integrable_prod_iff hmeas |>.mpr ⟨?_, ?_⟩
    · exact Eventually.of_forall fun ξ =>
        ((((memLp_conj (Ahat_memLp (hA j) (hA2 j))).integrable_mul (memLp_conj (hchi_L2_fn ξ))).const_mul ((cSqWt ξ : ℂ) * Ahat (A i) ξ)).congr
          (Eventually.of_forall fun ζ => by dsimp only [Pi.mul_apply]; ring)).integrableOn
    · set Mbd : ℝ := (∫ z, ‖A i z‖) * (Real.sqrt (∫ ζ, ‖Ahat (A j) ζ‖ ^ 2) * Real.sqrt ((volume D).toReal / c_m))
      refine (integrableOn_const (hs := hB_fin.ne) (C := Mbd) (hC := eNorm_ne_top)).mono'
        (StronglyMeasurable.integral_prod_right (ν := volume.restrict Set.univ)
          (f := fun ξ ζ => ‖(cSqWt ξ : ℂ) * (Ahat (A i) ξ * (starRingEnd ℂ (Ahat (A j) ζ) * starRingEnd ℂ (chiHat D (ξ - ζ))))‖)
          (((Complex.continuous_ofReal.comp cSqWt_continuous).comp continuous_fst).mul
            (((Ahat_continuous (hA i)).comp continuous_fst).mul
              ((Complex.continuous_conj.comp ((Ahat_continuous (hA j)).comp continuous_snd)).mul
                (Complex.continuous_conj.comp ((chiHat_continuous hD hD_fin).comp (continuous_fst.sub continuous_snd)))))).norm.stronglyMeasurable).aestronglyMeasurable
        (Eventually.of_forall fun ξ => by
          rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _), Measure.restrict_univ]
          have hrew : ∫ ζ, ‖(cSqWt ξ : ℂ) * (Ahat (A i) ξ * (starRingEnd ℂ (Ahat (A j) ζ) * starRingEnd ℂ (chiHat D (ξ - ζ))))‖ =
              cSqWt ξ * ‖Ahat (A i) ξ‖ * ∫ ζ, ‖Ahat (A j) ζ‖ * ‖chiHat D (ξ - ζ)‖ := by
            rw [← integral_const_mul]; refine integral_congr_ae (Eventually.of_forall fun ζ => by
              simp [norm_mul, Complex.norm_real, Real.norm_of_nonneg (cSqWt_nonneg _), RCLike.norm_conj]; ring)
          have hcs : ∫ ζ, ‖Ahat (A j) ζ‖ * ‖chiHat D (ξ - ζ)‖ ≤
              Real.sqrt (∫ ζ, ‖Ahat (A j) ζ‖ ^ 2) * Real.sqrt ((volume D).toReal / c_m) := by
            have hchi_eq : ∫ ζ, ‖chiHat D (ξ - ζ)‖ ^ 2 = (volume D).toReal / c_m := by
              rw [← chiHat_norm_sq_integral_eq hD hD_fin ξ]; dsimp only [c_m]; field_simp [Real.pi_pos.ne']
            have hhol := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg
              (μ := volume) (f := fun ζ => ‖Ahat (A j) ζ‖) (g := fun ζ => ‖chiHat D (ξ - ζ)‖)
              Real.HolderConjugate.two_two
              (Eventually.of_forall fun _ => norm_nonneg _) (Eventually.of_forall fun _ => norm_nonneg _)
              (by simpa only [ENNReal.ofReal_ofNat] using (Ahat_memLp (hA j) (hA2 j)).norm)
              (by simpa only [ENNReal.ofReal_ofNat] using (hchi_L2_fn ξ).norm)
            simp only [Real.rpow_two] at hhol
            rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, hchi_eq] at hhol
            exact hhol
          rw [hrew]
          have hAi_nn : 0 ≤ ∫ z, ‖A i z‖ := integral_nonneg fun z => norm_nonneg (A i z)
          calc cSqWt ξ * ‖Ahat (A i) ξ‖ * ∫ ζ, ‖Ahat (A j) ζ‖ * ‖chiHat D (ξ - ζ)‖
              ≤ (1 * ∫ z, ‖A i z‖) * (Real.sqrt (∫ ζ, ‖Ahat (A j) ζ‖ ^ 2) * Real.sqrt ((volume D).toReal / c_m)) :=
                mul_le_mul (mul_le_mul (by rw [← cWt_sq]; exact pow_le_one₀ (cWt_nonneg _) (cWt_le_one _))
                  (Ahat_norm_le (hA i) ξ) (norm_nonneg _) zero_le_one) hcs
                  (integral_nonneg fun _ => by positivity) (mul_nonneg zero_le_one hAi_nn)
            _ = Mbd := by simp [Mbd])
  have hfull_int_r : ∀ i j, IntegrableOn (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) =>
      q i j * (cSqWt p.1 * (Ahat (A i) p.1 * starRingEnd ℂ (Ahat (A j) p.2) * starRingEnd ℂ (chiHat D (p.1 - p.2))).re))
      (B₁ ×ˢ Set.univ) volume := fun i j =>
    ((Complex.reCLM.integrable_comp (hfull_int_c i j)).congr (Eventually.of_forall fun p => by
      dsimp only [Complex.reCLM_apply]; rw [Complex.re_ofReal_mul]; ring)).const_mul (q i j)
  have hfull_eq : ∀ i j, c_m ^ 2 * ∫ p in B₁ ×ˢ Set.univ,
      cSqWt p.1 * (Ahat (A i) p.1 * starRingEnd ℂ (Ahat (A j) p.2) * starRingEnd ℂ (chiHat D (p.1 - p.2))).re =
      gramC2 A i j := fun i j => by
    have hvol_BU : (volume : Measure (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m))).restrict (B₁ ×ˢ Set.univ) =
        (volume.restrict B₁).prod (volume.restrict Set.univ) := by
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    have hpr := integral_prod _ (by rw [← hvol_BU]; exact hfull_int_c i j)
    have hvol_BU : (volume : Measure (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m))).restrict (B₁ ×ˢ Set.univ) =
        (volume.restrict B₁).prod (volume.restrict Set.univ) := by
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    have hc_eq : (c_m ^ 2 : ℂ) * ∫ p in B₁ ×ˢ Set.univ,
        (cSqWt p.1 : ℂ) * (Ahat (A i) p.1 * (starRingEnd ℂ (Ahat (A j) p.2) * starRingEnd ℂ (chiHat D (p.1 - p.2)))) =
        (gramC2 A i j : ℂ) := by
      rw [hvol_BU, hpr, sq, mul_assoc, ← integral_const_mul]
      have hinner_ξ : ∀ ξ ∈ B₁, (c_m : ℂ) * ∫ ζ in Set.univ,
          (cSqWt ξ : ℂ) * Ahat (A i) ξ * (starRingEnd ℂ (Ahat (A j) ζ) * starRingEnd ℂ (chiHat D (ξ - ζ))) =
          (cSqWt ξ : ℂ) * (Ahat (A i) ξ * starRingEnd ℂ (Ahat (A j) ξ)) := fun ξ _ => by
        rw [Measure.restrict_univ,
          show (fun ζ => (cSqWt ξ : ℂ) * Ahat (A i) ξ * (starRingEnd ℂ (Ahat (A j) ζ) * starRingEnd ℂ (chiHat D (ξ - ζ)))) =
            fun ζ => (cSqWt ξ : ℂ) * Ahat (A i) ξ * starRingEnd ℂ (chiHat D (ξ - ζ) * Ahat (A j) ζ) by
              ext ζ; rw [map_mul, mul_comm (starRingEnd ℂ (chiHat D (ξ - ζ)))],
          integral_const_mul, mul_left_comm (c_m : ℂ), integral_conj,
          show (c_m : ℂ) * starRingEnd ℂ (∫ ζ, chiHat D (ξ - ζ) * Ahat (A j) ζ) =
            starRingEnd ℂ ((c_m : ℂ) * ∫ ζ, chiHat D (ξ - ζ) * Ahat (A j) ζ) by
              simp [map_mul, Complex.conj_ofReal]]
        dsimp only [c_m]
        push_cast
        rw [conv_chiHat_Ahat_eq hD hD_fin (hA j) (hA2 j) (hsupp j) ξ]; ring
      have hpr_eq : ∫ ξ in B₁, (c_m : ℂ) * ∫ ζ in Set.univ,
          (cSqWt ξ : ℂ) * Ahat (A i) ξ * (starRingEnd ℂ (Ahat (A j) ζ) * starRingEnd ℂ (chiHat D (ξ - ζ))) =
          ∫ ξ in B₁, (cSqWt ξ : ℂ) * (Ahat (A i) ξ * starRingEnd ℂ (Ahat (A j) ξ)) :=
        setIntegral_congr_fun hB_m hinner_ξ
      rw [show (fun a => (c_m : ℂ) * ∫ y in Set.univ, (cSqWt (a, y).1 : ℂ) *
            (Ahat (A i) (a, y).1 * (starRingEnd ℂ (Ahat (A j) (a, y).2) * starRingEnd ℂ (chiHat D ((a, y).1 - (a, y).2))))) =
        fun ξ => (c_m : ℂ) * ∫ ζ in Set.univ, (cSqWt ξ : ℂ) * Ahat (A i) ξ * (starRingEnd ℂ (Ahat (A j) ζ) * starRingEnd ℂ (chiHat D (ξ - ζ))) by
          ext ξ; congr 2; ext ζ; ring, hpr_eq]
      have hfull_ξ : ∫ ξ in B₁, (cSqWt ξ : ℂ) * (Ahat (A i) ξ * starRingEnd ℂ (Ahat (A j) ξ)) =
          ∫ ξ, (cSqWt ξ : ℂ) * (Ahat (A i) ξ * starRingEnd ℂ (Ahat (A j) ξ)) := by
        rw [← integral_indicator hB_m]; refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
        by_cases hξ : ξ ∈ B₁
        · simp [Set.indicator_of_mem hξ]
        · have h0 : cSqWt ξ = 0 := by rw [← cWt_sq, cWt_eq_zero_of_one_le (by simpa [B₁, Metric.mem_ball] using hξ)]; ring
          simp [Set.indicator_of_notMem hξ, h0]
      rw [hfull_ξ]
      have him0 : (∫ ξ, (cSqWt ξ : ℂ) * (Ahat (A i) ξ * starRingEnd ℂ (Ahat (A j) ξ))).im = 0 := by
        have hconj : starRingEnd ℂ (∫ ξ, (cSqWt ξ : ℂ) * (Ahat (A i) ξ * starRingEnd ℂ (Ahat (A j) ξ))) =
            ∫ ξ, (cSqWt ξ : ℂ) * (Ahat (A i) ξ * starRingEnd ℂ (Ahat (A j) ξ)) := by
          rw [← integral_conj, ← (Measure.measurePreserving_neg volume).integral_comp (Homeomorph.neg _).measurableEmbedding]
          refine integral_congr_ae (Eventually.of_forall fun ξ => by
            simp [map_mul, Complex.conj_ofReal, hA_neg i ξ, hA_neg j ξ, show cSqWt (-ξ) = cSqWt ξ by unfold cSqWt; simp])
        have := congrArg Complex.im hconj; simp only [Complex.conj_im] at this; linarith
      have hre : (∫ ξ, (cSqWt ξ : ℂ) * (Ahat (A i) ξ * starRingEnd ℂ (Ahat (A j) ξ))).re =
          ∫ ξ, cSqWt ξ * (Ahat (A i) ξ * starRingEnd ℂ (Ahat (A j) ξ)).re := by
        have hci : Integrable (fun ξ => (cSqWt ξ : ℂ) * (Ahat (A i) ξ * starRingEnd ℂ (Ahat (A j) ξ))) volume := by
          have hi_B : IntegrableOn (fun ξ => (cSqWt ξ : ℂ) * (Ahat (A i) ξ * starRingEnd ℂ (Ahat (A j) ξ))) B₁ volume :=
            (((Complex.continuous_ofReal.comp cSqWt_continuous).mul
              ((Ahat_continuous (hA i)).mul (Complex.continuous_conj.comp (Ahat_continuous (hA j))))).continuousOn.integrableOn_compact
              (μ := volume) (isCompact_closedBall 0 1)).mono_set Metric.ball_subset_closedBall
          rw [← integrable_indicator_iff hB_m] at hi_B
          refine hi_B.congr (Eventually.of_forall fun ξ => ?_)
          by_cases hξ : ξ ∈ B₁
          · simp [Set.indicator_of_mem hξ]
          · have h0 : cSqWt ξ = 0 := by rw [← cWt_sq, cWt_eq_zero_of_one_le (by simpa [B₁, Metric.mem_ball] using hξ)]; ring
            dsimp only; rw [Set.indicator_of_notMem hξ, h0]; simp
        rw [show (∫ ξ, (cSqWt ξ : ℂ) * (Ahat (A i) ξ * starRingEnd ℂ (Ahat (A j) ξ))).re =
            ∫ ξ, ((cSqWt ξ : ℂ) * (Ahat (A i) ξ * starRingEnd ℂ (Ahat (A j) ξ))).re from
          (Complex.reCLM.integral_comp_comm hci).symm]
        exact integral_congr_ae (Eventually.of_forall fun ξ => Complex.re_ofReal_mul _ _)
      unfold gramC2; simp only [Matrix.of_apply]; apply Complex.ext
      · rw [Complex.re_ofReal_mul, hre, Complex.ofReal_re]
      · rw [Complex.im_ofReal_mul, him0, mul_zero, Complex.ofReal_im]
    have hre_eq := congrArg Complex.re hc_eq
    rw [show (c_m ^ 2 : ℂ) = ((c_m ^ 2 : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul, Complex.ofReal_re,
      show (∫ p in B₁ ×ˢ Set.univ, (cSqWt p.1 : ℂ) * (Ahat (A i) p.1 * (starRingEnd ℂ (Ahat (A j) p.2) * starRingEnd ℂ (chiHat D (p.1 - p.2))))).re =
        ∫ p in B₁ ×ˢ Set.univ, ((cSqWt p.1 : ℂ) * (Ahat (A i) p.1 * (starRingEnd ℂ (Ahat (A j) p.2) * starRingEnd ℂ (chiHat D (p.1 - p.2))))).re from
        (Complex.reCLM.integral_comp_comm (hfull_int_c i j)).symm] at hre_eq
    have hcongr : c_m ^ 2 * ∫ p in B₁ ×ˢ Set.univ, cSqWt p.1 * (Ahat (A i) p.1 * starRingEnd ℂ (Ahat (A j) p.2) * starRingEnd ℂ (chiHat D (p.1 - p.2))).re =
        c_m ^ 2 * ∫ p in B₁ ×ˢ Set.univ, ((cSqWt p.1 : ℂ) * (Ahat (A i) p.1 * (starRingEnd ℂ (Ahat (A j) p.2) * starRingEnd ℂ (chiHat D (p.1 - p.2))))).re := by
      congr 1; exact setIntegral_congr_fun (hB_m.prod MeasurableSet.univ) fun p _ => by rw [Complex.re_ofReal_mul, mul_assoc]
    exact hcongr.trans hre_eq
  -- Spatial integral `c_m² ∬_{B₁²} cWt ξ cWt ζ Re(Ahat_i ξ conj(Ahat_j ζ) conj(chiHat(ξ-ζ))) = ∫_D cFun A_i * cFun A_j`!
  have hD_eq : ∀ i j, c_m ^ 2 * ∫ p in B₁ ×ˢ B₁,
      cWt p.1 * cWt p.2 * (Ahat (A i) p.1 * starRingEnd ℂ (Ahat (A j) p.2) * starRingEnd ℂ (chiHat D (p.1 - p.2))).re =
      ∫ y in D, cFun (A i) y * cFun (A j) y := fun i j => by
    have hc_eq : (c_m ^ 2 : ℂ) * ∫ p in B₁ ×ˢ B₁,
        (cWt p.1 * cWt p.2 : ℂ) * (Ahat (A i) p.1 * starRingEnd ℂ (Ahat (A j) p.2) * starRingEnd ℂ (chiHat D (p.1 - p.2))) =
        ((∫ y in D, cFun (A i) y * cFun (A j) y : ℝ) : ℂ) := by
      have htrip : Integrable (fun q : (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) × EuclideanSpace ℝ (Fin m) =>
          Complex.exp (Complex.I * (inner ℝ (q.1.1 - q.1.2) q.2 : ℂ)) *
            ((cWt q.1.1 : ℂ) * Ahat (A i) q.1.1) * ((cWt q.1.2 : ℂ) * starRingEnd ℂ (Ahat (A j) q.1.2)))
          (((volume.restrict B₁).prod (volume.restrict B₁)).prod μD) := by
        set Mi := ∫ z, ‖A i z‖
        set Mj := ∫ z, ‖A j z‖
        haveI : IsFiniteMeasure (volume.restrict B₁) := ⟨by simp [hB_fin]⟩
        have hcont : Continuous (fun q : (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) × EuclideanSpace ℝ (Fin m) =>
            Complex.exp (Complex.I * (inner ℝ (q.1.1 - q.1.2) q.2 : ℂ)) *
              ((cWt q.1.1 : ℂ) * Ahat (A i) q.1.1) * ((cWt q.1.2 : ℂ) * starRingEnd ℂ (Ahat (A j) q.1.2))) :=
          ((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
            (((continuous_fst.comp continuous_fst).sub (continuous_snd.comp continuous_fst)).inner continuous_snd)))).mul
            (((Complex.continuous_ofReal.comp cWt_continuous).comp (continuous_fst.comp continuous_fst)).mul
              ((Ahat_continuous (hA i)).comp (continuous_fst.comp continuous_fst)))).mul
            (((Complex.continuous_ofReal.comp cWt_continuous).comp (continuous_snd.comp continuous_fst)).mul
              (Complex.continuous_conj.comp ((Ahat_continuous (hA j)).comp (continuous_snd.comp continuous_fst))))
        exact (integrable_const (μ := ((volume.restrict B₁).prod (volume.restrict B₁)).prod μD) (Mi * Mj * 1)).mono'
          hcont.aestronglyMeasurable
          (Eventually.of_forall fun q => by
            rw [norm_mul, norm_mul, show Complex.I * (inner ℝ (q.1.1 - q.1.2) q.2 : ℂ) = (inner ℝ (q.1.1 - q.1.2) q.2 : ℂ) * Complex.I by ring,
              Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul, norm_mul,
              Complex.norm_real, Real.norm_of_nonneg (cWt_nonneg _), Complex.norm_real, Real.norm_of_nonneg (cWt_nonneg _),
              RCLike.norm_conj, mul_one]
            have hMi_nn : 0 ≤ Mi := integral_nonneg fun z => norm_nonneg (A i z)
            have hMj_nn : 0 ≤ Mj := integral_nonneg fun z => norm_nonneg (A j z)
            exact mul_le_mul ((mul_le_of_le_one_left (norm_nonneg _) (cWt_le_one _)).trans (Ahat_norm_le (hA i) _))
              ((mul_le_of_le_one_left (norm_nonneg _) (cWt_le_one _)).trans (Ahat_norm_le (hA j) _))
              (mul_nonneg (cWt_nonneg _) (norm_nonneg _)) hMi_nn)
      have hsw := MeasureTheory.integral_integral_swap (μ := (volume.restrict B₁).prod (volume.restrict B₁)) (ν := μD)
        (f := fun p y => Complex.exp (Complex.I * (inner ℝ (p.1 - p.2) y : ℂ)) *
          ((cWt p.1 : ℂ) * Ahat (A i) p.1) * ((cWt p.2 : ℂ) * starRingEnd ℂ (Ahat (A j) p.2))) htrip
      have hl : ∫ p in B₁ ×ˢ B₁, (cWt p.1 * cWt p.2 : ℂ) * (Ahat (A i) p.1 * starRingEnd ℂ (Ahat (A j) p.2) * starRingEnd ℂ (chiHat D (p.1 - p.2))) =
          ∫ p, ∫ y, Complex.exp (Complex.I * (inner ℝ (p.1 - p.2) y : ℂ)) *
            ((cWt p.1 : ℂ) * Ahat (A i) p.1) * ((cWt p.2 : ℂ) * starRingEnd ℂ (Ahat (A j) p.2))
            ∂μD ∂((volume.restrict B₁).prod (volume.restrict B₁)) := by
        rw [← hvol_BB]; refine setIntegral_congr_fun (hB_m.prod hB_m) fun p _ => ?_
        rw [integral_mul_const, integral_mul_const]
        have hchi_c : starRingEnd ℂ (chiHat D (p.1 - p.2)) = ∫ y in D, Complex.exp (Complex.I * (inner ℝ (p.1 - p.2) y : ℂ)) := by
          unfold chiHat fourierBar; rw [← integral_conj, ← integral_indicator hD]
          refine integral_congr_ae (Eventually.of_forall fun y => by
            by_cases hy : y ∈ D
            · simp [Set.indicator_of_mem hy, ← Complex.exp_conj, Complex.conj_I]
            · simp [Set.indicator_of_notMem hy])
        rw [hchi_c]; ring
      rw [hl, hsw, ← integral_const_mul]
      symm
      rw [show ((∫ y in D, cFun (A i) y * cFun (A j) y : ℝ) : ℂ) =
          ∫ y, ((cFun (A i) y * cFun (A j) y : ℝ) : ℂ) ∂μD from
        (integral_ofReal (f := fun y => cFun (A i) y * cFun (A j) y)).symm]
      symm
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      dsimp only
      have h1 : ∫ ξ in B₁, Complex.exp (Complex.I * (inner ℝ ξ y : ℂ)) * ((cWt ξ : ℂ) * Ahat (A i) ξ) =
          ∫ ξ, Complex.exp (Complex.I * (inner ℝ ξ y : ℂ)) * ((cWt ξ : ℂ) * Ahat (A i) ξ) := by
        rw [← integral_indicator hB_m]; refine integral_congr_ae (Eventually.of_forall fun ξ => by
          by_cases hξ : ξ ∈ B₁
          · simp [Set.indicator_of_mem hξ]
          · simp [Set.indicator_of_notMem hξ, cWt_eq_zero_of_one_le (by simpa [B₁, Metric.mem_ball] using hξ)])
      have h2 : ∫ ζ in B₁, Complex.exp (-Complex.I * (inner ℝ ζ y : ℂ)) * ((cWt ζ : ℂ) * starRingEnd ℂ (Ahat (A j) ζ)) =
          starRingEnd ℂ (∫ ζ, Complex.exp (Complex.I * (inner ℝ ζ y : ℂ)) * ((cWt ζ : ℂ) * Ahat (A j) ζ)) := by
        rw [← integral_conj, ← integral_indicator hB_m]; refine integral_congr_ae (Eventually.of_forall fun ζ => by
          by_cases hζ : ζ ∈ B₁
          · simp [Set.indicator_of_mem hζ, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, Complex.conj_I]
          · simp [Set.indicator_of_notMem hζ, cWt_eq_zero_of_one_le (by simpa [B₁, Metric.mem_ball] using hζ)])
      have hhe : (∫ p, Complex.exp (Complex.I * (inner ℝ (p.1 - p.2) y : ℂ)) * ((cWt p.1 : ℂ) * Ahat (A i) p.1) *
          ((cWt p.2 : ℂ) * starRingEnd ℂ (Ahat (A j) p.2)) ∂((volume.restrict B₁).prod (volume.restrict B₁))) =
          ∫ p, (Complex.exp (Complex.I * (inner ℝ p.1 y : ℂ)) * ((cWt p.1 : ℂ) * Ahat (A i) p.1)) *
            (Complex.exp (-Complex.I * (inner ℝ p.2 y : ℂ)) * ((cWt p.2 : ℂ) * starRingEnd ℂ (Ahat (A j) p.2)))
            ∂((volume.restrict B₁).prod (volume.restrict B₁)) :=
        integral_congr_ae (Eventually.of_forall fun p => by
          dsimp only
          rw [show Complex.exp (Complex.I * (inner ℝ (p.1 - p.2) y : ℂ)) =
            Complex.exp (Complex.I * (inner ℝ p.1 y : ℂ)) * Complex.exp (-Complex.I * (inner ℝ p.2 y : ℂ)) by
              rw [← Complex.exp_add]; congr 2; rw [inner_sub_left]; push_cast; ring]; ring)
      have hconj_j : (c_m : ℂ) * starRingEnd ℂ (∫ ζ, Complex.exp (Complex.I * (inner ℝ ζ y : ℂ)) * ((cWt ζ : ℂ) * Ahat (A j) ζ)) =
          (cFun (A j) y : ℂ) := by
        rw [← Complex.conj_ofReal c_m, ← map_mul, show (c_m : ℂ) = ((((2 * Real.pi) ^ m)⁻¹ : ℝ) : ℂ) from rfl,
          ← cFun_eq_real (hA j) y, Complex.conj_ofReal]
      rw [hhe, integral_prod_mul (μ := volume.restrict B₁) (ν := volume.restrict B₁)
        (f := fun ξ => Complex.exp (Complex.I * (inner ℝ ξ y : ℂ)) * ((cWt ξ : ℂ) * Ahat (A i) ξ))
        (g := fun ζ => Complex.exp (-Complex.I * (inner ℝ ζ y : ℂ)) * ((cWt ζ : ℂ) * starRingEnd ℂ (Ahat (A j) ζ))),
        h1, h2, Complex.ofReal_mul, sq]
      rw [show (c_m : ℂ) * (c_m : ℂ) *
            ((∫ ξ, Complex.exp (Complex.I * (inner ℝ ξ y : ℂ)) * ((cWt ξ : ℂ) * Ahat (A i) ξ)) *
              starRingEnd ℂ (∫ ζ, Complex.exp (Complex.I * (inner ℝ ζ y : ℂ)) * ((cWt ζ : ℂ) * Ahat (A j) ζ))) =
          ((c_m : ℂ) * ∫ ξ, Complex.exp (Complex.I * (inner ℝ ξ y : ℂ)) * ((cWt ξ : ℂ) * Ahat (A i) ξ)) *
          ((c_m : ℂ) * starRingEnd ℂ (∫ ζ, Complex.exp (Complex.I * (inner ℝ ζ y : ℂ)) * ((cWt ζ : ℂ) * Ahat (A j) ζ))) by ring,
        hconj_j, show (c_m : ℂ) = ((((2 * Real.pi) ^ m)⁻¹ : ℝ) : ℂ) from rfl, ← cFun_eq_real (hA i) y]
    have hre_eq := congrArg Complex.re hc_eq
    have hi_c : IntegrableOn (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) =>
        (cWt p.1 * cWt p.2 : ℂ) * (Ahat (A i) p.1 * starRingEnd ℂ (Ahat (A j) p.2) * starRingEnd ℂ (chiHat D (p.1 - p.2))))
        (B₁ ×ˢ B₁) volume := by
      have hcont : Continuous (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) =>
          (cWt p.1 * cWt p.2 : ℂ) * (Ahat (A i) p.1 * starRingEnd ℂ (Ahat (A j) p.2) * starRingEnd ℂ (chiHat D (p.1 - p.2)))) :=
        (((Complex.continuous_ofReal.comp cWt_continuous).comp continuous_fst).mul
          ((Complex.continuous_ofReal.comp cWt_continuous).comp continuous_snd)).mul
          ((((Ahat_continuous (hA i)).comp continuous_fst).mul
            (Complex.continuous_conj.comp ((Ahat_continuous (hA j)).comp continuous_snd))).mul
            (Complex.continuous_conj.comp ((chiHat_continuous hD hD_fin).comp (continuous_fst.sub continuous_snd))))
      exact (hcont.continuousOn.integrableOn_compact
        (μ := volume) ((isCompact_closedBall 0 1).prod (isCompact_closedBall 0 1))).mono_set
        (Set.prod_mono Metric.ball_subset_closedBall Metric.ball_subset_closedBall)
    rw [show (c_m ^ 2 : ℂ) = ((c_m ^ 2 : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul, Complex.ofReal_re,
      show (∫ p in B₁ ×ˢ B₁, (cWt p.1 * cWt p.2 : ℂ) * (Ahat (A i) p.1 * starRingEnd ℂ (Ahat (A j) p.2) * starRingEnd ℂ (chiHat D (p.1 - p.2)))).re =
        ∫ p in B₁ ×ˢ B₁, ((cWt p.1 * cWt p.2 : ℂ) * (Ahat (A i) p.1 * starRingEnd ℂ (Ahat (A j) p.2) * starRingEnd ℂ (chiHat D (p.1 - p.2)))).re from
        (Complex.reCLM.integral_comp_comm hi_c).symm] at hre_eq
    have h_eq : ∫ p in B₁ ×ˢ B₁, cWt p.1 * cWt p.2 *
        (Ahat (A i) p.1 * starRingEnd ℂ (Ahat (A j) p.2) * starRingEnd ℂ (chiHat D (p.1 - p.2))).re =
        ∫ p in B₁ ×ˢ B₁, ((cWt p.1 * cWt p.2 : ℂ) *
          (Ahat (A i) p.1 * starRingEnd ℂ (Ahat (A j) p.2) * starRingEnd ℂ (chiHat D (p.1 - p.2)))).re :=
      setIntegral_congr_fun (hB_m.prod hB_m) fun p _ => by
        rw [show (cWt p.1 * cWt p.2 : ℂ) = ((cWt p.1 * cWt p.2 : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul]
    exact (congrArg (fun x => c_m ^ 2 * x) h_eq).trans hre_eq
  have htr_eq : (q * gramCQ).trace = (q * gramC2 A).trace - ∑ i, ∑ j, q i j * ∫ y in D, cFun (A i) y * cFun (A j) y := by
    have hsub : ∀ i j, gramCQ i j = gramC2 A i j - ∫ y in D, cFun (A i) y * cFun (A j) y := fun i j => by
      have hadd := integral_add_compl hD ((cFun_memLp (hA i)).integrable_mul (cFun_memLp (hA j)))
      dsimp only [Pi.mul_apply] at hadd
      have htot : ∫ y, cFun (A i) y * cFun (A j) y = gramC2 A i j := by
        rw [cFun_inner_eq (hA i) (hA j)]; rfl
      dsimp only [gramCQ, Matrix.of_apply]; linarith
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, hsub, mul_sub, Finset.sum_sub_distrib]
    congr 1; exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      congr 1; exact setIntegral_congr_fun hD fun _ _ => mul_comm _ _
  have hx_swap : ∫ p in B₁ ×ˢ B₁, cSqWt p.2 * (xKer T hT A p.1 p.2 * starRingEnd ℂ (chiHat D (p.1 - p.2))).re =
      ∫ p in B₁ ×ˢ B₁, cSqWt p.1 * (xKer T hT A p.1 p.2 * starRingEnd ℂ (chiHat D (p.1 - p.2))).re := by
    have hs := (Measure.measurePreserving_swap (μ := (volume : Measure (EuclideanSpace ℝ (Fin m))))
      (ν := (volume : Measure (EuclideanSpace ℝ (Fin m))))).setIntegral_preimage_emb
      (Homeomorph.prodComm _ _).measurableEmbedding
      (fun p => cSqWt p.1 * (xKer T hT A p.1 p.2 * starRingEnd ℂ (chiHat D (p.1 - p.2))).re) (B₁ ×ˢ B₁)
    have hres : Prod.swap ⁻¹' (B₁ ×ˢ B₁) = B₁ ×ˢ B₁ := by ext ⟨x, y⟩; simp [and_comm]
    rw [hres, ← Measure.volume_eq_prod] at hs
    have hx_sym : ∀ ξ ζ, xKer T hT A ζ ξ = starRingEnd ℂ (xKer T hT A ξ ζ) := fun ξ ζ => by
      unfold xKer; simp only [map_sum, map_mul, Complex.conj_ofReal, starRingEnd_self_apply]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have hqji : q j i = q i j := by have := congrFun (congrFun hq_sym i) j; rwa [Matrix.transpose_apply] at this
      change (q j i : ℂ) * Ahat (A j) ζ * starRingEnd ℂ (Ahat (A i) ξ) =
        (q i j : ℂ) * starRingEnd ℂ (Ahat (A i) ξ) * Ahat (A j) ζ
      rw [hqji]; ring
    rw [← hs]; refine setIntegral_congr_fun (hB_m.prod hB_m) fun p _ => by
      dsimp only [Prod.swap]; congr 1
      rw [hx_sym p.1 p.2, show p.2 - p.1 = -(p.1 - p.2) by abel, hchi_neg,
        show starRingEnd ℂ (xKer T hT A p.1 p.2) * starRingEnd ℂ (starRingEnd ℂ (chiHat D (p.1 - p.2))) =
          starRingEnd ℂ (xKer T hT A p.1 p.2 * starRingEnd ℂ (chiHat D (p.1 - p.2))) by simp, Complex.conj_re]
  have hx_split_BU :
      (∫ p in B₁ ×ˢ B₁, cSqWt p.1 * (xKer T hT A p.1 p.2 * starRingEnd ℂ (chiHat D (p.1 - p.2))).re) +
      (∫ p in B₁ ×ˢ B₁ᶜ, cSqWt p.1 * (xKer T hT A p.1 p.2 * starRingEnd ℂ (chiHat D (p.1 - p.2))).re) =
      ∫ p in B₁ ×ˢ Set.univ, cSqWt p.1 * (xKer T hT A p.1 p.2 * starRingEnd ℂ (chiHat D (p.1 - p.2))).re := by
    have hunion : B₁ ×ˢ B₁ ∪ B₁ ×ˢ B₁ᶜ = B₁ ×ˢ Set.univ := by rw [← Set.prod_union, Set.union_compl_self]
    have hdisj : Disjoint (B₁ ×ˢ B₁) (B₁ ×ˢ B₁ᶜ) :=
      Set.disjoint_left.mpr fun p h1 h2 => h2.2 h1.2
    have hhi1 : IntegrableOn (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) =>
        cSqWt p.1 * (xKer T hT A p.1 p.2 * starRingEnd ℂ (chiHat D (p.1 - p.2))).re) (B₁ ×ˢ B₁) volume :=
      hc_int_B1 _ ((cSqWt_continuous.comp continuous_fst).mul (Complex.continuous_re.comp (hxKer_cont.mul (Complex.continuous_conj.comp ((chiHat_continuous hD hD_fin).comp (continuous_fst.sub continuous_snd))))))
    have hhi2 : IntegrableOn (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) =>
        cSqWt p.1 * (xKer T hT A p.1 p.2 * starRingEnd ℂ (chiHat D (p.1 - p.2))).re) (B₁ ×ˢ B₁ᶜ) volume :=
      IntegrableOn.mono_set (t := B₁ ×ˢ Set.univ) (by
        refine (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hfull_int_r i j).congr
          (Eventually.of_forall fun p => by
            unfold xKer; simp only [Finset.sum_mul, Complex.re_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            rw [show (q i j : ℂ) * Ahat (A i) p.1 * starRingEnd ℂ (Ahat (A j) p.2) * starRingEnd ℂ (chiHat D (p.1 - p.2)) =
              (q i j : ℂ) * (Ahat (A i) p.1 * starRingEnd ℂ (Ahat (A j) p.2) * starRingEnd ℂ (chiHat D (p.1 - p.2))) by ring,
              Complex.re_ofReal_mul]; ring)) (Set.prod_mono le_rfl (Set.subset_univ _))
    have hu := setIntegral_union hdisj (hB_m.prod hB_m.compl) hhi1 hhi2
    rw [hunion] at hu; exact hu.symm
  have hx_all : c_m ^ 2 * ∫ p in B₁ ×ˢ Set.univ, cSqWt p.1 * (xKer T hT A p.1 p.2 * starRingEnd ℂ (chiHat D (p.1 - p.2))).re =
      (q * gramC2 A).trace := by
    have hsum_q : (q * gramC2 A).trace = ∑ i, ∑ j, q i j * gramC2 A i j := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have hsym : gramC2 A j i = gramC2 A i j := by
        unfold gramC2; simp only [Matrix.of_apply]; congr 1
        refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
        dsimp only; congr 1
        rw [show Ahat (A j) ξ * starRingEnd ℂ (Ahat (A i) ξ) =
          starRingEnd ℂ (Ahat (A i) ξ * starRingEnd ℂ (Ahat (A j) ξ)) by simp [mul_comm], Complex.conj_re]
      rw [hsym]
    rw [hsum_q]; simp_rw [← hfull_eq]
    unfold xKer
    rw [show (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) =>
        cSqWt p.1 * ((∑ i, ∑ j, (q i j : ℂ) * Ahat (A i) p.1 * starRingEnd ℂ (Ahat (A j) p.2)) * starRingEnd ℂ (chiHat D (p.1 - p.2))).re) =
      fun p => ∑ i, ∑ j, q i j * (cSqWt p.1 * (Ahat (A i) p.1 * starRingEnd ℂ (Ahat (A j) p.2) * starRingEnd ℂ (chiHat D (p.1 - p.2))).re) by
        ext p; simp only [Finset.sum_mul, Complex.re_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [show (q i j : ℂ) * Ahat (A i) p.1 * starRingEnd ℂ (Ahat (A j) p.2) * starRingEnd ℂ (chiHat D (p.1 - p.2)) =
          (q i j : ℂ) * (Ahat (A i) p.1 * starRingEnd ℂ (Ahat (A j) p.2) * starRingEnd ℂ (chiHat D (p.1 - p.2))) by ring,
          Complex.re_ofReal_mul]; ring]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hfull_int_r i j, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => hfull_int_r i j, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by rw [integral_const_mul]; ring
  have hx_D : c_m ^ 2 * ∫ p in B₁ ×ˢ B₁, cWt p.1 * cWt p.2 * (xKer T hT A p.1 p.2 * starRingEnd ℂ (chiHat D (p.1 - p.2))).re =
      ∑ i, ∑ j, q i j * ∫ y in D, cFun (A i) y * cFun (A j) y := by
    simp_rw [← hD_eq]; unfold xKer
    rw [show (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) =>
        cWt p.1 * cWt p.2 * ((∑ i, ∑ j, (q i j : ℂ) * Ahat (A i) p.1 * starRingEnd ℂ (Ahat (A j) p.2)) * starRingEnd ℂ (chiHat D (p.1 - p.2))).re) =
      fun p => ∑ i, ∑ j, q i j * (cWt p.1 * cWt p.2 * (Ahat (A i) p.1 * starRingEnd ℂ (Ahat (A j) p.2) * starRingEnd ℂ (chiHat D (p.1 - p.2))).re) by
        ext p; simp only [Finset.sum_mul, Complex.re_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [show (q i j : ℂ) * Ahat (A i) p.1 * starRingEnd ℂ (Ahat (A j) p.2) * starRingEnd ℂ (chiHat D (p.1 - p.2)) =
          (q i j : ℂ) * (Ahat (A i) p.1 * starRingEnd ℂ (Ahat (A j) p.2) * starRingEnd ℂ (chiHat D (p.1 - p.2))) by ring,
          Complex.re_ofReal_mul]; ring,
      integral_finsetSum (s := Finset.univ) (f := fun i (p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) =>
        ∑ j, q i j * (cWt p.1 * cWt p.2 * (Ahat (A i) p.1 * starRingEnd ℂ (Ahat (A j) p.2) * starRingEnd ℂ (chiHat D (p.1 - p.2))).re))
        fun i _ => integrable_finsetSum _ fun j _ => hc_int_B1 _ (continuous_const.mul
        (((cWt_continuous.comp continuous_fst).mul (cWt_continuous.comp continuous_snd)).mul
          (Complex.continuous_re.comp ((((Ahat_continuous (hA i)).comp continuous_fst).mul
            (Complex.continuous_conj.comp ((Ahat_continuous (hA j)).comp continuous_snd))).mul
            (Complex.continuous_conj.comp ((chiHat_continuous hD hD_fin).comp (continuous_fst.sub continuous_snd))))))),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum (s := Finset.univ) (f := fun j (p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) =>
        q i j * (cWt p.1 * cWt p.2 * (Ahat (A i) p.1 * starRingEnd ℂ (Ahat (A j) p.2) * starRingEnd ℂ (chiHat D (p.1 - p.2))).re))
        fun j _ => hc_int_B1 _ (continuous_const.mul
        (((cWt_continuous.comp continuous_fst).mul (cWt_continuous.comp continuous_snd)).mul
          (Complex.continuous_re.comp ((((Ahat_continuous (hA i)).comp continuous_fst).mul
            (Complex.continuous_conj.comp ((Ahat_continuous (hA j)).comp continuous_snd))).mul
            (Complex.continuous_conj.comp ((chiHat_continuous hD hD_fin).comp (continuous_fst.sub continuous_snd))))))),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by rw [integral_const_mul]; ring
  have hsq_exp : ∫ p in B₁ ×ˢ B₁, (cWt p.1 - cWt p.2) ^ 2 * (xKer T hT A p.1 p.2 * starRingEnd ℂ (chiHat D (p.1 - p.2))).re =
      2 * (∫ p in B₁ ×ˢ B₁, cSqWt p.1 * (xKer T hT A p.1 p.2 * starRingEnd ℂ (chiHat D (p.1 - p.2))).re) -
      2 * (∫ p in B₁ ×ˢ B₁, cWt p.1 * cWt p.2 * (xKer T hT A p.1 p.2 * starRingEnd ℂ (chiHat D (p.1 - p.2))).re) := by
    have h_i1 := hc_int_B1 _ ((cSqWt_continuous.comp continuous_fst).mul (Complex.continuous_re.comp (hxKer_cont.mul (Complex.continuous_conj.comp ((chiHat_continuous hD hD_fin).comp (continuous_fst.sub continuous_snd))))))
    have h_i2 := hc_int_B1 _ ((cSqWt_continuous.comp continuous_snd).mul (Complex.continuous_re.comp (hxKer_cont.mul (Complex.continuous_conj.comp ((chiHat_continuous hD hD_fin).comp (continuous_fst.sub continuous_snd))))))
    have h_i3 := hc_int_B1 _ (((cWt_continuous.comp continuous_fst).mul (cWt_continuous.comp continuous_snd)).mul (Complex.continuous_re.comp (hxKer_cont.mul (Complex.continuous_conj.comp ((chiHat_continuous hD hD_fin).comp (continuous_fst.sub continuous_snd))))))
    have hs := integral_sub (h_i1.add h_i2) (h_i3.const_mul 2)
    have ha := integral_add h_i1 h_i2
    dsimp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply, Function.comp_apply] at hs ha
    rw [show (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) =>
        (cWt p.1 - cWt p.2) ^ 2 * (xKer T hT A p.1 p.2 * starRingEnd ℂ (chiHat D (p.1 - p.2))).re) =
      fun p => (cSqWt p.1 * (xKer T hT A p.1 p.2 * starRingEnd ℂ (chiHat D (p.1 - p.2))).re +
        cSqWt p.2 * (xKer T hT A p.1 p.2 * starRingEnd ℂ (chiHat D (p.1 - p.2))).re) -
        2 * (cWt p.1 * cWt p.2 * (xKer T hT A p.1 p.2 * starRingEnd ℂ (chiHat D (p.1 - p.2))).re) by
          ext p; rw [← cWt_sq, ← cWt_sq]; ring,
      hs, ha, integral_const_mul]; linarith [hx_swap]
  have h1 := congrArg (fun x => c_m ^ 2 * x) hsq_exp
  have h2 := congrArg (fun x => c_m ^ 2 * x) hx_split_BU
  rw [mul_sub, mul_left_comm (c_m ^ 2) 2, mul_left_comm (c_m ^ 2) 2, hx_D] at h1
  rw [mul_add, hx_all] at h2
  linarith [htr_eq, h1, h2]


private theorem section_mix_pt {m N : ℕ} (hm : 1 ≤ m)
    {D : Set (EuclideanSpace ℝ (Fin m))} (hD : MeasurableSet D) (hD_fin : volume D < ⊤)
    (T : Matrix (Fin N) (Fin N) ℝ) (hT : T.IsHermitian)
    (A : Fin N → EuclideanSpace ℝ (Fin m) → ℝ)
    (hA : ∀ i, Integrable (A i) volume) (hA2 : ∀ i, MemLp (A i) 2 volume)
    (hAS : ∀ i, MemLp (fun ξ => (sWt ξ : ℂ) * Ahat (A i) ξ) 2 volume)
    (hA_L2 : ∀ i, MemLp (Ahat (A i)) 2 volume)
    (hV_int : IntegrableOn (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) =>
      cSqWt p.1 * ‖chiHat D (p.1 - p.2)‖ ^ 2) (Metric.ball 0 1 ×ˢ {ζ | 1 < ‖ζ‖}) volume)
    (hT_int : IntegrableOn (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) =>
      (cWt p.1 ^ 3 / sWt p.2) * ‖chiHat D (p.1 - p.2)‖ ^ 2) (Metric.ball 0 1 ×ˢ (Metric.ball 0 1)ᶜ) volume) :
    let c_m : ℝ := ((2 * Real.pi) ^ m)⁻¹
    let B₁ : Set (EuclideanSpace ℝ (Fin m)) := Metric.ball 0 1
    (c_m ^ 2 * ∫ p in B₁ ×ˢ {ζ | 1 < ‖ζ‖}, kappaC * (cSqWt p.1 * ‖chiHat D (p.1 - p.2)‖ ^ 2)) -
    (c_m ^ 2 * ∫ p in B₁ ×ˢ B₁ᶜ, betaC * ((cWt p.1 ^ 3 / sWt p.2) * ‖chiHat D (p.1 - p.2)‖ ^ 2)) ≤
    kappaC * (c_m ^ 2 * ∫ p in B₁ ×ˢ B₁ᶜ, cSqWt p.1 * ‖chiHat D (p.1 - p.2)‖ ^ 2) +
    (omegaC ^ 2 / betaC) * (c_m ^ 2 * ∫ p in B₁ ×ˢ B₁ᶜ, cWt p.1 * sWt p.2 * ‖xKer T hT A p.1 p.2‖ ^ 2) -
    2 * omegaC * (c_m ^ 2 * ∫ p in B₁ ×ˢ B₁ᶜ, cSqWt p.1 * (xKer T hT A p.1 p.2 * starRingEnd ℂ (chiHat D (p.1 - p.2))).re) := by
  intro c_m B₁
  let q := matQ T hT
  have hc_pos : 0 < c_m := by positivity [Real.pi_pos]
  have hB_m : MeasurableSet B₁ := Metric.isOpen_ball.measurableSet
  have hB_fin : volume B₁ < ⊤ := measure_ball_lt_top
  have hvol_BBc : (volume : Measure (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m))).restrict (B₁ ×ˢ B₁ᶜ) =
      (volume.restrict B₁).prod (volume.restrict B₁ᶜ) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  haveI : Nontrivial (EuclideanSpace ℝ (Fin m)) := by
    haveI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    infer_instance
  have hae_sp : (B₁ ×ˢ B₁ᶜ) =ᵐ[volume] (B₁ ×ˢ {ζ | 1 < ‖ζ‖}) := by
    refine ae_eq_set.mpr ⟨?_, measure_mono_null (fun p hp => False.elim (hp.2 ⟨hp.1.1, by
      have hlt : 1 < ‖p.2‖ := hp.1.2
      simp only [Set.mem_compl_iff, B₁, Metric.mem_ball, dist_zero_right, not_lt]; exact hlt.le⟩)) measure_empty⟩
    have : (B₁ ×ˢ B₁ᶜ) \ (B₁ ×ˢ {ζ | 1 < ‖ζ‖}) ⊆ B₁ ×ˢ Metric.sphere 0 1 := by
      rintro ⟨ξ, ζ⟩ ⟨⟨hξ, hζc⟩, hnot⟩; refine ⟨hξ, ?_⟩
      simp only [Metric.mem_sphere, dist_zero_right]
      simp only [Set.mem_compl_iff, B₁, Metric.mem_ball, dist_zero_right, not_lt] at hζc
      exact le_antisymm (not_lt.mp fun hlt => hnot ⟨hξ, hlt⟩) hζc
    exact measure_mono_null this (by rw [Measure.volume_eq_prod, Measure.prod_prod, Measure.addHaar_sphere volume 0 1, mul_zero])
  have h1 := setIntegral_congr_set hae_sp (f := fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) => kappaC * (cSqWt p.1 * ‖chiHat D (p.1 - p.2)‖ ^ 2))
  have h2 := setIntegral_congr_set hae_sp (f := fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) => betaC * ((cWt p.1 ^ 3 / sWt p.2) * ‖chiHat D (p.1 - p.2)‖ ^ 2))
  have h3 := setIntegral_congr_set hae_sp (f := fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) => cWt p.1 * sWt p.2 * ‖xKer T hT A p.1 p.2‖ ^ 2)
  have h4 := setIntegral_congr_set hae_sp (f := fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) => cSqWt p.1 * (xKer T hT A p.1 p.2 * starRingEnd ℂ (chiHat D (p.1 - p.2))).re)
  have hpt_ae : ∀ p ∈ B₁ ×ˢ {ζ | 1 < ‖ζ‖},
      kappaC * (cSqWt p.1 * ‖chiHat D (p.1 - p.2)‖ ^ 2) - betaC * ((cWt p.1 ^ 3 / sWt p.2) * ‖chiHat D (p.1 - p.2)‖ ^ 2) ≤
      kappaC * (cSqWt p.1 * ‖chiHat D (p.1 - p.2)‖ ^ 2) + (omegaC ^ 2 / betaC) * (cWt p.1 * sWt p.2 * ‖xKer T hT A p.1 p.2‖ ^ 2) -
      2 * omegaC * (cSqWt p.1 * (xKer T hT A p.1 p.2 * starRingEnd ℂ (chiHat D (p.1 - p.2))).re) := fun p ⟨_, hζ⟩ => by
    have hh : 0 < sWt p.2 := by
      unfold sWt; have hgt : 1 < ‖p.2‖ := hζ
      exact Real.sqrt_pos.mpr (lt_of_lt_of_le (by nlinarith) (le_max_left _ _))
    have ha : 0 ≤ cWt p.1 := cWt_nonneg p.1
    have h := section_mixed_pointwise_ge ha hh ((Real.sqrt (cWt p.1) : ℂ) * xKer T hT A p.1 p.2) (starRingEnd ℂ (chiHat D (p.1 - p.2)))
    have ha3 : cWt p.1 ^ ((3 : ℝ) / 2) * Real.sqrt (cWt p.1) = cSqWt p.1 := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add_of_nonneg ha (by norm_num) (by norm_num),
        show (3 : ℝ) / 2 + 1 / 2 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, cWt_sq]
    rw [RCLike.norm_conj, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt ha, cWt_sq] at h
    have hre : (((Real.sqrt (cWt p.1) : ℂ) * xKer T hT A p.1 p.2) * starRingEnd ℂ (chiHat D (p.1 - p.2))).re =
        Real.sqrt (cWt p.1) * (xKer T hT A p.1 p.2 * starRingEnd ℂ (chiHat D (p.1 - p.2))).re := by
      rw [mul_assoc, Complex.re_ofReal_mul]
    rw [hre, show 2 * omegaC * cWt p.1 ^ ((3 : ℝ) / 2) * (Real.sqrt (cWt p.1) * (xKer T hT A p.1 p.2 * starRingEnd ℂ (chiHat D (p.1 - p.2))).re) =
      2 * omegaC * (cWt p.1 ^ ((3 : ℝ) / 2) * Real.sqrt (cWt p.1)) * (xKer T hT A p.1 p.2 * starRingEnd ℂ (chiHat D (p.1 - p.2))).re by ring, ha3] at h
    have hrew : omegaC ^ 2 / betaC * sWt p.2 * (cWt p.1 * ‖xKer T hT A p.1 p.2‖ ^ 2) =
        omegaC ^ 2 / betaC * (cWt p.1 * sWt p.2 * ‖xKer T hT A p.1 p.2‖ ^ 2) := by ring
    have hrew1 : kappaC * cSqWt p.1 * ‖chiHat D (p.1 - p.2)‖ ^ 2 =
        kappaC * (cSqWt p.1 * ‖chiHat D (p.1 - p.2)‖ ^ 2) := by ring
    have hrew2 : 2 * omegaC * cSqWt p.1 * (xKer T hT A p.1 p.2 * starRingEnd ℂ (chiHat D (p.1 - p.2))).re =
        2 * omegaC * (cSqWt p.1 * (xKer T hT A p.1 p.2 * starRingEnd ℂ (chiHat D (p.1 - p.2))).re) := by ring
    have hrew3 : (kappaC * cSqWt p.1 - betaC * cWt p.1 ^ 3 / sWt p.2) * ‖chiHat D (p.1 - p.2)‖ ^ 2 =
        kappaC * (cSqWt p.1 * ‖chiHat D (p.1 - p.2)‖ ^ 2) - betaC * ((cWt p.1 ^ 3 / sWt p.2) * ‖chiHat D (p.1 - p.2)‖ ^ 2) := by ring
    linarith [h, hrew, hrew1, hrew2, hrew3]
  have hlo_int : IntegrableOn (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) =>
      kappaC * (cSqWt p.1 * ‖chiHat D (p.1 - p.2)‖ ^ 2) - betaC * ((cWt p.1 ^ 3 / sWt p.2) * ‖chiHat D (p.1 - p.2)‖ ^ 2))
      (B₁ ×ˢ {ζ | 1 < ‖ζ‖}) volume := (hV_int.const_mul kappaC).sub ((hT_int.congr_set_ae hae_sp.symm).const_mul betaC)
  have hterm2_c : IntegrableOn (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) =>
      (omegaC ^ 2 / betaC) * (cWt p.1 * sWt p.2 * ‖xKer T hT A p.1 p.2‖ ^ 2)) (B₁ ×ˢ B₁ᶜ) volume := by
    have hC_i : ∀ i k, IntegrableOn (fun ξ => (cWt ξ : ℂ) * (Ahat (A i) ξ * starRingEnd ℂ (Ahat (A k) ξ))) B₁ volume :=
      fun i k => ((Complex.continuous_ofReal.comp cWt_continuous).mul
        ((Ahat_continuous (hA i)).mul (Complex.continuous_conj.comp (Ahat_continuous (hA k))))).continuousOn.integrableOn_compact
        (isCompact_closedBall 0 1) |>.mono_set Metric.ball_subset_closedBall
    have hS_i : ∀ j l, IntegrableOn (fun ζ => (sWt ζ : ℂ) * (starRingEnd ℂ (Ahat (A j) ζ) * Ahat (A l) ζ)) B₁ᶜ volume :=
      fun j l => (((memLp_conj (hAS j)).integrable_mul (hA_L2 l)).congr (Eventually.of_forall fun ζ => by
        simp [map_mul, Complex.conj_ofReal, mul_assoc])).integrableOn
    have hsum_c : IntegrableOn (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) =>
        ∑ i, ∑ j, ∑ k, ∑ l, ((q i j * q k l : ℝ) : ℂ) *
          (((cWt p.1 : ℂ) * (Ahat (A i) p.1 * starRingEnd ℂ (Ahat (A k) p.1))) *
           ((sWt p.2 : ℂ) * (starRingEnd ℂ (Ahat (A j) p.2) * Ahat (A l) p.2)))) (B₁ ×ˢ B₁ᶜ) volume := by
      change Integrable _ ((volume : Measure _).restrict (B₁ ×ˢ B₁ᶜ)); rw [hvol_BBc]
      exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
        integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ =>
          ((hC_i i k).mul_prod (hS_i j l)).const_mul _
    refine ((Complex.reCLM.integrable_comp hsum_c).congr (Eventually.of_forall fun p => by
      dsimp only [Complex.reCLM_apply]
      have : ((cWt p.1 * sWt p.2 * ‖xKer T hT A p.1 p.2‖ ^ 2 : ℝ) : ℂ) =
          ∑ i, ∑ j, ∑ k, ∑ l, ((q i j * q k l : ℝ) : ℂ) *
            (((cWt p.1 : ℂ) * (Ahat (A i) p.1 * starRingEnd ℂ (Ahat (A k) p.1))) *
             ((sWt p.2 : ℂ) * (starRingEnd ℂ (Ahat (A j) p.2) * Ahat (A l) p.2))) := by
        have hnorm : ((‖xKer T hT A p.1 p.2‖ ^ 2 : ℝ) : ℂ) = xKer T hT A p.1 p.2 * starRingEnd ℂ (xKer T hT A p.1 p.2) := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
        rw [Complex.ofReal_mul, Complex.ofReal_mul, hnorm]
        unfold xKer; simp only [map_sum, map_mul, Complex.conj_ofReal, starRingEnd_self_apply, Finset.sum_mul, Finset.mul_sum]
        have hswap4 : ∀ g : Fin N → Fin N → Fin N → Fin N → ℂ,
            ∑ i, ∑ j, ∑ k, ∑ l, g i j k l = ∑ k, ∑ l, ∑ i, ∑ j, g i j k l := fun g => by
          calc ∑ i, ∑ j, ∑ k, ∑ l, g i j k l
              = ∑ i, ∑ k, ∑ j, ∑ l, g i j k l := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ k, ∑ i, ∑ j, ∑ l, g i j k l := Finset.sum_comm
            _ = ∑ k, ∑ i, ∑ l, ∑ j, g i j k l := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ k, ∑ l, ∑ i, ∑ j, g i j k l := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        rw [hswap4]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
          Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by
            dsimp only [q]; push_cast; ring
      rw [← this, Complex.ofReal_re])).const_mul (omegaC ^ 2 / betaC)
  have hterm3_c : IntegrableOn (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) =>
      2 * omegaC * (cSqWt p.1 * (xKer T hT A p.1 p.2 * starRingEnd ℂ (chiHat D (p.1 - p.2))).re)) (B₁ ×ˢ B₁ᶜ) volume := by
    have hfull_x : IntegrableOn (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) =>
        cSqWt p.1 * (xKer T hT A p.1 p.2 * starRingEnd ℂ (chiHat D (p.1 - p.2))).re) (B₁ ×ˢ Set.univ) volume := by
      have hchi_L2_fn : ∀ ξ : EuclideanSpace ℝ (Fin m), MemLp (fun ζ => chiHat D (ξ - ζ)) 2 volume := fun ξ => by
        have htr : MeasurePreserving (fun ζ : EuclideanSpace ℝ (Fin m) => ξ - ζ) volume volume := by
          simpa [Function.comp_def, sub_eq_add_neg] using
            (measurePreserving_add_left (volume : Measure (EuclideanSpace ℝ (Fin m))) ξ).comp
              (Measure.measurePreserving_neg volume)
        exact ((memLp_two_iff_integrable_sq_norm (chiHat_continuous hD hD_fin).aestronglyMeasurable).mpr
          (chiHat_norm_sq_integrable hD hD_fin)).comp_measurePreserving htr
      have hvol_BU : (volume : Measure (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m))).restrict (B₁ ×ˢ Set.univ) =
          (volume.restrict B₁).prod (volume.restrict Set.univ) := by
        rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
      change Integrable _ ((volume : Measure _).restrict (B₁ ×ˢ Set.univ)); rw [hvol_BU]
      have hsum_ij : Integrable (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) =>
          ∑ i, ∑ j, q i j * (cSqWt p.1 * (Ahat (A i) p.1 * starRingEnd ℂ (Ahat (A j) p.2) * starRingEnd ℂ (chiHat D (p.1 - p.2))).re))
          ((volume.restrict B₁).prod (volume.restrict Set.univ)) := by
        refine integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ?_
        have hmeas : AEStronglyMeasurable (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) =>
            (cSqWt p.1 : ℂ) * (Ahat (A i) p.1 * (starRingEnd ℂ (Ahat (A j) p.2) * starRingEnd ℂ (chiHat D (p.1 - p.2)))))
            ((volume.restrict B₁).prod (volume.restrict Set.univ)) :=
          (((Complex.continuous_ofReal.comp cSqWt_continuous).comp continuous_fst).mul
            (((Ahat_continuous (hA i)).comp continuous_fst).mul
              ((Complex.continuous_conj.comp ((Ahat_continuous (hA j)).comp continuous_snd)).mul
                (Complex.continuous_conj.comp ((chiHat_continuous hD hD_fin).comp (continuous_fst.sub continuous_snd)))))).aestronglyMeasurable
        have hci : Integrable (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) =>
            (cSqWt p.1 : ℂ) * (Ahat (A i) p.1 * (starRingEnd ℂ (Ahat (A j) p.2) * starRingEnd ℂ (chiHat D (p.1 - p.2)))))
            ((volume.restrict B₁).prod (volume.restrict Set.univ)) :=
          integrable_prod_iff hmeas |>.mpr
            ⟨Eventually.of_forall fun ξ =>
              ((((memLp_conj (Ahat_memLp (hA j) (hA2 j))).integrable_mul (memLp_conj (hchi_L2_fn ξ))).const_mul ((cSqWt ξ : ℂ) * Ahat (A i) ξ)).congr
                (Eventually.of_forall fun ζ => by dsimp only [Pi.mul_apply]; ring)).integrableOn,
             (integrableOn_const (hs := hB_fin.ne) (C := (∫ z, ‖A i z‖) * (Real.sqrt (∫ ζ, ‖Ahat (A j) ζ‖ ^ 2) * Real.sqrt ((volume D).toReal / c_m))) (hC := eNorm_ne_top)).mono'
              (StronglyMeasurable.integral_prod_right (ν := volume.restrict Set.univ)
                (f := fun ξ ζ => ‖(cSqWt ξ : ℂ) * (Ahat (A i) ξ * (starRingEnd ℂ (Ahat (A j) ζ) * starRingEnd ℂ (chiHat D (ξ - ζ))))‖)
                (((Complex.continuous_ofReal.comp cSqWt_continuous).comp continuous_fst).mul
                  (((Ahat_continuous (hA i)).comp continuous_fst).mul
                    ((Complex.continuous_conj.comp ((Ahat_continuous (hA j)).comp continuous_snd)).mul
                      (Complex.continuous_conj.comp ((chiHat_continuous hD hD_fin).comp (continuous_fst.sub continuous_snd)))))).norm.stronglyMeasurable).aestronglyMeasurable
              (Eventually.of_forall fun ξ => by
                rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _), Measure.restrict_univ]
                have hrew : ∫ ζ, ‖(cSqWt ξ : ℂ) * (Ahat (A i) ξ * (starRingEnd ℂ (Ahat (A j) ζ) * starRingEnd ℂ (chiHat D (ξ - ζ))))‖ =
                    cSqWt ξ * ‖Ahat (A i) ξ‖ * ∫ ζ, ‖Ahat (A j) ζ‖ * ‖chiHat D (ξ - ζ)‖ := by
                  rw [← integral_const_mul]; refine integral_congr_ae (Eventually.of_forall fun ζ => by
                    simp [norm_mul, Complex.norm_real, Real.norm_of_nonneg (cSqWt_nonneg _), RCLike.norm_conj]; ring)
                have hhol := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg
                  (μ := volume) (f := fun ζ => ‖Ahat (A j) ζ‖) (g := fun ζ => ‖chiHat D (ξ - ζ)‖)
                  Real.HolderConjugate.two_two
                  (Eventually.of_forall fun _ => norm_nonneg _) (Eventually.of_forall fun _ => norm_nonneg _)
                  (by simpa only [ENNReal.ofReal_ofNat] using (Ahat_memLp (hA j) (hA2 j)).norm)
                  (by simpa only [ENNReal.ofReal_ofNat] using (hchi_L2_fn ξ).norm)
                simp only [Real.rpow_two] at hhol
                rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
                  show ∫ ζ, ‖chiHat D (ξ - ζ)‖ ^ 2 = (volume D).toReal / c_m by
                    rw [← chiHat_norm_sq_integral_eq hD hD_fin ξ]; dsimp only [c_m]; field_simp [Real.pi_pos.ne']] at hhol
                rw [hrew]
                have hAi_nn : 0 ≤ ∫ z, ‖A i z‖ := integral_nonneg fun z => norm_nonneg (A i z)
                exact (mul_le_mul (mul_le_mul (by rw [← cWt_sq]; exact pow_le_one₀ (cWt_nonneg _) (cWt_le_one _))
                  (Ahat_norm_le (hA i) ξ) (norm_nonneg _) zero_le_one) hhol
                  (integral_nonneg fun _ => by positivity) (mul_nonneg zero_le_one hAi_nn)).trans_eq (by ring))⟩
        exact ((Complex.reCLM.integrable_comp hci).congr (Eventually.of_forall fun p => by
          dsimp only [Complex.reCLM_apply]; rw [Complex.re_ofReal_mul]; ring)).const_mul (q i j)
      exact hsum_ij.congr (Eventually.of_forall fun p => by
        unfold xKer; simp only [Finset.sum_mul, Complex.re_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [show (q i j : ℂ) * Ahat (A i) p.1 * starRingEnd ℂ (Ahat (A j) p.2) * starRingEnd ℂ (chiHat D (p.1 - p.2)) =
          (q i j : ℂ) * (Ahat (A i) p.1 * starRingEnd ℂ (Ahat (A j) p.2) * starRingEnd ℂ (chiHat D (p.1 - p.2))) by ring,
          Complex.re_ofReal_mul]; ring)
    exact (hfull_x.mono_set (Set.prod_mono le_rfl (Set.subset_univ _))).const_mul (2 * omegaC)
  have hhi_int : IntegrableOn (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) =>
      kappaC * (cSqWt p.1 * ‖chiHat D (p.1 - p.2)‖ ^ 2) + (omegaC ^ 2 / betaC) * (cWt p.1 * sWt p.2 * ‖xKer T hT A p.1 p.2‖ ^ 2) -
      2 * omegaC * (cSqWt p.1 * (xKer T hT A p.1 p.2 * starRingEnd ℂ (chiHat D (p.1 - p.2))).re))
      (B₁ ×ˢ {ζ | 1 < ‖ζ‖}) volume :=
    ((hV_int.const_mul kappaC).add (hterm2_c.congr_set_ae hae_sp.symm)).sub (hterm3_c.congr_set_ae hae_sp.symm)
  have hle := setIntegral_mono_on hlo_int hhi_int (hB_m.prod (isOpen_lt continuous_const continuous_norm).measurableSet) hpt_ae
  have hlo_eq : ∫ p in B₁ ×ˢ {ζ | 1 < ‖ζ‖}, (kappaC * (cSqWt p.1 * ‖chiHat D (p.1 - p.2)‖ ^ 2) - betaC * ((cWt p.1 ^ 3 / sWt p.2) * ‖chiHat D (p.1 - p.2)‖ ^ 2)) =
      (∫ p in B₁ ×ˢ {ζ | 1 < ‖ζ‖}, kappaC * (cSqWt p.1 * ‖chiHat D (p.1 - p.2)‖ ^ 2)) -
      ∫ p in B₁ ×ˢ B₁ᶜ, betaC * ((cWt p.1 ^ 3 / sWt p.2) * ‖chiHat D (p.1 - p.2)‖ ^ 2) := by
    have hs := integral_sub (hV_int.const_mul kappaC) ((hT_int.congr_set_ae hae_sp.symm).const_mul betaC)
    rw [hs, h2]
  have hhi_eq : ∫ p in B₁ ×ˢ {ζ | 1 < ‖ζ‖},
      (kappaC * (cSqWt p.1 * ‖chiHat D (p.1 - p.2)‖ ^ 2) + (omegaC ^ 2 / betaC) * (cWt p.1 * sWt p.2 * ‖xKer T hT A p.1 p.2‖ ^ 2) -
       2 * omegaC * (cSqWt p.1 * (xKer T hT A p.1 p.2 * starRingEnd ℂ (chiHat D (p.1 - p.2))).re)) =
      kappaC * (∫ p in B₁ ×ˢ B₁ᶜ, cSqWt p.1 * ‖chiHat D (p.1 - p.2)‖ ^ 2) +
      (omegaC ^ 2 / betaC) * (∫ p in B₁ ×ˢ B₁ᶜ, cWt p.1 * sWt p.2 * ‖xKer T hT A p.1 p.2‖ ^ 2) -
      2 * omegaC * (∫ p in B₁ ×ˢ B₁ᶜ, cSqWt p.1 * (xKer T hT A p.1 p.2 * starRingEnd ℂ (chiHat D (p.1 - p.2))).re) := by
    rw [setIntegral_congr_set hae_sp.symm]
    have hV_c := hV_int.congr_set_ae hae_sp
    have hsub := integral_sub ((hV_c.const_mul kappaC).add hterm2_c) hterm3_c
    have hadd := integral_add (hV_c.const_mul kappaC) hterm2_c
    dsimp only [Pi.sub_apply, Pi.add_apply] at hsub hadd
    rw [hsub, hadd, integral_const_mul, integral_const_mul, integral_const_mul]
  rw [hlo_eq, hhi_eq] at hle
  linarith [mul_le_mul_of_nonneg_left hle (sq_nonneg c_m)]

private theorem section_GF_quad_facts {m N : ℕ} {ι : Type*} [DecidableEq ι]
    {D : Set (EuclideanSpace ℝ (Fin m))} (hD : MeasurableSet D) (hD_fin : volume D < ⊤)
    (T : Matrix (Fin N) (Fin N) ℝ) (hT : T.IsHermitian)
    (A : Fin N → EuclideanSpace ℝ (Fin m) → ℝ)
    (hA : ∀ i, Integrable (A i) volume)
    (e : ι → Lp ℝ 2 (volume.restrict D)) (μ : ι → ℝ)
    (hμ_bd : ∀ α, 0 < μ α ∧ μ α ≤ 1)
    (F : Finset ι)
    (hbHat_orth : ∀ α β : ι,
      ((2 * Real.pi) ^ m)⁻¹ * ∫ ξ in Metric.ball (0 : EuclideanSpace ℝ (Fin m)) 1,
        (((Real.sqrt (μ α))⁻¹ : ℂ) * Ahat (D.indicator (e α)) ξ) *
        starRingEnd ℂ (((Real.sqrt (μ β))⁻¹ : ℂ) * Ahat (D.indicator (e β)) ξ) =
      if α = β then 1 else 0)
    (hvVec_fourier : ∀ α i,
      (((Real.sqrt (μ α))⁻¹ * ∫ y in D, e α y * cFun (A i) y : ℝ) : ℂ) =
      ((((2 * Real.pi) ^ m)⁻¹ : ℝ) : ℂ) * ∫ ξ in Metric.ball (0 : EuclideanSpace ℝ (Fin m)) 1,
        (cWt ξ : ℂ) * (Ahat (A i) ξ * starRingEnd ℂ (((Real.sqrt (μ α))⁻¹ : ℂ) * Ahat (D.indicator (e α)) ξ))) :
    let c_m : ℝ := ((2 * Real.pi) ^ m)⁻¹
    let B₁ : Set (EuclideanSpace ℝ (Fin m)) := Metric.ball 0 1
    let q := matQ T hT
    let bHat : ι → EuclideanSpace ℝ (Fin m) → ℂ := fun α ξ => ((Real.sqrt (μ α))⁻¹ : ℂ) * Ahat (D.indicator (e α)) ξ
    let vVec : ι → Fin N → ℝ := fun α i => (Real.sqrt (μ α))⁻¹ * ∫ y in D, e α y * cFun (A i) y
    let GF : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℂ :=
      fun ξ ζ => ∑ α ∈ F, (gFun (μ α) : ℂ) * bHat α ξ * starRingEnd ℂ (bHat α ζ)
    let H0D1 : ℝ := c_m ^ 2 * ∫ p in B₁ ×ˢ B₁, cWt p.1 * cWt p.2 * (chiHat D (p.1 - p.2) * starRingEnd ℂ (GF p.1 p.2)).re
    let xGF : ℝ := c_m ^ 2 * ∫ p in B₁ ×ˢ B₁, cWt p.1 * cWt p.2 * (xKer T hT A p.1 p.2 * starRingEnd ℂ (GF p.1 p.2)).re
    let vGF : ℝ := c_m ^ 2 * ∫ p in B₁ ×ˢ B₁, cWt p.1 * cWt p.2 * (vKer T hT A D p.1 p.2 * starRingEnd ℂ (GF p.1 p.2)).re
    let GFsq : ℝ := c_m ^ 2 * ∫ p in B₁ ×ˢ B₁, cWt p.1 * cWt p.2 * ‖GF p.1 p.2‖ ^ 2
    (0 ≤ H0D1) ∧
    (xGF = ∑ α ∈ F, gFun (μ α) * (vVec α ⬝ᵥ q.mulVec (vVec α))) ∧
    (vGF = (∑ α ∈ F, gFun (μ α) * (vVec α ⬝ᵥ (q * q).mulVec (vVec α))) - H0D1 / 2) ∧
    (GFsq ≤ ∑ α ∈ F, gFun (μ α) ^ 2 * (c_m * ∫ ξ in B₁, cSqWt ξ * ‖bHat α ξ‖ ^ 2)) := by
  intro c_m B₁ q bHat vVec GF H0D1 xGF vGF GFsq
  let μD : Measure (EuclideanSpace ℝ (Fin m)) := volume.restrict D
  haveI : IsFiniteMeasure μD := ⟨by simp [μD, hD_fin]⟩
  have hB_m : MeasurableSet B₁ := Metric.isOpen_ball.measurableSet
  have hB_fin : volume B₁ < ⊤ := measure_ball_lt_top
  have hvol_BB : (volume : Measure (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m))).restrict (B₁ ×ˢ B₁) =
      (volume.restrict B₁).prod (volume.restrict B₁) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  have hc_int_B1 : ∀ (f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) → ℝ), Continuous f →
      IntegrableOn f (B₁ ×ˢ B₁) volume := fun f hf =>
    (hf.continuousOn.integrableOn_compact ((isCompact_closedBall 0 1).prod (isCompact_closedBall 0 1))).mono_set
      (Set.prod_mono Metric.ball_subset_closedBall Metric.ball_subset_closedBall)
  have hGF_cont : Continuous (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) => GF p.1 p.2) :=
    continuous_finsetSum _ fun α _ =>
      (continuous_const.mul ((Ahat_continuous (integrable_indicator_of_lp hD hD_fin (e α))).comp continuous_fst |>.const_mul _)).mul
        (Complex.continuous_conj.comp ((Ahat_continuous (integrable_indicator_of_lp hD hD_fin (e α))).comp continuous_snd |>.const_mul _))
  have hGF_sym : ∀ ξ ζ, GF ζ ξ = starRingEnd ℂ (GF ξ ζ) := fun ξ ζ => by
    dsimp only [GF]; simp only [map_sum, map_mul, Complex.conj_ofReal, starRingEnd_self_apply]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hH0D1_nn : 0 ≤ H0D1 := by
    dsimp only [H0D1, GF]
    rw [show (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) =>
        cWt p.1 * cWt p.2 * (chiHat D (p.1 - p.2) * starRingEnd ℂ (∑ α ∈ F, (gFun (μ α) : ℂ) * bHat α p.1 * starRingEnd ℂ (bHat α p.2))).re) =
      fun p => ∑ α ∈ F, gFun (μ α) * (cWt p.1 * cWt p.2 * (chiHat D (p.1 - p.2) * (starRingEnd ℂ (bHat α p.1) * bHat α p.2)).re) by
        ext p; simp only [map_sum, map_mul, Complex.conj_ofReal, starRingEnd_self_apply, Finset.mul_sum, Complex.re_sum]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [show chiHat D (p.1 - p.2) * ((gFun (μ α) : ℂ) * starRingEnd ℂ (bHat α p.1) * bHat α p.2) =
          (gFun (μ α) : ℂ) * (chiHat D (p.1 - p.2) * (starRingEnd ℂ (bHat α p.1) * bHat α p.2)) by ring,
          Complex.re_ofReal_mul]; ring,
      integral_finsetSum _ fun α _ => hc_int_B1 _ (by
        have hbc := (Ahat_continuous (integrable_indicator_of_lp hD hD_fin (e α))).const_mul ((Real.sqrt (μ α))⁻¹ : ℂ)
        exact continuous_const.mul (((cWt_continuous.comp continuous_fst).mul (cWt_continuous.comp continuous_snd)).mul
          (Complex.continuous_re.comp (((chiHat_continuous hD hD_fin).comp (continuous_fst.sub continuous_snd)).mul
            ((Complex.continuous_conj.comp (hbc.comp continuous_fst)).mul (hbc.comp continuous_snd)))))),
      Finset.mul_sum]
    refine Finset.sum_nonneg fun α _ => ?_
    rw [integral_const_mul]
    refine mul_nonneg (sq_nonneg _) (mul_nonneg (gFun_nonneg (hμ_bd α).1.le (hμ_bd α).2) ?_)
    -- `∬_{B₁²} cWt ξ cWt ζ Re(chiHat D (ξ - ζ) conj(bHat α ξ) bHat α ζ) = ∫_D (cFun_bHat α y)² ≥ 0`!
    have hci : IntegrableOn (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) =>
        (cWt p.1 * cWt p.2 : ℂ) * (chiHat D (p.1 - p.2) * (starRingEnd ℂ (bHat α p.1) * bHat α p.2))) (B₁ ×ˢ B₁) volume := by
      have hbc := (Ahat_continuous (integrable_indicator_of_lp hD hD_fin (e α))).const_mul ((Real.sqrt (μ α))⁻¹ : ℂ)
      exact ((((Complex.continuous_ofReal.comp cWt_continuous).comp continuous_fst).mul
        ((Complex.continuous_ofReal.comp cWt_continuous).comp continuous_snd)).mul
        (((chiHat_continuous hD hD_fin).comp (continuous_fst.sub continuous_snd)).mul
          ((Complex.continuous_conj.comp (hbc.comp continuous_fst)).mul (hbc.comp continuous_snd)))).continuousOn.integrableOn_compact
        ((isCompact_closedBall 0 1).prod (isCompact_closedBall 0 1)) |>.mono_set
        (Set.prod_mono Metric.ball_subset_closedBall Metric.ball_subset_closedBall)
    have hrew : ∫ p in B₁ ×ˢ B₁, cWt p.1 * cWt p.2 * (chiHat D (p.1 - p.2) * (starRingEnd ℂ (bHat α p.1) * bHat α p.2)).re =
        (∫ y in D, ‖∫ ξ in B₁, Complex.exp (Complex.I * (inner ℝ ξ y : ℂ)) * ((cWt ξ : ℂ) * bHat α ξ)‖ ^ 2) := by
      have h1 : ∫ p in B₁ ×ˢ B₁, cWt p.1 * cWt p.2 * (chiHat D (p.1 - p.2) * (starRingEnd ℂ (bHat α p.1) * bHat α p.2)).re =
          (∫ p in B₁ ×ˢ B₁, (cWt p.1 * cWt p.2 : ℂ) * (chiHat D (p.1 - p.2) * (starRingEnd ℂ (bHat α p.1) * bHat α p.2))).re := by
        rw [show (∫ p in B₁ ×ˢ B₁, (cWt p.1 * cWt p.2 : ℂ) * (chiHat D (p.1 - p.2) * (starRingEnd ℂ (bHat α p.1) * bHat α p.2))).re =
            ∫ p in B₁ ×ˢ B₁, ((cWt p.1 * cWt p.2 : ℂ) * (chiHat D (p.1 - p.2) * (starRingEnd ℂ (bHat α p.1) * bHat α p.2))).re from
          (Complex.reCLM.integral_comp_comm hci).symm]
        refine setIntegral_congr_fun (hB_m.prod hB_m) fun p _ => by
          rw [show (cWt p.1 * cWt p.2 : ℂ) = ((cWt p.1 * cWt p.2 : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul]
      rw [h1]
      have hswap : ∫ p in B₁ ×ˢ B₁, (cWt p.1 * cWt p.2 : ℂ) * (chiHat D (p.1 - p.2) * (starRingEnd ℂ (bHat α p.1) * bHat α p.2)) =
          ∫ y in D, (∫ ξ in B₁, Complex.exp (-Complex.I * (inner ℝ ξ y : ℂ)) * ((cWt ξ : ℂ) * starRingEnd ℂ (bHat α ξ))) *
            (∫ ζ in B₁, Complex.exp (Complex.I * (inner ℝ ζ y : ℂ)) * ((cWt ζ : ℂ) * bHat α ζ)) := by
        have hbc := (Ahat_continuous (integrable_indicator_of_lp hD hD_fin (e α))).const_mul ((Real.sqrt (μ α))⁻¹ : ℂ)
        have hbd := Ahat_norm_le (integrable_indicator_of_lp hD hD_fin (e α))
        set Mb : ℝ := (Real.sqrt (μ α))⁻¹ * ∫ z, ‖D.indicator (e α) z‖
        have htrip : Integrable (fun q : (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) × EuclideanSpace ℝ (Fin m) =>
            Complex.exp (-Complex.I * (inner ℝ (q.1.1 - q.1.2) q.2 : ℂ)) *
              ((cWt q.1.1 : ℂ) * starRingEnd ℂ (bHat α q.1.1)) *
              ((cWt q.1.2 : ℂ) * bHat α q.1.2))
            (((volume.restrict B₁).prod (volume.restrict B₁)).prod μD) := by
          haveI : IsFiniteMeasure (volume.restrict B₁) := ⟨by simp [hB_fin]⟩
          have hcont : Continuous (fun q : (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) × EuclideanSpace ℝ (Fin m) =>
              Complex.exp (-Complex.I * (inner ℝ (q.1.1 - q.1.2) q.2 : ℂ)) *
                ((cWt q.1.1 : ℂ) * starRingEnd ℂ (bHat α q.1.1)) *
                ((cWt q.1.2 : ℂ) * bHat α q.1.2)) :=
            ((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
              (((continuous_fst.comp continuous_fst).sub (continuous_snd.comp continuous_fst)).inner continuous_snd)))).mul
              (((Complex.continuous_ofReal.comp cWt_continuous).comp (continuous_fst.comp continuous_fst)).mul
                (Complex.continuous_conj.comp (hbc.comp (continuous_fst.comp continuous_fst))))).mul
              (((Complex.continuous_ofReal.comp cWt_continuous).comp (continuous_snd.comp continuous_fst)).mul
                (hbc.comp (continuous_snd.comp continuous_fst)))
          exact (integrable_const (μ := ((volume.restrict B₁).prod (volume.restrict B₁)).prod μD) (Mb ^ 2 * 1)).mono'
            hcont.aestronglyMeasurable
            (Eventually.of_forall fun q => by
              rw [norm_mul, norm_mul,
                show -Complex.I * (inner ℝ (q.1.1 - q.1.2) q.2 : ℂ) = ((-inner ℝ (q.1.1 - q.1.2) q.2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
                Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul, norm_mul,
                Complex.norm_real, Real.norm_of_nonneg (cWt_nonneg _), Complex.norm_real, Real.norm_of_nonneg (cWt_nonneg _),
                RCLike.norm_conj, mul_one]
              have h1' : cWt q.1.1 * ‖bHat α q.1.1‖ ≤ Mb :=
                (mul_le_of_le_one_left (norm_nonneg _) (cWt_le_one _)).trans (by
                  dsimp only [bHat, Mb]; rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
                  exact mul_le_mul_of_nonneg_left (hbd _) (inv_nonneg.mpr (Real.sqrt_nonneg _)))
              have h2' : cWt q.1.2 * ‖bHat α q.1.2‖ ≤ Mb :=
                (mul_le_of_le_one_left (norm_nonneg _) (cWt_le_one _)).trans (by
                  dsimp only [bHat, Mb]; rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
                  exact mul_le_mul_of_nonneg_left (hbd _) (inv_nonneg.mpr (Real.sqrt_nonneg _)))
              have hMb_nn : 0 ≤ Mb := mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (integral_nonneg fun z => norm_nonneg (D.indicator (e α) z))
              rw [sq]; exact mul_le_mul h1' h2' (mul_nonneg (cWt_nonneg _) (norm_nonneg _)) hMb_nn)
        have hsw := MeasureTheory.integral_integral_swap (μ := (volume.restrict B₁).prod (volume.restrict B₁)) (ν := μD)
          (f := fun p y => Complex.exp (-Complex.I * (inner ℝ (p.1 - p.2) y : ℂ)) *
            ((cWt p.1 : ℂ) * starRingEnd ℂ (bHat α p.1)) * ((cWt p.2 : ℂ) * bHat α p.2)) htrip
        rw [show (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) =>
            (cWt p.1 : ℂ) * (cWt p.2 : ℂ) * (chiHat D (p.1 - p.2) * (starRingEnd ℂ (bHat α p.1) * bHat α p.2))) = _ from rfl]
        have hl : ∫ p in B₁ ×ˢ B₁, (cWt p.1 * cWt p.2 : ℂ) * (chiHat D (p.1 - p.2) * (starRingEnd ℂ (bHat α p.1) * bHat α p.2)) =
            ∫ p, ∫ y, Complex.exp (-Complex.I * (inner ℝ (p.1 - p.2) y : ℂ)) *
              ((cWt p.1 : ℂ) * starRingEnd ℂ (bHat α p.1)) * ((cWt p.2 : ℂ) * bHat α p.2)
              ∂μD ∂((volume.restrict B₁).prod (volume.restrict B₁)) := by
          rw [← hvol_BB]; refine setIntegral_congr_fun (hB_m.prod hB_m) fun p _ => ?_
          rw [integral_mul_const, integral_mul_const]
          have hchi_eq : chiHat D (p.1 - p.2) = ∫ y in D, Complex.exp (-Complex.I * (inner ℝ (p.1 - p.2) y : ℂ)) := by
            unfold chiHat fourierBar; rw [← integral_indicator hD]
            exact integral_congr_ae (Eventually.of_forall fun y => by by_cases hy : y ∈ D <;> simp [Set.indicator, hy])
          rw [hchi_eq]; ring
        rw [hl, hsw]; refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        dsimp only
        rw [← integral_prod_mul (μ := volume.restrict B₁) (ν := volume.restrict B₁)
          (f := fun ξ => Complex.exp (-Complex.I * (inner ℝ ξ y : ℂ)) * ((cWt ξ : ℂ) * starRingEnd ℂ (bHat α ξ)))
          (g := fun ζ => Complex.exp (Complex.I * (inner ℝ ζ y : ℂ)) * ((cWt ζ : ℂ) * bHat α ζ))]
        refine integral_congr_ae (Eventually.of_forall fun p => ?_)
        dsimp only
        rw [show Complex.exp (-Complex.I * (inner ℝ (p.1 - p.2) y : ℂ)) =
          Complex.exp (-Complex.I * (inner ℝ p.1 y : ℂ)) * Complex.exp (Complex.I * (inner ℝ p.2 y : ℂ)) by
            rw [← Complex.exp_add]; congr 2; rw [inner_sub_left]; push_cast; ring]; ring
      rw [hswap]
      have hconj_eq : ∀ y, (∫ ξ in B₁, Complex.exp (-Complex.I * (inner ℝ ξ y : ℂ)) * ((cWt ξ : ℂ) * starRingEnd ℂ (bHat α ξ))) =
          starRingEnd ℂ (∫ ξ in B₁, Complex.exp (Complex.I * (inner ℝ ξ y : ℂ)) * ((cWt ξ : ℂ) * bHat α ξ)) := fun y => by
        rw [← integral_conj]; refine setIntegral_congr_fun hB_m fun ξ _ => ?_
        simp [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, Complex.conj_I]
      have hrew_y : (fun y => (∫ ξ in B₁, Complex.exp (-Complex.I * (inner ℝ ξ y : ℂ)) * ((cWt ξ : ℂ) * starRingEnd ℂ (bHat α ξ))) *
          (∫ ζ in B₁, Complex.exp (Complex.I * (inner ℝ ζ y : ℂ)) * ((cWt ζ : ℂ) * bHat α ζ))) =
        fun y => ((‖∫ ξ in B₁, Complex.exp (Complex.I * (inner ℝ ξ y : ℂ)) * ((cWt ξ : ℂ) * bHat α ξ)‖ ^ 2 : ℝ) : ℂ) :=
        funext fun y => by rw [hconj_eq y, mul_comm (starRingEnd ℂ _), Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [hrew_y]
      have hre_of : (∫ y, ((‖∫ ξ in B₁, Complex.exp (Complex.I * (inner ℝ ξ y : ℂ)) * ((cWt ξ : ℂ) * bHat α ξ)‖ ^ 2 : ℝ) : ℂ) ∂μD) =
          ((∫ y, ‖∫ ξ in B₁, Complex.exp (Complex.I * (inner ℝ ξ y : ℂ)) * ((cWt ξ : ℂ) * bHat α ξ)‖ ^ 2 ∂μD : ℝ) : ℂ) :=
        integral_ofReal (μ := μD)
      exact (congrArg Complex.re hre_of).trans (Complex.ofReal_re _)
    rw [hrew]; exact setIntegral_nonneg hD fun _ _ => sq_nonneg _
  have hxGF_eq : xGF = ∑ α ∈ F, gFun (μ α) * (vVec α ⬝ᵥ q.mulVec (vVec α)) := by
    dsimp only [xGF, GF]
    rw [show (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) =>
        cWt p.1 * cWt p.2 * (xKer T hT A p.1 p.2 * starRingEnd ℂ (∑ α ∈ F, (gFun (μ α) : ℂ) * bHat α p.1 * starRingEnd ℂ (bHat α p.2))).re) =
      fun p => ∑ α ∈ F, gFun (μ α) * ∑ i, ∑ j, q i j *
        ((cWt p.1 : ℂ) * (Ahat (A i) p.1 * starRingEnd ℂ (bHat α p.1)) *
         ((cWt p.2 : ℂ) * (starRingEnd ℂ (Ahat (A j) p.2) * bHat α p.2))).re by
        ext p; unfold xKer; simp only [map_sum, map_mul, Complex.conj_ofReal, starRingEnd_self_apply, Finset.sum_mul, Finset.mul_sum, Complex.re_sum]
        refine Finset.sum_congr rfl fun α _ => ?_
        refine Finset.sum_congr rfl fun i _ => ?_
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [show (q i j : ℂ) * Ahat (A i) p.1 * starRingEnd ℂ (Ahat (A j) p.2) *
          ((gFun (μ α) : ℂ) * starRingEnd ℂ (bHat α p.1) * bHat α p.2) =
          ((gFun (μ α) * q i j : ℝ) : ℂ) *
            (Ahat (A i) p.1 * starRingEnd ℂ (bHat α p.1) * (starRingEnd ℂ (Ahat (A j) p.2) * bHat α p.2)) by push_cast; ring,
          Complex.re_ofReal_mul]
        rw [show ((cWt p.1 : ℂ) * (Ahat (A i) p.1 * starRingEnd ℂ (bHat α p.1)) *
            ((cWt p.2 : ℂ) * (starRingEnd ℂ (Ahat (A j) p.2) * bHat α p.2))) =
          ((cWt p.1 * cWt p.2 : ℝ) : ℂ) *
            (Ahat (A i) p.1 * starRingEnd ℂ (bHat α p.1) * (starRingEnd ℂ (Ahat (A j) p.2) * bHat α p.2)) by push_cast; ring,
          Complex.re_ofReal_mul]; ring]
    rw [integral_finsetSum _ fun α _ => hc_int_B1 _ (by
      have hbc := (Ahat_continuous (integrable_indicator_of_lp hD hD_fin (e α))).const_mul ((Real.sqrt (μ α))⁻¹ : ℂ)
      exact continuous_const.mul (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
        continuous_const.mul (Complex.continuous_re.comp
          ((((Complex.continuous_ofReal.comp cWt_continuous).comp continuous_fst).mul
            (((Ahat_continuous (hA i)).comp continuous_fst).mul (Complex.continuous_conj.comp (hbc.comp continuous_fst)))).mul
           (((Complex.continuous_ofReal.comp cWt_continuous).comp continuous_snd).mul
            ((Complex.continuous_conj.comp ((Ahat_continuous (hA j)).comp continuous_snd)).mul (hbc.comp continuous_snd))))))),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [integral_const_mul, mul_left_comm (c_m ^ 2)]; congr 1
    have hpt_c : ∀ i j, c_m ^ 2 * ∫ p in B₁ ×ˢ B₁,
        ((cWt p.1 : ℂ) * (Ahat (A i) p.1 * starRingEnd ℂ (bHat α p.1)) *
         ((cWt p.2 : ℂ) * (starRingEnd ℂ (Ahat (A j) p.2) * bHat α p.2))).re = vVec α i * vVec α j := fun i j => by
      have hbc := (Ahat_continuous (integrable_indicator_of_lp hD hD_fin (e α))).const_mul ((Real.sqrt (μ α))⁻¹ : ℂ)
      have hi_1 : IntegrableOn (fun ξ => (cWt ξ : ℂ) * (Ahat (A i) ξ * starRingEnd ℂ (bHat α ξ))) B₁ volume :=
        (((Complex.continuous_ofReal.comp cWt_continuous).mul ((Ahat_continuous (hA i)).mul (Complex.continuous_conj.comp hbc))).continuousOn.integrableOn_compact
          (isCompact_closedBall 0 1)).mono_set Metric.ball_subset_closedBall
      have hi_2 : IntegrableOn (fun ζ => (cWt ζ : ℂ) * (starRingEnd ℂ (Ahat (A j) ζ) * bHat α ζ)) B₁ volume :=
        (((Complex.continuous_ofReal.comp cWt_continuous).mul ((Complex.continuous_conj.comp (Ahat_continuous (hA j))).mul hbc)).continuousOn.integrableOn_compact
          (isCompact_closedBall 0 1)).mono_set Metric.ball_subset_closedBall
      have hpr := integral_prod_mul (μ := volume.restrict B₁) (ν := volume.restrict B₁)
        (f := fun ξ => (cWt ξ : ℂ) * (Ahat (A i) ξ * starRingEnd ℂ (bHat α ξ)))
        (g := fun ζ => (cWt ζ : ℂ) * (starRingEnd ℂ (Ahat (A j) ζ) * bHat α ζ))
      rw [← hvol_BB] at hpr
      have hc_eq : (c_m ^ 2 : ℂ) * ∫ p in B₁ ×ˢ B₁,
          ((cWt p.1 : ℂ) * (Ahat (A i) p.1 * starRingEnd ℂ (bHat α p.1)) *
           ((cWt p.2 : ℂ) * (starRingEnd ℂ (Ahat (A j) p.2) * bHat α p.2))) =
          ((vVec α i * vVec α j : ℝ) : ℂ) := by
        rw [hpr, sq, mul_assoc,
          show (c_m : ℂ) * ((c_m : ℂ) * (_ * _)) =
            ((c_m : ℂ) * ∫ ξ in B₁, (cWt ξ : ℂ) * (Ahat (A i) ξ * starRingEnd ℂ (bHat α ξ))) *
            ((c_m : ℂ) * ∫ ζ in B₁, (cWt ζ : ℂ) * (starRingEnd ℂ (Ahat (A j) ζ) * bHat α ζ)) by ring]
        have hv_i := hvVec_fourier α i
        have hv_j := hvVec_fourier α j
        dsimp only [c_m, B₁, bHat, vVec] at hv_i hv_j ⊢
        rw [← hv_i]
        have hconj_j : ((((2 * Real.pi) ^ m)⁻¹ : ℝ) : ℂ) * ∫ ζ in Metric.ball 0 1,
            (cWt ζ : ℂ) * (starRingEnd ℂ (Ahat (A j) ζ) * (((Real.sqrt (μ α))⁻¹ : ℂ) * Ahat (D.indicator (e α)) ζ)) =
            starRingEnd ℂ (((Real.sqrt (μ α))⁻¹ * ∫ y in D, e α y * cFun (A j) y : ℝ) : ℂ) := by
          rw [hv_j, map_mul, Complex.conj_ofReal, ← integral_conj]; congr 1
          refine setIntegral_congr_fun hB_m fun ζ _ => by simp [map_mul, Complex.conj_ofReal]
        rw [hconj_j, Complex.conj_ofReal, Complex.ofReal_mul]; push_cast; ring
      have hre_eq := congrArg Complex.re hc_eq
      rw [show (c_m ^ 2 : ℂ) = ((c_m ^ 2 : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul,
        show (∫ p in B₁ ×ˢ B₁, ((cWt p.1 : ℂ) * (Ahat (A i) p.1 * starRingEnd ℂ (bHat α p.1)) *
          ((cWt p.2 : ℂ) * (starRingEnd ℂ (Ahat (A j) p.2) * bHat α p.2)))).re =
          ∫ p in B₁ ×ˢ B₁, ((cWt p.1 : ℂ) * (Ahat (A i) p.1 * starRingEnd ℂ (bHat α p.1)) *
          ((cWt p.2 : ℂ) * (starRingEnd ℂ (Ahat (A j) p.2) * bHat α p.2))).re from
          (Complex.reCLM.integral_comp_comm (by
            change Integrable _ ((volume : Measure _).restrict (B₁ ×ˢ B₁)); rw [hvol_BB]
            exact hi_1.mul_prod hi_2)).symm, Complex.ofReal_re] at hre_eq
      exact hre_eq
    rw [integral_finsetSum (s := Finset.univ) (f := fun i (p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) =>
        ∑ j, q i j * ((cWt p.1 : ℂ) * (Ahat (A i) p.1 * starRingEnd ℂ (bHat α p.1)) *
         ((cWt p.2 : ℂ) * (starRingEnd ℂ (Ahat (A j) p.2) * bHat α p.2))).re)
      fun i _ => integrable_finsetSum _ fun j _ => (hc_int_B1 _ (by
        have hbc := (Ahat_continuous (integrable_indicator_of_lp hD hD_fin (e α))).const_mul ((Real.sqrt (μ α))⁻¹ : ℂ)
        exact continuous_const.mul (Complex.continuous_re.comp
          ((((Complex.continuous_ofReal.comp cWt_continuous).comp continuous_fst).mul
            (((Ahat_continuous (hA i)).comp continuous_fst).mul (Complex.continuous_conj.comp (hbc.comp continuous_fst)))).mul
           (((Complex.continuous_ofReal.comp cWt_continuous).comp continuous_snd).mul
            ((Complex.continuous_conj.comp ((Ahat_continuous (hA j)).comp continuous_snd)).mul (hbc.comp continuous_snd))))))),
      Finset.mul_sum]
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum (s := Finset.univ) (f := fun j (p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) =>
        q i j * ((cWt p.1 : ℂ) * (Ahat (A i) p.1 * starRingEnd ℂ (bHat α p.1)) *
         ((cWt p.2 : ℂ) * (starRingEnd ℂ (Ahat (A j) p.2) * bHat α p.2))).re)
      fun j _ => (hc_int_B1 _ (by
        have hbc := (Ahat_continuous (integrable_indicator_of_lp hD hD_fin (e α))).const_mul ((Real.sqrt (μ α))⁻¹ : ℂ)
        exact continuous_const.mul (Complex.continuous_re.comp
          ((((Complex.continuous_ofReal.comp cWt_continuous).comp continuous_fst).mul
            (((Ahat_continuous (hA i)).comp continuous_fst).mul (Complex.continuous_conj.comp (hbc.comp continuous_fst)))).mul
           (((Complex.continuous_ofReal.comp cWt_continuous).comp continuous_snd).mul
            ((Complex.continuous_conj.comp ((Ahat_continuous (hA j)).comp continuous_snd)).mul (hbc.comp continuous_snd))))))),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul, mul_left_comm (c_m ^ 2), hpt_c i j]; ring
  have hvGF_eq : vGF = (∑ α ∈ F, gFun (μ α) * (vVec α ⬝ᵥ (q * q).mulVec (vVec α))) - H0D1 / 2 := by
    have hv_split : ∀ p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m), vKer T hT A D p.1 p.2 =
        (∑ i, ∑ j, ((q * q) i j : ℂ) * Ahat (A i) p.1 * starRingEnd ℂ (Ahat (A j) p.2)) - chiHat D (p.1 - p.2) / 2 := fun _ => rfl
    dsimp only [vGF]
    have hv_i1 := hc_int_B1
      (fun p => cWt p.1 * cWt p.2 * ((∑ i : Fin N, ∑ j : Fin N, ((q * q) i j : ℂ) * Ahat (A i) p.1 * starRingEnd ℂ (Ahat (A j) p.2)) * starRingEnd ℂ (GF p.1 p.2)).re)
      (((cWt_continuous.comp continuous_fst).mul (cWt_continuous.comp continuous_snd)).mul
        (Complex.continuous_re.comp ((continuous_finsetSum Finset.univ fun i _ => continuous_finsetSum Finset.univ fun j _ =>
          (continuous_const.mul ((Ahat_continuous (hA i)).comp continuous_fst)).mul
            (Complex.continuous_conj.comp ((Ahat_continuous (hA j)).comp continuous_snd))).mul
          (Complex.continuous_conj.comp hGF_cont))))
    have hv_i2 := (hc_int_B1 _ (((cWt_continuous.comp continuous_fst).mul (cWt_continuous.comp continuous_snd)).mul
      (Complex.continuous_re.comp (((chiHat_continuous hD hD_fin).comp (continuous_fst.sub continuous_snd)).mul
        (Complex.continuous_conj.comp hGF_cont))))).const_mul (1 / 2 : ℝ)
    have hvs := integral_sub hv_i1 hv_i2
    dsimp only [Pi.sub_apply, Pi.mul_apply, Function.comp_apply] at hvs
    rw [show (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) =>
        cWt p.1 * cWt p.2 * (vKer T hT A D p.1 p.2 * starRingEnd ℂ (GF p.1 p.2)).re) =
      fun p => (cWt p.1 * cWt p.2 * ((∑ i, ∑ j, ((q * q) i j : ℂ) * Ahat (A i) p.1 * starRingEnd ℂ (Ahat (A j) p.2)) * starRingEnd ℂ (GF p.1 p.2)).re) -
        (1 / 2 : ℝ) * (cWt p.1 * cWt p.2 * (chiHat D (p.1 - p.2) * starRingEnd ℂ (GF p.1 p.2)).re) by
          ext p; rw [hv_split p, sub_mul, Complex.sub_re, mul_sub]; congr 1
          rw [div_mul_eq_mul_div, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.div_ofReal_re]; ring,
      hvs, integral_const_mul, mul_sub]
    have hq2_eq : c_m ^ 2 * ∫ p in B₁ ×ˢ B₁,
        cWt p.1 * cWt p.2 * ((∑ i, ∑ j, ((q * q) i j : ℂ) * Ahat (A i) p.1 * starRingEnd ℂ (Ahat (A j) p.2)) * starRingEnd ℂ (GF p.1 p.2)).re =
        ∑ α ∈ F, gFun (μ α) * (vVec α ⬝ᵥ (q * q).mulVec (vVec α)) := by
      dsimp only [GF]
      rw [show (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) =>
          cWt p.1 * cWt p.2 * ((∑ i, ∑ j, ((q * q) i j : ℂ) * Ahat (A i) p.1 * starRingEnd ℂ (Ahat (A j) p.2)) *
            starRingEnd ℂ (∑ α ∈ F, (gFun (μ α) : ℂ) * bHat α p.1 * starRingEnd ℂ (bHat α p.2))).re) =
        fun p => ∑ α ∈ F, gFun (μ α) * ∑ i, ∑ j, (q * q) i j *
          ((cWt p.1 : ℂ) * (Ahat (A i) p.1 * starRingEnd ℂ (bHat α p.1)) *
           ((cWt p.2 : ℂ) * (starRingEnd ℂ (Ahat (A j) p.2) * bHat α p.2))).re by
          ext p; simp only [map_sum, map_mul, Complex.conj_ofReal, starRingEnd_self_apply, Finset.sum_mul, Finset.mul_sum, Complex.re_sum]
          refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [show ((q * q) i j : ℂ) * Ahat (A i) p.1 * starRingEnd ℂ (Ahat (A j) p.2) *
            ((gFun (μ α) : ℂ) * starRingEnd ℂ (bHat α p.1) * bHat α p.2) =
            ((gFun (μ α) * (q * q) i j : ℝ) : ℂ) *
              (Ahat (A i) p.1 * starRingEnd ℂ (bHat α p.1) * (starRingEnd ℂ (Ahat (A j) p.2) * bHat α p.2)) by push_cast; ring,
            Complex.re_ofReal_mul]
          rw [show ((cWt p.1 : ℂ) * (Ahat (A i) p.1 * starRingEnd ℂ (bHat α p.1)) *
              ((cWt p.2 : ℂ) * (starRingEnd ℂ (Ahat (A j) p.2) * bHat α p.2))) =
            ((cWt p.1 * cWt p.2 : ℝ) : ℂ) *
              (Ahat (A i) p.1 * starRingEnd ℂ (bHat α p.1) * (starRingEnd ℂ (Ahat (A j) p.2) * bHat α p.2)) by push_cast; ring,
            Complex.re_ofReal_mul]; ring,
        integral_finsetSum (s := F) (f := fun α (p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) =>
          gFun (μ α) * ∑ i, ∑ j, (q * q) i j *
            ((cWt p.1 : ℂ) * (Ahat (A i) p.1 * starRingEnd ℂ (bHat α p.1)) *
             ((cWt p.2 : ℂ) * (starRingEnd ℂ (Ahat (A j) p.2) * bHat α p.2))).re)
          fun α _ => hc_int_B1 _ (by
          have hbc := (Ahat_continuous (integrable_indicator_of_lp hD hD_fin (e α))).const_mul ((Real.sqrt (μ α))⁻¹ : ℂ)
          exact continuous_const.mul (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
            continuous_const.mul (Complex.continuous_re.comp
              ((((Complex.continuous_ofReal.comp cWt_continuous).comp continuous_fst).mul
                (((Ahat_continuous (hA i)).comp continuous_fst).mul (Complex.continuous_conj.comp (hbc.comp continuous_fst)))).mul
               (((Complex.continuous_ofReal.comp cWt_continuous).comp continuous_snd).mul
                ((Complex.continuous_conj.comp ((Ahat_continuous (hA j)).comp continuous_snd)).mul (hbc.comp continuous_snd))))))),
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [integral_const_mul, mul_left_comm (c_m ^ 2)]; congr 1
      have hpt_c : ∀ i j, c_m ^ 2 * ∫ p in B₁ ×ˢ B₁,
          ((cWt p.1 : ℂ) * (Ahat (A i) p.1 * starRingEnd ℂ (bHat α p.1)) *
           ((cWt p.2 : ℂ) * (starRingEnd ℂ (Ahat (A j) p.2) * bHat α p.2))).re = vVec α i * vVec α j := fun i j => by
        have hbc := (Ahat_continuous (integrable_indicator_of_lp hD hD_fin (e α))).const_mul ((Real.sqrt (μ α))⁻¹ : ℂ)
        have hi_1 : IntegrableOn (fun ξ => (cWt ξ : ℂ) * (Ahat (A i) ξ * starRingEnd ℂ (bHat α ξ))) B₁ volume :=
          (((Complex.continuous_ofReal.comp cWt_continuous).mul ((Ahat_continuous (hA i)).mul (Complex.continuous_conj.comp hbc))).continuousOn.integrableOn_compact
            (isCompact_closedBall 0 1)).mono_set Metric.ball_subset_closedBall
        have hi_2 : IntegrableOn (fun ζ => (cWt ζ : ℂ) * (starRingEnd ℂ (Ahat (A j) ζ) * bHat α ζ)) B₁ volume :=
          (((Complex.continuous_ofReal.comp cWt_continuous).mul ((Complex.continuous_conj.comp (Ahat_continuous (hA j))).mul hbc)).continuousOn.integrableOn_compact
            (isCompact_closedBall 0 1)).mono_set Metric.ball_subset_closedBall
        have hpr := integral_prod_mul (μ := volume.restrict B₁) (ν := volume.restrict B₁)
          (f := fun ξ => (cWt ξ : ℂ) * (Ahat (A i) ξ * starRingEnd ℂ (bHat α ξ)))
          (g := fun ζ => (cWt ζ : ℂ) * (starRingEnd ℂ (Ahat (A j) ζ) * bHat α ζ))
        rw [← hvol_BB] at hpr
        have hc_eq : (c_m ^ 2 : ℂ) * ∫ p in B₁ ×ˢ B₁,
            ((cWt p.1 : ℂ) * (Ahat (A i) p.1 * starRingEnd ℂ (bHat α p.1)) *
             ((cWt p.2 : ℂ) * (starRingEnd ℂ (Ahat (A j) p.2) * bHat α p.2))) =
            ((vVec α i * vVec α j : ℝ) : ℂ) := by
          rw [hpr, sq, mul_assoc,
            show (c_m : ℂ) * ((c_m : ℂ) * (_ * _)) =
              ((c_m : ℂ) * ∫ ξ in B₁, (cWt ξ : ℂ) * (Ahat (A i) ξ * starRingEnd ℂ (bHat α ξ))) *
              ((c_m : ℂ) * ∫ ζ in B₁, (cWt ζ : ℂ) * (starRingEnd ℂ (Ahat (A j) ζ) * bHat α ζ)) by ring]
          have hv_i := hvVec_fourier α i
          have hv_j := hvVec_fourier α j
          dsimp only [c_m, B₁, bHat, vVec] at hv_i hv_j ⊢
          rw [← hv_i]
          have hconj_j : ((((2 * Real.pi) ^ m)⁻¹ : ℝ) : ℂ) * ∫ ζ in Metric.ball 0 1,
              (cWt ζ : ℂ) * (starRingEnd ℂ (Ahat (A j) ζ) * (((Real.sqrt (μ α))⁻¹ : ℂ) * Ahat (D.indicator (e α)) ζ)) =
              starRingEnd ℂ (((Real.sqrt (μ α))⁻¹ * ∫ y in D, e α y * cFun (A j) y : ℝ) : ℂ) := by
            rw [hv_j, map_mul, Complex.conj_ofReal, ← integral_conj]; congr 1
            refine setIntegral_congr_fun hB_m fun ζ _ => by simp [map_mul, Complex.conj_ofReal]
          rw [hconj_j, Complex.conj_ofReal, Complex.ofReal_mul]; push_cast; ring
        have hre_eq := congrArg Complex.re hc_eq
        rw [show (c_m ^ 2 : ℂ) = ((c_m ^ 2 : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul,
          show (∫ p in B₁ ×ˢ B₁, ((cWt p.1 : ℂ) * (Ahat (A i) p.1 * starRingEnd ℂ (bHat α p.1)) *
            ((cWt p.2 : ℂ) * (starRingEnd ℂ (Ahat (A j) p.2) * bHat α p.2)))).re =
            ∫ p in B₁ ×ˢ B₁, ((cWt p.1 : ℂ) * (Ahat (A i) p.1 * starRingEnd ℂ (bHat α p.1)) *
            ((cWt p.2 : ℂ) * (starRingEnd ℂ (Ahat (A j) p.2) * bHat α p.2))).re from
            (Complex.reCLM.integral_comp_comm (by
              change Integrable _ ((volume : Measure _).restrict (B₁ ×ˢ B₁)); rw [hvol_BB]
              exact hi_1.mul_prod hi_2)).symm, Complex.ofReal_re] at hre_eq
        exact hre_eq
      rw [integral_finsetSum (s := Finset.univ) (f := fun i (p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) =>
          ∑ j, (q * q) i j * ((cWt p.1 : ℂ) * (Ahat (A i) p.1 * starRingEnd ℂ (bHat α p.1)) *
           ((cWt p.2 : ℂ) * (starRingEnd ℂ (Ahat (A j) p.2) * bHat α p.2))).re)
        fun i _ => integrable_finsetSum _ fun j _ => (hc_int_B1 _ (by
          have hbc := (Ahat_continuous (integrable_indicator_of_lp hD hD_fin (e α))).const_mul ((Real.sqrt (μ α))⁻¹ : ℂ)
          exact continuous_const.mul (Complex.continuous_re.comp
            ((((Complex.continuous_ofReal.comp cWt_continuous).comp continuous_fst).mul
              (((Ahat_continuous (hA i)).comp continuous_fst).mul (Complex.continuous_conj.comp (hbc.comp continuous_fst)))).mul
             (((Complex.continuous_ofReal.comp cWt_continuous).comp continuous_snd).mul
              ((Complex.continuous_conj.comp ((Ahat_continuous (hA j)).comp continuous_snd)).mul (hbc.comp continuous_snd))))))),
        Finset.mul_sum]
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_finsetSum (s := Finset.univ) (f := fun j (p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) =>
          (q * q) i j * ((cWt p.1 : ℂ) * (Ahat (A i) p.1 * starRingEnd ℂ (bHat α p.1)) *
           ((cWt p.2 : ℂ) * (starRingEnd ℂ (Ahat (A j) p.2) * bHat α p.2))).re)
        fun j _ => (hc_int_B1 _ (by
          have hbc := (Ahat_continuous (integrable_indicator_of_lp hD hD_fin (e α))).const_mul ((Real.sqrt (μ α))⁻¹ : ℂ)
          exact continuous_const.mul (Complex.continuous_re.comp
            ((((Complex.continuous_ofReal.comp cWt_continuous).comp continuous_fst).mul
              (((Ahat_continuous (hA i)).comp continuous_fst).mul (Complex.continuous_conj.comp (hbc.comp continuous_fst)))).mul
             (((Complex.continuous_ofReal.comp cWt_continuous).comp continuous_snd).mul
              ((Complex.continuous_conj.comp ((Ahat_continuous (hA j)).comp continuous_snd)).mul (hbc.comp continuous_snd))))))),
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [integral_const_mul, mul_left_comm (c_m ^ 2), hpt_c i j]; ring
    rw [hq2_eq]; dsimp only [H0D1]; ring
  have hGFsq_le : GFsq ≤ ∑ α ∈ F, gFun (μ α) ^ 2 * (c_m * ∫ ξ in B₁, cSqWt ξ * ‖bHat α ξ‖ ^ 2) := by
    have ham : GFsq ≤ c_m ^ 2 * ∫ p in B₁ ×ˢ B₁, cSqWt p.1 * ‖GF p.1 p.2‖ ^ 2 := by
      dsimp only [GFsq]; refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      have hswap : ∫ p in B₁ ×ˢ B₁, cSqWt p.2 * ‖GF p.1 p.2‖ ^ 2 = ∫ p in B₁ ×ˢ B₁, cSqWt p.1 * ‖GF p.1 p.2‖ ^ 2 := by
        have hs := (Measure.measurePreserving_swap (μ := (volume : Measure (EuclideanSpace ℝ (Fin m))))
          (ν := (volume : Measure (EuclideanSpace ℝ (Fin m))))).setIntegral_preimage_emb
          (Homeomorph.prodComm _ _).measurableEmbedding (fun p => cSqWt p.1 * ‖GF p.1 p.2‖ ^ 2) (B₁ ×ˢ B₁)
        have hres : Prod.swap ⁻¹' (B₁ ×ˢ B₁) = B₁ ×ˢ B₁ := by ext ⟨x, y⟩; simp [and_comm]
        rw [hres, ← Measure.volume_eq_prod] at hs
        rw [← hs]; refine setIntegral_congr_fun (hB_m.prod hB_m) fun p _ => by
          dsimp only [Prod.swap]; rw [hGF_sym p.1 p.2, RCLike.norm_conj]
      calc ∫ p in B₁ ×ˢ B₁, cWt p.1 * cWt p.2 * ‖GF p.1 p.2‖ ^ 2
          ≤ ∫ p in B₁ ×ˢ B₁, ((cSqWt p.1 + cSqWt p.2) / 2) * ‖GF p.1 p.2‖ ^ 2 :=
            setIntegral_mono_on (hc_int_B1 _ (((cWt_continuous.comp continuous_fst).mul (cWt_continuous.comp continuous_snd)).mul (hGF_cont.norm.pow 2)))
              (hc_int_B1 _ ((((cSqWt_continuous.comp continuous_fst).add (cSqWt_continuous.comp continuous_snd)).div_const 2).mul (hGF_cont.norm.pow 2)))
              (hB_m.prod hB_m) fun p _ => mul_le_mul_of_nonneg_right
                (by rw [← cWt_sq, ← cWt_sq]; nlinarith [sq_nonneg (cWt p.1 - cWt p.2)]) (sq_nonneg _)
        _ = ((∫ p in B₁ ×ˢ B₁, cSqWt p.1 * ‖GF p.1 p.2‖ ^ 2) + (∫ p in B₁ ×ˢ B₁, cSqWt p.2 * ‖GF p.1 p.2‖ ^ 2)) / 2 := by
            have ha := integral_add
              (hc_int_B1 _ ((cSqWt_continuous.comp continuous_fst).mul (hGF_cont.norm.pow 2)))
              (hc_int_B1 _ ((cSqWt_continuous.comp continuous_snd).mul (hGF_cont.norm.pow 2)))
            dsimp only [Pi.add_apply, Pi.mul_apply, Function.comp_apply] at ha
            rw [show (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) => ((cSqWt p.1 + cSqWt p.2) / 2) * ‖GF p.1 p.2‖ ^ 2) =
              fun p => (cSqWt p.1 * ‖GF p.1 p.2‖ ^ 2 + cSqWt p.2 * ‖GF p.1 p.2‖ ^ 2) / 2 by ext p; ring,
              integral_div]; congr 1
        _ = ∫ p in B₁ ×ˢ B₁, cSqWt p.1 * ‖GF p.1 p.2‖ ^ 2 := by linarith [hswap]
    have hGF_norm_eq : c_m ^ 2 * ∫ p in B₁ ×ˢ B₁, cSqWt p.1 * ‖GF p.1 p.2‖ ^ 2 =
        ∑ α ∈ F, gFun (μ α) ^ 2 * (c_m * ∫ ξ in B₁, cSqWt ξ * ‖bHat α ξ‖ ^ 2) := by
      have hpr := integral_prod _ (show Integrable (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) =>
          cSqWt p.1 * ‖GF p.1 p.2‖ ^ 2) ((volume.restrict B₁).prod (volume.restrict B₁)) by
        rw [← hvol_BB]; exact hc_int_B1 _ ((cSqWt_continuous.comp continuous_fst).mul (hGF_cont.norm.pow 2)))
      rw [hvol_BB, hpr]
      have hinner_ζ : ∀ ξ, c_m * ∫ ζ in B₁, ‖GF ξ ζ‖ ^ 2 = ∑ α ∈ F, gFun (μ α) ^ 2 * ‖bHat α ξ‖ ^ 2 := fun ξ => by
        have h_int_ij : ∀ α β : ι, IntegrableOn (fun ζ => ((gFun (μ α) * gFun (μ β) : ℝ) : ℂ) *
                (bHat α ξ * starRingEnd ℂ (bHat β ξ)) * (bHat β ζ * starRingEnd ℂ (bHat α ζ))) B₁ volume := fun α β => by
          have hb1 : Continuous (bHat α) := (Ahat_continuous (integrable_indicator_of_lp hD hD_fin (e α))).const_mul ((Real.sqrt (μ α))⁻¹ : ℂ)
          have hb2 : Continuous (bHat β) := (Ahat_continuous (integrable_indicator_of_lp hD hD_fin (e β))).const_mul ((Real.sqrt (μ β))⁻¹ : ℂ)
          exact ((continuous_const.mul (hb2.mul (Complex.continuous_conj.comp hb1))).continuousOn.integrableOn_compact
            (μ := volume) (isCompact_closedBall 0 1)).mono_set Metric.ball_subset_closedBall
        have hc_eq : (c_m : ℂ) * ∫ ζ in B₁, GF ξ ζ * starRingEnd ℂ (GF ξ ζ) =
            ∑ α ∈ F, ((gFun (μ α) ^ 2 * ‖bHat α ξ‖ ^ 2 : ℝ) : ℂ) := by
          dsimp only [GF]
          rw [show (fun ζ => (∑ α ∈ F, (gFun (μ α) : ℂ) * bHat α ξ * starRingEnd ℂ (bHat α ζ)) *
              starRingEnd ℂ (∑ β ∈ F, (gFun (μ β) : ℂ) * bHat β ξ * starRingEnd ℂ (bHat β ζ))) =
            fun ζ => ∑ α ∈ F, ∑ β ∈ F,
              ((gFun (μ α) * gFun (μ β) : ℝ) : ℂ) * (bHat α ξ * starRingEnd ℂ (bHat β ξ)) *
                (bHat β ζ * starRingEnd ℂ (bHat α ζ)) by
              ext ζ; simp only [map_sum, map_mul, Complex.conj_ofReal, starRingEnd_self_apply, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by push_cast; ring,
            integral_finsetSum (s := F) (f := fun α ζ => ∑ β ∈ F,
              ((gFun (μ α) * gFun (μ β) : ℝ) : ℂ) * (bHat α ξ * starRingEnd ℂ (bHat β ξ)) *
                (bHat β ζ * starRingEnd ℂ (bHat α ζ)))
              fun α _ => integrable_finsetSum _ fun β _ => h_int_ij α β,
            Finset.mul_sum]
          refine Finset.sum_congr rfl fun α hα => ?_
          rw [integral_finsetSum (s := F) (f := fun β ζ =>
              ((gFun (μ α) * gFun (μ β) : ℝ) : ℂ) * (bHat α ξ * starRingEnd ℂ (bHat β ξ)) *
                (bHat β ζ * starRingEnd ℂ (bHat α ζ))) fun β _ => h_int_ij α β,
            Finset.mul_sum]
          have : ∑ β ∈ F, (c_m : ℂ) * ∫ ζ in B₁, ((gFun (μ α) * gFun (μ β) : ℝ) : ℂ) *
                (bHat α ξ * starRingEnd ℂ (bHat β ξ)) * (bHat β ζ * starRingEnd ℂ (bHat α ζ)) =
              ∑ β ∈ F, if β = α then ((gFun (μ α) ^ 2 * ‖bHat α ξ‖ ^ 2 : ℝ) : ℂ) else 0 :=
            Finset.sum_congr rfl fun β _ => by
              rw [integral_const_mul, mul_left_comm (c_m : ℂ)]
              have horth := hbHat_orth β α
              dsimp only [bHat, c_m, B₁] at horth ⊢
              rw [horth]
              by_cases h : β = α
              · subst h; simp only [↓reduceIte, mul_one, Complex.mul_conj, Complex.normSq_eq_norm_sq, sq]; push_cast; ring
              · simp [h]
          rw [this, Finset.sum_ite_eq' F α, if_pos hα]
        have hre_eq := congrArg Complex.re hc_eq
        have hre_l : (∫ ζ in B₁, GF ξ ζ * starRingEnd ℂ (GF ξ ζ)).re = ∫ ζ in B₁, ‖GF ξ ζ‖ ^ 2 := by
          have hi : IntegrableOn (fun ζ => GF ξ ζ * starRingEnd ℂ (GF ξ ζ)) B₁ volume :=
            (((hGF_cont.comp (continuous_const.prodMk continuous_id)).mul
              (Complex.continuous_conj.comp (hGF_cont.comp (continuous_const.prodMk continuous_id)))).continuousOn.integrableOn_compact
              (isCompact_closedBall 0 1)).mono_set Metric.ball_subset_closedBall
          rw [show (∫ ζ in B₁, GF ξ ζ * starRingEnd ℂ (GF ξ ζ)).re =
              ∫ ζ in B₁, (GF ξ ζ * starRingEnd ℂ (GF ξ ζ)).re from
            (Complex.reCLM.integral_comp_comm hi).symm]
          exact setIntegral_congr_fun hB_m fun ζ _ => by
            rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
        rw [Complex.re_ofReal_mul, hre_l] at hre_eq
        convert hre_eq using 1
        simp only [Complex.re_sum, Complex.ofReal_re]
      calc c_m ^ 2 * ∫ ξ in B₁, ∫ ζ in B₁, cSqWt ξ * ‖GF ξ ζ‖ ^ 2
          = c_m * ∫ ξ in B₁, cSqWt ξ * (c_m * ∫ ζ in B₁, ‖GF ξ ζ‖ ^ 2) := by
              rw [sq, mul_assoc]; congr 1
              rw [← integral_const_mul]; refine setIntegral_congr_fun hB_m fun ξ _ => ?_
              rw [integral_const_mul, mul_left_comm c_m]
        _ = c_m * ∫ ξ in B₁, ∑ α ∈ F, gFun (μ α) ^ 2 * (cSqWt ξ * ‖bHat α ξ‖ ^ 2) := by
              congr 1; refine setIntegral_congr_fun hB_m fun ξ _ => ?_
              rw [hinner_ζ ξ, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
        _ = _ := by
              rw [integral_finsetSum (s := F) (f := fun α ξ => gFun (μ α) ^ 2 * (cSqWt ξ * ‖bHat α ξ‖ ^ 2))
                fun α _ => (show IntegrableOn (fun ξ => gFun (μ α) ^ 2 * (cSqWt ξ * ‖bHat α ξ‖ ^ 2)) B₁ volume from
                  ((continuous_const.mul (cSqWt_continuous.mul (((Ahat_continuous (integrable_indicator_of_lp hD hD_fin (e α))).const_mul
                    ((Real.sqrt (μ α))⁻¹ : ℂ)).norm.pow 2))).continuousOn.integrableOn_compact
                    (μ := volume) (isCompact_closedBall 0 1)).mono_set Metric.ball_subset_closedBall),
                Finset.mul_sum]
              refine Finset.sum_congr rfl fun α _ => ?_; rw [integral_const_mul]; ring
    linarith
  exact ⟨hH0D1_nn, hxGF_eq, hvGF_eq, hGFsq_le⟩

private theorem section_sFun_lCheck {m : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin m))} (hD : MeasurableSet D) (hD_fin : volume D < ⊤)
    (sFun_i : EuclideanSpace ℝ (Fin m) → ℝ)
    (hsFun_orth : ∀ (g₂ : EuclideanSpace ℝ (Fin m) → ℂ), Integrable g₂ volume → MemLp g₂ 2 volume →
      (∀ ξ, ξ ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin m)) 1 → g₂ ξ = 0) →
      ∀ f : EuclideanSpace ℝ (Fin m) → ℝ, MemLp f 2 volume →
        (∀ y, (f y : ℂ) = (((2 * Real.pi) ^ m)⁻¹ : ℝ) * fourierBar g₂ (-y)) →
        ∫ y, sFun_i y * f y = 0)
    (f : Lp ℝ 2 (volume.restrict D)) :
    ∫ y, sFun_i y * lCheckFun f y = 0 := by
  let c_m : ℝ := ((2 * Real.pi) ^ m)⁻¹
  let B₁ : Set (EuclideanSpace ℝ (Fin m)) := Metric.ball 0 1
  have hB_m : MeasurableSet B₁ := Metric.isOpen_ball.measurableSet
  have hB_fin : volume B₁ < ⊤ := measure_ball_lt_top

  have hf1 : Integrable (D.indicator f) volume :=
    integrable_indicator_of_lp hD hD_fin f
  let gl (ξ : EuclideanSpace ℝ (Fin m)) : ℂ := B₁.indicator (Ahat (D.indicator f)) ξ
  have hgl1 : Integrable gl volume :=
    ((integrableOn_const (hs := hB_fin.ne) (C := ∫ z, ‖D.indicator f z‖) (hC := eNorm_ne_top)).integrable_indicator hB_m).mono'
      ((Ahat_continuous hf1).aestronglyMeasurable.indicator hB_m)
      (Eventually.of_forall fun ξ => by
        by_cases hξ : ξ ∈ B₁
        · simp only [gl, Set.indicator_of_mem hξ]; simpa only [Real.norm_eq_abs] using Ahat_norm_le hf1 ξ
        · simp [gl, Set.indicator_of_notMem hξ])
  have hgl2 : MemLp gl 2 volume :=
    (memLp_indicator_const 2 hB_m.nullMeasurableSet (∫ z, ‖D.indicator f z‖) (Or.inr hB_fin.ne)).mono'
      ((Ahat_continuous hf1).aestronglyMeasurable.indicator hB_m)
      (Eventually.of_forall fun ξ => by
        by_cases hξ : ξ ∈ B₁
        · simp only [gl, Set.indicator_of_mem hξ]; simpa only [Real.norm_eq_abs] using Ahat_norm_le hf1 ξ
        · simp [gl, Set.indicator_of_notMem hξ])
  have hft_l : ∀ y, (lCheckFun f y : ℂ) = c_m * fourierBar gl (-y) := fun y => by
    have hconj : starRingEnd ℂ (fourierBar gl (-y)) = fourierBar gl (-y) := by
      unfold fourierBar; rw [← integral_conj,
        ← (Measure.measurePreserving_neg volume).integral_comp (Homeomorph.neg _).measurableEmbedding]
      refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
      have hm : -ξ ∈ B₁ ↔ ξ ∈ B₁ := by simp [B₁, Metric.mem_ball]
      have hneg : Ahat (D.indicator f) (-ξ) = starRingEnd ℂ (Ahat (D.indicator f) ξ) := by
        unfold Ahat fourierBar; rw [← integral_conj]
        refine integral_congr_ae (Eventually.of_forall fun z => ?_)
        by_cases hz : z ∈ D
        · simp only [Set.indicator_of_mem hz, map_mul, Complex.conj_ofReal, inner_neg_left, ← Complex.exp_conj]
          congr 2; simp [map_mul, Complex.conj_I, Complex.conj_ofReal]
        · simp [Set.indicator_of_notMem hz]
      by_cases hξ : ξ ∈ B₁
      · simp only [gl, Set.indicator_of_mem (hm.mpr hξ), Set.indicator_of_mem hξ, map_mul,
          hneg, starRingEnd_self_apply, inner_neg_left, inner_neg_right, neg_neg, ← Complex.exp_conj]
        congr 2; simp [map_mul, Complex.conj_I, Complex.conj_ofReal]
      · simp [gl, Set.indicator_of_notMem (mt hm.mp hξ), Set.indicator_of_notMem hξ]
    have him : (fourierBar gl (-y)).im = 0 := by
      have := congrArg Complex.im hconj; simp only [Complex.conj_im] at this; linarith
    have hi : Integrable (fun ξ => Complex.exp (-Complex.I * (inner ℝ ξ (-y) : ℂ)) * gl ξ) volume :=
      hgl1.norm.mono'
        ((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_id.inner continuous_const)))).aestronglyMeasurable.mul hgl1.aestronglyMeasurable)
        (Eventually.of_forall fun ξ => by rw [norm_mul, norm_exp_neg_I_mul, one_mul])
    have hre : (fourierBar gl (-y)).re = ∫ ξ in B₁, (Complex.exp (Complex.I * (inner ℝ ξ y : ℂ)) * Ahat (D.indicator f) ξ).re := by
      unfold fourierBar
      rw [show (∫ ξ, Complex.exp (-Complex.I * (inner ℝ (-y) ξ : ℂ)) * gl ξ).re =
        ∫ ξ, (Complex.exp (-Complex.I * (inner ℝ (-y) ξ : ℂ)) * gl ξ).re from
        (Complex.reCLM.integral_comp_comm (hi.congr (Eventually.of_forall fun ξ => by
          dsimp only; rw [real_inner_comm]))).symm,
        ← integral_indicator hB_m]
      refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
      by_cases hξ : ξ ∈ B₁
      · simp only [gl, Set.indicator_of_mem hξ, inner_neg_left, real_inner_comm y ξ]; congr 1; push_cast; ring
      · simp [gl, Set.indicator_of_notMem hξ]
    rw [lCheckFun_eq_fourier hD hD_fin f y]
    change _ = (c_m : ℂ) * _
    apply Complex.ext
    · rw [Complex.re_ofReal_mul, Complex.ofReal_re, hre]
    · rw [Complex.im_ofReal_mul, Complex.ofReal_im, him, mul_zero]
  exact hsFun_orth gl hgl1 hgl2 (fun ξ hξ => Set.indicator_of_notMem hξ _)
    (lCheckFun f) (lCheckFun_memLp_and_inner hD hD_fin f f).1 hft_l

private theorem section_E0_bound {m N : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin m))} (hD : MeasurableSet D) (hD_fin : volume D < ⊤)
    (T : Matrix (Fin N) (Fin N) ℝ) (hT : T.IsHermitian) (hspec : ∀ i, |hT.eigenvalues i| < 1)
    (A : Fin N → EuclideanSpace ℝ (Fin m) → ℝ) (hA : ∀ i, Integrable (A i) volume)
    (sFun : Fin N → EuclideanSpace ℝ (Fin m) → ℝ) (hsFun2 : ∀ i, MemLp (sFun i) 2 volume)
    (hE0_L2_D : ∀ i, MemLp (fun y => (∑ j, Kmat T hT A i j * A j y) - ∑ l, matQ T hT i l * cFun (A l) y) 2 (volume.restrict D)) :
    let b := bWMat (matM_isHermitian T hT)
    let E0 := fun (i : Fin N) (y : EuclideanSpace ℝ (Fin m)) =>
      (∑ j, Kmat T hT A i j * A j y) - ∑ l, matQ T hT i l * cFun (A l) y
    2 * ∑ i : Fin N, ∫ y in D, (∑ l, b i l * E0 l y) * sFun i y ≤
      normE02 T hT A D + (2 / 3 : ℝ) * ∑ i : Fin N, ∫ y in D, sFun i y ^ 2 := by
  intro b E0
  let μD : Measure (EuclideanSpace ℝ (Fin m)) := volume.restrict D
  haveI : IsFiniteMeasure μD := ⟨by simp [μD, hD_fin]⟩
  have hM : (matM T hT).IsHermitian := matM_isHermitian T hT
  have hM_ge1 : ∀ i, 1 ≤ hM.eigenvalues i := matM_eigenvalues_ge_one T hT hspec
  have hb_sym : bᵀ = b := (symMatFun_isSymm _ hM).eq

  have hcs : ∀ i, 2 * ∫ y in D, (∑ l, b i l * E0 l y) * sFun i y ≤
      ((3 / 2 : ℝ) * ∫ y in D, (∑ l, b i l * E0 l y) ^ 2) +
      ((2 / 3 : ℝ) * ∫ y in D, sFun i y ^ 2) := fun i => by
    have h1 : MemLp (fun y => ∑ l, b i l * E0 l y) 2 μD := by
      have : ∀ t : Finset (Fin N), MemLp (fun y => ∑ l ∈ t, b i l * E0 l y) 2 μD := fun t => by
        classical induction t using Finset.induction_on with
        | empty => simp
        | @insert a u ha ih =>
          exact MemLp.ae_eq (Eventually.of_forall fun y => (Finset.sum_insert (f := fun l => b i l * E0 l y) ha).symm)
            (((hE0_L2_D a).const_mul _).add ih)
      exact this Finset.univ
    have h2 : MemLp (sFun i) 2 μD := (hsFun2 i).mono_measure Measure.restrict_le_self
    rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
      ← integral_add (h1.integrable_sq.const_mul _) (h2.integrable_sq.const_mul _)]
    exact integral_mono ((h1.integrable_mul h2).const_mul 2)
      ((h1.integrable_sq.const_mul _).add (h2.integrable_sq.const_mul _)) fun y => by
        nlinarith [sq_nonneg (3 * (∑ l, b i l * E0 l y) - 2 * sFun i y)]
  have hb_tr : ∑ i : Fin N, ∫ y in D, (∑ l, b i l * E0 l y) ^ 2 ≤
      (2 / 3 : ℝ) * normE02 T hT A D := by
    let G0 : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun l r => ∫ y in D, E0 l y * E0 r y
    have hG0_psd : G0.PosSemidef := by
      refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr
        ⟨by ext l r; simp [G0, Matrix.conjTranspose_eq_transpose_of_trivial, mul_comm], fun v => ?_⟩
      simp only [dotProduct, Matrix.mulVec, star_trivial, G0, Matrix.of_apply]
      have heq : ∑ l, v l * ∑ r, (∫ y in D, E0 l y * E0 r y) * v r =
          ∫ y in D, (∑ l, v l * E0 l y) ^ 2 := by
        rw [show (fun y => (∑ l, v l * E0 l y) ^ 2) = fun y => ∑ l, ∑ r, v l * v r * (E0 l y * E0 r y) by
          ext y; rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun l _ => ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ => by ring,
          integral_finsetSum (s := Finset.univ) (f := fun l y => ∑ r, v l * v r * (E0 l y * E0 r y))
            fun l _ => integrable_finsetSum _ fun r _ =>
              ((hE0_L2_D l).integrable_mul (hE0_L2_D r)).const_mul _]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [integral_finsetSum (s := Finset.univ) (f := fun r y => v l * v r * (E0 l y * E0 r y))
          fun r _ => ((hE0_L2_D l).integrable_mul (hE0_L2_D r)).const_mul _,
          Finset.mul_sum]
        exact Finset.sum_congr rfl fun r _ => by rw [integral_const_mul]; ring
      rw [heq]; exact setIntegral_nonneg hD fun _ _ => sq_nonneg _
    have htr_lhs : (b * b * G0).trace = ∑ i, ∫ y in D, (∑ l, b i l * E0 l y) ^ 2 := by
      have hterm : ∀ i, ∫ y in D, (∑ l, b i l * E0 l y) ^ 2 =
          ∑ l, ∑ r, b i l * b i r * G0 l r := fun i => by
        have hpt : (fun y => (∑ l, b i l * E0 l y) ^ 2) =
            fun y => ∑ l, ∑ r, b i l * b i r * (E0 l y * E0 r y) := funext fun y => by
          rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun l _ => ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ => by ring
        rw [hpt, integral_finsetSum (s := Finset.univ) (f := fun l y => ∑ r, b i l * b i r * (E0 l y * E0 r y))
          fun l _ => integrable_finsetSum _ fun r _ =>
            ((hE0_L2_D l).integrable_mul (hE0_L2_D r)).const_mul _]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [integral_finsetSum (s := Finset.univ) (f := fun r y => b i l * b i r * (E0 l y * E0 r y))
          fun r _ => ((hE0_L2_D l).integrable_mul (hE0_L2_D r)).const_mul _]
        refine Finset.sum_congr rfl fun r _ => by rw [integral_const_mul]; rfl
      simp_rw [hterm]
      unfold Matrix.trace Matrix.diag; simp only [Matrix.mul_apply, Finset.sum_mul]
      calc ∑ i, ∑ r, ∑ l, b i l * b l r * G0 r i
          = ∑ i, ∑ l, ∑ r, b i l * b l r * G0 r i := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ l, ∑ i, ∑ r, b i l * b l r * G0 r i := Finset.sum_comm
        _ = ∑ l, ∑ i, ∑ r, b l i * b l r * G0 i r :=
            Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ =>
              Finset.sum_congr rfl fun r _ => by
                have hbil : b i l = b l i := by
                  have := congrFun (congrFun hb_sym l) i; rwa [Matrix.transpose_apply] at this
                have hG : G0 r i = G0 i r := by
                  dsimp only [G0, Matrix.of_apply]; exact setIntegral_congr_fun hD fun _ _ => mul_comm _ _
                rw [hbil, hG]
    have htr_le := trace_mul_le_of_posSemidef (bWMat_sq_le_two_thirds hM hM_ge1) hG0_psd
    rw [Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul, htr_lhs] at htr_le
    have hG0_tr : G0.trace = normE02 T hT A D := by
      unfold Matrix.trace Matrix.diag G0 normE02 E0; simp only [Matrix.of_apply, sq]
    linarith
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hcs i
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  linarith

private theorem section_parseval_fAC {m N : ℕ} {ι : Type*} [DecidableEq ι]
    {D : Set (EuclideanSpace ℝ (Fin m))} (hD : MeasurableSet D) (hD_fin : volume D < ⊤)
    (T : Matrix (Fin N) (Fin N) ℝ) (hT : T.IsHermitian)
    (A : Fin N → EuclideanSpace ℝ (Fin m) → ℝ) (hA : ∀ i, Integrable (A i) volume)
    (sFun : Fin N → EuclideanSpace ℝ (Fin m) → ℝ) (hsFun2 : ∀ i, MemLp (sFun i) 2 volume)
    (e : ι → Lp ℝ 2 (volume.restrict D)) (he_orth : Orthonormal ℝ e)
    (hker_zero : ∀ w : Lp ℝ 2 (volume.restrict D), (∀ α, ⟪e α, w⟫_ℝ = 0) → lKerOp hD_fin w = 0)
    (i : Fin N) :
    let fAC : Fin N → EuclideanSpace ℝ (Fin m) → ℝ := fun i y =>
      ∑ j, (bWMat (matM_isHermitian T hT) * matQ T hT) i j * cFun (A j) y
    HasSum (fun α : ι => (∫ y in D, e α y * fAC i y) * (∫ y in D, e α y * sFun i y))
      (∫ y in D, fAC i y * sFun i y) := by
  intro fAC
  let c_m : ℝ := ((2 * Real.pi) ^ m)⁻¹
  have hc_pos : 0 < c_m := by positivity [Real.pi_pos]
  let B₁ : Set (EuclideanSpace ℝ (Fin m)) := Metric.ball 0 1
  have hB_m : MeasurableSet B₁ := Metric.isOpen_ball.measurableSet
  let μD : Measure (EuclideanSpace ℝ (Fin m)) := volume.restrict D
  haveI : IsFiniteMeasure μD := ⟨by simp [μD, hD_fin]⟩
  have hfAC_L2_D : ∀ i, MemLp (fAC i) 2 μD := fun i => by
    have hbd : ∀ j, ∃ M : ℝ, ∀ y, |cFun (A j) y| ≤ M := fun j => cFun_bounded (hA j)
    choose Mf hMf using hbd
    exact MemLp.of_bound
      (continuous_finsetSum _ fun j _ => continuous_const.mul (cFun_continuous (hA j))).aestronglyMeasurable
      (∑ j, |(bWMat (matM_isHermitian T hT) * matQ T hT) i j| * max (Mf j) 0)
      (Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs]
        exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left ((hMf j y).trans (le_max_left _ _)) (abs_nonneg _)))

  let fLp : Lp ℝ 2 μD := (hfAC_L2_D i).toLp (fAC i)
  let sLp : Lp ℝ 2 μD := ((hsFun2 i).mono_measure Measure.restrict_le_self).toLp (sFun i)
  have horth : ∀ w : Lp ℝ 2 μD, (∀ α, ⟪e α, w⟫_ℝ = 0) → ⟪w, fLp⟫_ℝ = 0 := fun w hw => by
    have h0 : lKerOp hD_fin w = 0 := hker_zero w hw
    have hf0 := lKerOp_inner_eq_fourier hD hD_fin w w
    rw [h0, inner_zero_right] at hf0
    have hint0 : ∫ ξ in B₁, ‖Ahat (D.indicator w) ξ‖ ^ 2 = 0 := by
      have hre : ∫ ξ in B₁, (Ahat (D.indicator w) ξ * starRingEnd ℂ (Ahat (D.indicator w) ξ)).re =
          ∫ ξ in B₁, ‖Ahat (D.indicator w) ξ‖ ^ 2 :=
        setIntegral_congr_fun hB_m fun ξ _ => by
          rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
      rw [hre] at hf0
      exact (mul_eq_zero.mp hf0.symm).resolve_left hc_pos.ne'
    have hae0 : ∀ᵐ ξ ∂(volume.restrict B₁), Ahat (D.indicator w) ξ = 0 := by
      have hi : IntegrableOn (fun ξ => ‖Ahat (D.indicator w) ξ‖ ^ 2) B₁ volume :=
        (((Ahat_continuous (integrable_indicator_of_lp hD hD_fin w)).norm.pow 2).continuousOn.integrableOn_compact
          (isCompact_closedBall 0 1)).mono_set Metric.ball_subset_closedBall
      exact ((integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hi).mp hint0).mono fun ξ hξ =>
        norm_eq_zero.mp (sq_eq_zero_iff.mp hξ)
    let b := bWMat (matM_isHermitian T hT)
    let q := matQ T hT
    rw [L2.inner_def]
    have hcongr : ∫ y, fLp y * w y ∂μD = ∑ j, (b * q) i j * ∫ y in D, w y * cFun (A j) y := by
      have : ∫ y, fLp y * w y ∂μD = ∫ y in D, ∑ j, (b * q) i j * (w y * cFun (A j) y) :=
        integral_congr_ae ((hfAC_L2_D i).coeFn_toLp.mono fun y hy => by
          dsimp only [fLp]; rw [hy]; dsimp only [fAC]; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring)
      rw [this, integral_finsetSum (s := Finset.univ) (f := fun j y => (b * q) i j * (w y * cFun (A j) y))
        fun j _ => by
          obtain ⟨M, hM⟩ := cFun_bounded (hA j)
          exact ((((Lp.memLp w).integrable one_le_two).norm.const_mul M).mono'
            ((Lp.aestronglyMeasurable w).mul (cFun_continuous (hA j)).aestronglyMeasurable)
            (Eventually.of_forall fun y => by
              dsimp only [Pi.mul_apply]
              rw [norm_mul, Real.norm_eq_abs, mul_comm M]
              exact mul_le_mul_of_nonneg_left (hM y) (abs_nonneg _))).const_mul _]
      exact Finset.sum_congr rfl fun j _ => integral_const_mul _ _
    simp_rw [RCLike.inner_apply, conj_trivial]
    rw [hcongr]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [spatial_inner_cFun_eq_D hD hD_fin w (hA j),
      integral_eq_zero_of_ae (hae0.mono fun ξ hξ => by simp [hξ]), mul_zero, mul_zero]
  have hsum := orthonormal_hasSum_inner_of_orth_zero e he_orth fLp sLp horth
  have hin_eq : ⟪fLp, sLp⟫_ℝ = ∫ y in D, fAC i y * sFun i y := by
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [(hfAC_L2_D i).coeFn_toLp, ((hsFun2 i).mono_measure Measure.restrict_le_self).coeFn_toLp] with y h1 h2
    change sLp y * fLp y = _; rw [h1, h2, mul_comm]
  rw [hin_eq] at hsum
  refine hsum.congr_fun fun α => ?_
  have h1 : ⟪e α, fLp⟫_ℝ = ∫ y in D, e α y * fAC i y := by
    rw [L2.inner_def]; exact integral_congr_ae ((hfAC_L2_D i).coeFn_toLp.mono fun y hy => by
      change fLp y * e α y = _; rw [hy, mul_comm])
  have h2 : ⟪e α, sLp⟫_ℝ = ∫ y in D, e α y * sFun i y := by
    rw [L2.inner_def]; exact integral_congr_ae (((hsFun2 i).mono_measure Measure.restrict_le_self).coeFn_toLp.mono fun y hy => by
      change sLp y * e α y = _; rw [hy, mul_comm])
  rw [h1, h2]

private theorem section_bHat_orth {m : ℕ} {ι : Type*} [DecidableEq ι]
    {D : Set (EuclideanSpace ℝ (Fin m))} (hD : MeasurableSet D) (hD_fin : volume D < ⊤)
    (e : ι → Lp ℝ 2 (volume.restrict D)) (μ : ι → ℝ)
    (he_orth : Orthonormal ℝ e) (hμ_bd : ∀ α, 0 < μ α ∧ μ α ≤ 1)
    (heig : ∀ α : ι, lKerOp hD_fin (e α) = μ α • e α)
    (α β : ι) :
    ((2 * Real.pi) ^ m)⁻¹ * ∫ ξ in Metric.ball (0 : EuclideanSpace ℝ (Fin m)) 1,
      (((Real.sqrt (μ α))⁻¹ : ℂ) * Ahat (D.indicator (e α)) ξ) *
      starRingEnd ℂ (((Real.sqrt (μ β))⁻¹ : ℂ) * Ahat (D.indicator (e β)) ξ) =
    if α = β then 1 else 0 := by
  let c_m : ℝ := ((2 * Real.pi) ^ m)⁻¹
  let B₁ : Set (EuclideanSpace ℝ (Fin m)) := Metric.ball 0 1
  let bHat : ι → EuclideanSpace ℝ (Fin m) → ℂ := fun α ξ => ((Real.sqrt (μ α))⁻¹ : ℂ) * Ahat (D.indicator (e α)) ξ
  have hB_m : MeasurableSet B₁ := Metric.isOpen_ball.measurableSet

  have hre : ∫ ξ in B₁, bHat α ξ * starRingEnd ℂ (bHat β ξ) =
      (((Real.sqrt (μ α))⁻¹ * (Real.sqrt (μ β))⁻¹ : ℝ) : ℂ) *
      ∫ ξ in B₁, Ahat (D.indicator (e α)) ξ * starRingEnd ℂ (Ahat (D.indicator (e β)) ξ) := by
    rw [← integral_const_mul]; refine setIntegral_congr_fun hB_m fun ξ _ => ?_
    dsimp only [bHat]; simp [map_mul, Complex.conj_ofReal]; ring
  have him0 : (∫ ξ in B₁, Ahat (D.indicator (e α)) ξ * starRingEnd ℂ (Ahat (D.indicator (e β)) ξ)).im = 0 := by
    have hconj : starRingEnd ℂ (∫ ξ in B₁, Ahat (D.indicator (e α)) ξ * starRingEnd ℂ (Ahat (D.indicator (e β)) ξ)) =
        ∫ ξ in B₁, Ahat (D.indicator (e α)) ξ * starRingEnd ℂ (Ahat (D.indicator (e β)) ξ) := by
      rw [← integral_conj, ← integral_indicator hB_m, ← integral_indicator hB_m,
        ← (Measure.measurePreserving_neg volume).integral_comp (Homeomorph.neg _).measurableEmbedding]
      refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
      have hm : -ξ ∈ B₁ ↔ ξ ∈ B₁ := by simp [B₁, Metric.mem_ball]
      have hneg : ∀ γ : ι, Ahat (D.indicator (e γ)) (-ξ) = starRingEnd ℂ (Ahat (D.indicator (e γ)) ξ) := fun γ => by
        unfold Ahat fourierBar; rw [← integral_conj]
        refine integral_congr_ae (Eventually.of_forall fun z => ?_)
        by_cases hz : z ∈ D
        · simp only [Set.indicator_of_mem hz, map_mul, Complex.conj_ofReal, inner_neg_left, ← Complex.exp_conj]
          congr 2; simp [map_mul, Complex.conj_I, Complex.conj_ofReal]
        · simp [Set.indicator_of_notMem hz]
      by_cases hξ : ξ ∈ B₁
      · simp [Set.indicator_of_mem (hm.mpr hξ), Set.indicator_of_mem hξ, hneg α, hneg β]
      · simp [Set.indicator_of_notMem (mt hm.mp hξ), Set.indicator_of_notMem hξ]
    have := congrArg Complex.im hconj; simp only [Complex.conj_im] at this; linarith
  have hre_val : c_m * ∫ ξ in B₁, (Ahat (D.indicator (e α)) ξ * starRingEnd ℂ (Ahat (D.indicator (e β)) ξ)).re =
      if α = β then μ α else 0 := by
    rw [← lKerOp_inner_eq_fourier hD hD_fin (e α) (e β), heig β, inner_smul_right,
      orthonormal_iff_ite.mp he_orth α β]
    by_cases h : α = β <;> simp [h]
  have hci : IntegrableOn (fun ξ => Ahat (D.indicator (e α)) ξ * starRingEnd ℂ (Ahat (D.indicator (e β)) ξ)) B₁ volume :=
    ((Ahat_continuous (integrable_indicator_of_lp hD hD_fin (e α))).mul
      (Complex.continuous_conj.comp (Ahat_continuous (integrable_indicator_of_lp hD hD_fin (e β))))).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 1) |>.mono_set Metric.ball_subset_closedBall
  rw [hre]
  have hval : ∫ ξ in B₁, Ahat (D.indicator (e α)) ξ * starRingEnd ℂ (Ahat (D.indicator (e β)) ξ) =
      ((∫ ξ in B₁, (Ahat (D.indicator (e α)) ξ * starRingEnd ℂ (Ahat (D.indicator (e β)) ξ)).re : ℝ) : ℂ) := by
    apply Complex.ext
    · exact (integral_re hci).symm
    · simp [him0]
  rw [hval]
  have : (c_m : ℂ) * ((((Real.sqrt (μ α))⁻¹ * (Real.sqrt (μ β))⁻¹ : ℝ) : ℂ) *
      ((∫ ξ in B₁, (Ahat (D.indicator (e α)) ξ * starRingEnd ℂ (Ahat (D.indicator (e β)) ξ)).re : ℝ) : ℂ)) =
      ((((Real.sqrt (μ α))⁻¹ * (Real.sqrt (μ β))⁻¹) * (c_m * ∫ ξ in B₁,
        (Ahat (D.indicator (e α)) ξ * starRingEnd ℂ (Ahat (D.indicator (e β)) ξ)).re) : ℝ) : ℂ) := by
    push_cast; ring
  rw [this, hre_val]
  by_cases h : α = β
  · subst h; simp only [↓reduceIte]
    have hpos : 0 < Real.sqrt (μ α) := Real.sqrt_pos.mpr (hμ_bd α).1
    rw [show (Real.sqrt (μ α))⁻¹ * (Real.sqrt (μ α))⁻¹ * μ α =
      (Real.sqrt (μ α) ^ 2)⁻¹ * μ α by rw [sq, mul_inv],
      Real.sq_sqrt (hμ_bd α).1.le, inv_mul_cancel₀ (hμ_bd α).1.ne']; simp
  · simp [h]

private theorem section_vVec_fourier {m N : ℕ} {ι : Type*}
    {D : Set (EuclideanSpace ℝ (Fin m))} (hD : MeasurableSet D) (hD_fin : volume D < ⊤)
    (A : Fin N → EuclideanSpace ℝ (Fin m) → ℝ) (hA : ∀ i, Integrable (A i) volume)
    (hA_neg : ∀ i ξ, Ahat (A i) (-ξ) = starRingEnd ℂ (Ahat (A i) ξ))
    (e : ι → Lp ℝ 2 (volume.restrict D)) (μ : ι → ℝ)
    (α : ι) (i : Fin N) :
    (((Real.sqrt (μ α))⁻¹ * ∫ y in D, e α y * cFun (A i) y : ℝ) : ℂ) =
    ((((2 * Real.pi) ^ m)⁻¹ : ℝ) : ℂ) * ∫ ξ in Metric.ball (0 : EuclideanSpace ℝ (Fin m)) 1,
      (cWt ξ : ℂ) * (Ahat (A i) ξ * starRingEnd ℂ (((Real.sqrt (μ α))⁻¹ : ℂ) * Ahat (D.indicator (e α)) ξ)) := by
  let c_m : ℝ := ((2 * Real.pi) ^ m)⁻¹
  let B₁ : Set (EuclideanSpace ℝ (Fin m)) := Metric.ball 0 1
  let bHat : ι → EuclideanSpace ℝ (Fin m) → ℂ := fun α ξ => ((Real.sqrt (μ α))⁻¹ : ℂ) * Ahat (D.indicator (e α)) ξ
  let vVec : ι → Fin N → ℝ := fun α i => (Real.sqrt (μ α))⁻¹ * ∫ y in D, e α y * cFun (A i) y
  have hB_m : MeasurableSet B₁ := Metric.isOpen_ball.measurableSet
  rw [spatial_inner_cFun_eq_D hD hD_fin (e α) (hA i)]
  have hci : IntegrableOn (fun ξ => (cWt ξ : ℂ) * (Ahat (A i) ξ * starRingEnd ℂ (Ahat (D.indicator (e α)) ξ))) B₁ volume :=
    ((Complex.continuous_ofReal.comp cWt_continuous).mul ((Ahat_continuous (hA i)).mul
      (Complex.continuous_conj.comp (Ahat_continuous (integrable_indicator_of_lp hD hD_fin (e α)))))).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 1) |>.mono_set Metric.ball_subset_closedBall
  have him0 : (∫ ξ in B₁, (cWt ξ : ℂ) * (Ahat (A i) ξ * starRingEnd ℂ (Ahat (D.indicator (e α)) ξ))).im = 0 := by
    have hconj : starRingEnd ℂ (∫ ξ in B₁, (cWt ξ : ℂ) * (Ahat (A i) ξ * starRingEnd ℂ (Ahat (D.indicator (e α)) ξ))) =
        ∫ ξ in B₁, (cWt ξ : ℂ) * (Ahat (A i) ξ * starRingEnd ℂ (Ahat (D.indicator (e α)) ξ)) := by
      rw [← integral_conj, ← integral_indicator hB_m, ← integral_indicator hB_m,
        ← (Measure.measurePreserving_neg volume).integral_comp (Homeomorph.neg _).measurableEmbedding]
      refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
      have hm : -ξ ∈ B₁ ↔ ξ ∈ B₁ := by simp [B₁, Metric.mem_ball]
      have hneg : Ahat (D.indicator (e α)) (-ξ) = starRingEnd ℂ (Ahat (D.indicator (e α)) ξ) := by
        unfold Ahat fourierBar; rw [← integral_conj]
        refine integral_congr_ae (Eventually.of_forall fun z => ?_)
        by_cases hz : z ∈ D
        · simp only [Set.indicator_of_mem hz, map_mul, Complex.conj_ofReal, inner_neg_left, ← Complex.exp_conj]
          congr 2; simp [map_mul, Complex.conj_I, Complex.conj_ofReal]
        · simp [Set.indicator_of_notMem hz]
      by_cases hξ : ξ ∈ B₁
      · simp [Set.indicator_of_mem (hm.mpr hξ), Set.indicator_of_mem hξ,
          hA_neg i ξ, hneg, show cWt (-ξ) = cWt ξ by unfold cWt; simp]
      · simp [Set.indicator_of_notMem (mt hm.mp hξ), Set.indicator_of_notMem hξ]
    have := congrArg Complex.im hconj; simp only [Complex.conj_im] at this; linarith
  have hre : (∫ ξ in B₁, (cWt ξ : ℂ) * (Ahat (A i) ξ * starRingEnd ℂ (Ahat (D.indicator (e α)) ξ))).re =
      ∫ ξ in B₁, cWt ξ * (Ahat (D.indicator (e α)) ξ * starRingEnd ℂ (Ahat (A i) ξ)).re := by
    rw [show (∫ ξ in B₁, (cWt ξ : ℂ) * (Ahat (A i) ξ * starRingEnd ℂ (Ahat (D.indicator (e α)) ξ))).re =
        ∫ ξ in B₁, ((cWt ξ : ℂ) * (Ahat (A i) ξ * starRingEnd ℂ (Ahat (D.indicator (e α)) ξ))).re from
      (Complex.reCLM.integral_comp_comm hci).symm]
    refine setIntegral_congr_fun hB_m fun ξ _ => ?_
    rw [Complex.re_ofReal_mul]; congr 1
    rw [show Ahat (A i) ξ * starRingEnd ℂ (Ahat (D.indicator (e α)) ξ) =
      starRingEnd ℂ (Ahat (D.indicator (e α)) ξ * starRingEnd ℂ (Ahat (A i) ξ)) by simp [mul_comm]]
    exact Complex.conj_re _
  have hpull : ∫ ξ in B₁, (cWt ξ : ℂ) * (Ahat (A i) ξ * starRingEnd ℂ (((Real.sqrt (μ α))⁻¹ : ℂ) * Ahat (D.indicator (e α)) ξ)) =
      (((Real.sqrt (μ α))⁻¹ : ℝ) : ℂ) * ∫ ξ in B₁, (cWt ξ : ℂ) * (Ahat (A i) ξ * starRingEnd ℂ (Ahat (D.indicator (e α)) ξ)) := by
    rw [← integral_const_mul]; refine setIntegral_congr_fun hB_m fun ξ _ => ?_
    simp [map_mul, Complex.conj_ofReal]; ring
  rw [hpull]
  have hval : ∫ ξ in B₁, (cWt ξ : ℂ) * (Ahat (A i) ξ * starRingEnd ℂ (Ahat (D.indicator (e α)) ξ)) =
      ((∫ ξ in B₁, cWt ξ * (Ahat (D.indicator (e α)) ξ * starRingEnd ℂ (Ahat (A i) ξ)).re : ℝ) : ℂ) :=
    Complex.ext (by simp [hre]) (by simp [him0])
  rw [hval]; push_cast; ring

private theorem section_bq_bound {m N : ℕ} {ι : Type*} [DecidableEq ι]
    {D : Set (EuclideanSpace ℝ (Fin m))}
    (T : Matrix (Fin N) (Fin N) ℝ) (hT : T.IsHermitian) (hspec : ∀ i, |hT.eigenvalues i| < 1)
    (A : Fin N → EuclideanSpace ℝ (Fin m) → ℝ)
    (e : ι → Lp ℝ 2 (volume.restrict D)) (μ : ι → ℝ)
    (hμ_bd : ∀ α, 0 < μ α ∧ μ α ≤ 1)
    (F : Finset ι)
    (hbessel_G_le_CQ : ∀ u : Fin N → ℝ,
      ∑ α ∈ F, gFun (μ α) * (u ⬝ᵥ (fun i => (Real.sqrt (μ α))⁻¹ * ∫ y in D, e α y * cFun (A i) y)) ^ 2 ≤
      u ⬝ᵥ (Matrix.of fun i j => ∫ y in Dᶜ, cFun (A i) y * cFun (A j) y).mulVec u) :
    let M := matM T hT
    let q := matQ T hT
    let b := bWMat (matM_isHermitian T hT)
    let vVec : ι → Fin N → ℝ := fun α i => (Real.sqrt (μ α))⁻¹ * ∫ y in D, e α y * cFun (A i) y
    let gramCQ : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i j => ∫ y in Dᶜ, cFun (A i) y * cFun (A j) y
    normACQ2 A D + ∑ α ∈ F, gFun (μ α) * (vVec α ⬝ᵥ (b * b * (q * q)).mulVec (vVec α)) ≤
      2 * omegaC * (q * gramCQ).trace +
      betaG * ∑ α ∈ F, gFun (μ α) * (vVec α ⬝ᵥ (q + gammaG • (q * q)).mulVec (vVec α)) := by
  intro M q b vVec gramCQ
  have hM : M.IsHermitian := matM_isHermitian T hT
  have hM_ge1 : ∀ i, 1 ≤ hM.eigenvalues i := matM_eigenvalues_ge_one T hT hspec
  have hM_sym : Mᵀ = M := (symMatFun_isSymm _ hT).eq

  have hpt : ∀ α ∈ F, gFun (μ α) * (vVec α ⬝ᵥ (b * b * (q * q)).mulVec (vVec α)) ≤
      gFun (μ α) * (vVec α ⬝ᵥ (omegaC • M - 1).mulVec (vVec α)) +
      betaG * (gFun (μ α) * (vVec α ⬝ᵥ (q + gammaG • (q * q)).mulVec (vVec α))) := fun α _ => by
    have h := (bWMat_sq_q_sq_le hM hM_ge1).dotProduct_mulVec_nonneg (vVec α)
    have hq_def : q = (1 / 2 : ℝ) • M := rfl
    rw [hq_def]
    simp only [star_trivial, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec,
      dotProduct_sub, dotProduct_add, dotProduct_smul, smul_eq_mul] at h ⊢
    have hg_nn : 0 ≤ gFun (μ α) := gFun_nonneg (hμ_bd α).1.le (hμ_bd α).2
    have h2 : vVec α ⬝ᵥ (b * b * (((1 / 2 : ℝ) • M) * ((1 / 2 : ℝ) • M))).mulVec (vVec α) ≤
        omegaC * (vVec α ⬝ᵥ M.mulVec (vVec α)) - vVec α ⬝ᵥ (1 : Matrix (Fin N) (Fin N) ℝ).mulVec (vVec α) +
        betaG * ((1 / 2 : ℝ) * (vVec α ⬝ᵥ M.mulVec (vVec α)) + gammaG * (vVec α ⬝ᵥ (((1 / 2 : ℝ) • M) * ((1 / 2 : ℝ) • M)).mulVec (vVec α))) := by
      simp only [Matrix.one_mulVec] at h ⊢
      linarith
    have := mul_le_mul_of_nonneg_left h2 hg_nn
    linarith
  have hsum1 := Finset.sum_le_sum hpt
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum1
  -- Spectral expand `P := omegaC • M - 1 ⪰ 0` and apply `hbessel_G_le_CQ` to each eigenvector!
  set Pmat : Matrix (Fin N) (Fin N) ℝ := omegaC • M - 1
  have hP_herm : Pmat.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    simp [Pmat, hM_sym]
  have hP_eig_nn : ∀ k, 0 ≤ hP_herm.eigenvalues k := fun k => by
    have hP_psd : Pmat.PosSemidef := by
      dsimp only [Pmat]
      rw [show (1 : Matrix (Fin N) (Fin N) ℝ) = symMatFun (fun _ => 1) M hM by rw [symMatFun_const, one_smul],
        show omegaC • M = symMatFun (fun t => omegaC * t) M hM by
          conv_lhs => rw [← symMatFun_id M hM]; rw [symMatFun_smul]
          exact symMatFun_congr hM fun _ => by simp, symMatFun_sub]
      exact symMatFun_posSemidef_of_nonneg _ hM fun j => by
        have := hM_ge1 j; unfold omegaC; linarith
    exact hP_psd.eigenvalues_nonneg k
  have hspec_P : ∀ v : Fin N → ℝ, v ⬝ᵥ Pmat.mulVec v =
      ∑ k : Fin N, hP_herm.eigenvalues k * (hP_herm.eigenvectorBasis k ⬝ᵥ v) ^ 2 := fun v => by
    have h := hP_herm.spectral_theorem
    have : Pmat = (hP_herm.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ) *
        Matrix.diagonal hP_herm.eigenvalues * (hP_herm.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ)ᵀ := by
      simpa [Matrix.star_eq_conjTranspose, Unitary.conjStarAlgAut_apply] using h
    conv_lhs => rw [this]
    set U := (hP_herm.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ)
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose]
    simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Matrix.diagonal_apply,
      ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hev : ∀ j, U j k = hP_herm.eigenvectorBasis k j := fun j => rfl
    simp_rw [hev]; ring
  have htr_P : (Pmat * gramCQ).trace =
      ∑ k : Fin N, hP_herm.eigenvalues k * (hP_herm.eigenvectorBasis k ⬝ᵥ gramCQ.mulVec (hP_herm.eigenvectorBasis k)) := by
    have h := hP_herm.spectral_theorem
    have : Pmat = (hP_herm.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ) *
        Matrix.diagonal hP_herm.eigenvalues * (hP_herm.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ)ᵀ := by
      simpa [Matrix.star_eq_conjTranspose, Unitary.conjStarAlgAut_apply] using h
    conv_lhs => rw [this]
    set U := (hP_herm.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ)
    calc (U * Matrix.diagonal hP_herm.eigenvalues * Uᵀ * gramCQ).trace
        = (Matrix.diagonal hP_herm.eigenvalues * (Uᵀ * gramCQ * U)).trace := by
            rw [show U * Matrix.diagonal hP_herm.eigenvalues * Uᵀ * gramCQ =
              U * (Matrix.diagonal hP_herm.eigenvalues * (Uᵀ * gramCQ)) by simp only [Matrix.mul_assoc],
              Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
      _ = ∑ k, hP_herm.eigenvalues k * (Uᵀ * gramCQ * U) k k := by
            unfold Matrix.trace Matrix.diag; simp [Matrix.diagonal_mul]
      _ = _ := Finset.sum_congr rfl fun k _ => by
            congr 1; simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec,
              Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
              change U i k * gramCQ i j * U j k = U i k * (gramCQ i j * U j k); ring
  have hP_le : ∑ α ∈ F, gFun (μ α) * (vVec α ⬝ᵥ Pmat.mulVec (vVec α)) ≤ (Pmat * gramCQ).trace := by
    simp_rw [hspec_P, Finset.mul_sum]
    rw [Finset.sum_comm, htr_P]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [show ∑ α ∈ F, gFun (μ α) * (hP_herm.eigenvalues k * (hP_herm.eigenvectorBasis k ⬝ᵥ vVec α) ^ 2) =
      hP_herm.eigenvalues k * ∑ α ∈ F, gFun (μ α) * (hP_herm.eigenvectorBasis k ⬝ᵥ vVec α) ^ 2 by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring]
    exact mul_le_mul_of_nonneg_left (hbessel_G_le_CQ _) (hP_eig_nn k)
  have htr_exp : (Pmat * gramCQ).trace = 2 * omegaC * (q * gramCQ).trace - normACQ2 A D := by
    dsimp only [Pmat]
    rw [Matrix.sub_mul, Matrix.trace_sub, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
      Matrix.one_mul, show M = (2 : ℝ) • q by dsimp only [M, q, matQ]; simp [smul_smul],
      Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    have : gramCQ.trace = normACQ2 A D := by
      unfold Matrix.trace Matrix.diag gramCQ normACQ2; simp [sq]
    linarith
  linarith

private theorem section_ineq_combine {t_lhs t_rhs t_PCQ t_mix t_tr t_xGF t_vGF t_H0 t_xsq t_xFsq t_vsq t_GFsq
    t_Alow t_V t_xKlow t_xFlow t_GFlow t_xKmix t_S t_U t_Kmix t_Bmix c_o c_b c_g c_a c_k : ℝ}
    (hRHS : t_PCQ + t_mix - 2 * c_o * t_tr - c_b * t_xGF - c_b * c_g * (t_vGF + t_H0 / 2) + t_xsq + 2 * t_vsq ≤ t_rhs)
    (hx : t_xsq = t_xFsq + c_b * t_xGF - c_b * c_a * t_H0 - (c_b ^ 2 / 4) * t_GFsq)
    (hv : c_b * c_g * t_vGF - (c_b ^ 2 * c_g ^ 2 / 8) * t_GFsq ≤ 2 * t_vsq)
    (hxKDC : 2 * t_tr = t_xKlow + 2 * t_xKmix)
    (hlowF : t_xKlow = t_xFlow + (c_b / 2) * t_GFlow)
    (hGFDC : t_GFlow = 2 * (t_S - t_H0))
    (hcost : -(c_o * c_b * (t_S - t_H0)) - c_b * (c_a + c_g / 2) * t_H0 - c_b ^ 2 * (1 / 4 + c_g ^ 2 / 8) * t_GFsq ≥ -(c_o * c_b) * t_V)
    (hPCQ : t_PCQ = t_Alow + t_V) (hκ : c_k * t_V ≤ (1 - c_o * c_b) * t_V)
    (hlow : -t_U ≤ t_Alow - c_o * t_xFlow + t_xFsq)
    (hmix : t_Kmix - t_Bmix ≤ c_k * t_V + t_mix - 2 * c_o * t_xKmix)
    (hcomp : t_lhs ≤ -t_U + t_Kmix - t_Bmix) : t_lhs ≤ t_rhs := by
  have h1 : t_PCQ + t_mix - c_o * (t_xFlow + c_b * (t_S - t_H0) + 2 * t_xKmix) + t_xFsq -
      c_b * (c_a + c_g / 2) * t_H0 - c_b ^ 2 * (1 / 4 + c_g ^ 2 / 8) * t_GFsq ≤ t_rhs := by
    have htr_eq : 2 * c_o * t_tr = c_o * (t_xFlow + c_b * (t_S - t_H0) + 2 * t_xKmix) := by
      rw [show 2 * c_o * t_tr = c_o * (2 * t_tr) by ring, hxKDC, hlowF, hGFDC]; ring
    calc _ = t_PCQ + t_mix - 2 * c_o * t_tr - c_b * t_xGF - c_b * c_g * (t_vGF + t_H0 / 2) +
              (t_xFsq + c_b * t_xGF - c_b * c_a * t_H0 - (c_b ^ 2 / 4) * t_GFsq) +
              (c_b * c_g * t_vGF - (c_b ^ 2 * c_g ^ 2 / 8) * t_GFsq) := by rw [htr_eq]; ring
      _ ≤ t_PCQ + t_mix - 2 * c_o * t_tr - c_b * t_xGF - c_b * c_g * (t_vGF + t_H0 / 2) +
              t_xsq + 2 * t_vsq := by rw [hx]; exact add_le_add le_rfl hv
      _ ≤ t_rhs := hRHS
  have h2 : t_lhs ≤ t_PCQ + t_mix - c_o * (t_xFlow + c_b * (t_S - t_H0) + 2 * t_xKmix) + t_xFsq -
      c_b * (c_a + c_g / 2) * t_H0 - c_b ^ 2 * (1 / 4 + c_g ^ 2 / 8) * t_GFsq := by
    calc t_lhs ≤ -t_U + (t_Kmix - t_Bmix) := by linarith [hcomp]
      _ ≤ (t_Alow - c_o * t_xFlow + t_xFsq) + (c_k * t_V + t_mix - 2 * c_o * t_xKmix) := add_le_add hlow hmix
      _ ≤ (t_Alow - c_o * t_xFlow + t_xFsq) + ((1 - c_o * c_b) * t_V + t_mix - 2 * c_o * t_xKmix) := by linarith [hκ]
      _ = t_PCQ + t_mix - c_o * t_xFlow - 2 * c_o * t_xKmix + t_xFsq - (c_o * c_b) * t_V := by rw [hPCQ]; ring
      _ ≤ t_PCQ + t_mix - c_o * t_xFlow - 2 * c_o * t_xKmix + t_xFsq +
            (-(c_o * c_b * (t_S - t_H0)) - c_b * (c_a + c_g / 2) * t_H0 - c_b ^ 2 * (1 / 4 + c_g ^ 2 / 8) * t_GFsq) := by
            linarith [hcost]
      _ = _ := by ring
  exact h2.trans h1

private theorem section_low_pt {m : ℕ} {D : Set (EuclideanSpace ℝ (Fin m))}
    (hD : MeasurableSet D) (hD_fin : volume D < ⊤)
    (xF : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℂ)
    (hxF_cont : Continuous (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) => xF p.1 p.2))
    (hLow_int : IntegrableOn (fun p => uIntegrand_pair p * ‖chiHat D (p.1 - p.2)‖ ^ 2)
      (Metric.ball 0 1 ×ˢ Metric.ball 0 1) volume) :
    -(((2 * Real.pi) ^ m)⁻¹ ^ 2 * ∫ p in Metric.ball 0 1 ×ˢ Metric.ball 0 1, uIntegrand_pair p * ‖chiHat D (p.1 - p.2)‖ ^ 2) ≤
    (((2 * Real.pi) ^ m)⁻¹ ^ 2 * (1 / 2 : ℝ) * ∫ p in Metric.ball 0 1 ×ˢ Metric.ball 0 1, (cWt p.1 - cWt p.2) ^ 2 * ‖chiHat D (p.1 - p.2)‖ ^ 2) -
    omegaC * (((2 * Real.pi) ^ m)⁻¹ ^ 2 * ∫ p in Metric.ball 0 1 ×ˢ Metric.ball 0 1, (cWt p.1 - cWt p.2) ^ 2 * (xF p.1 p.2 * starRingEnd ℂ (chiHat D (p.1 - p.2))).re) +
    (((2 * Real.pi) ^ m)⁻¹ ^ 2 * ∫ p in Metric.ball 0 1 ×ˢ Metric.ball 0 1, cWt p.1 * cWt p.2 * ‖xF p.1 p.2 - (alphaC : ℂ) * chiHat D (p.1 - p.2)‖ ^ 2) := by
  let c_m : ℝ := ((2 * Real.pi) ^ m)⁻¹
  let B₁ : Set (EuclideanSpace ℝ (Fin m)) := Metric.ball 0 1
  change -(c_m ^ 2 * ∫ p in B₁ ×ˢ B₁, uIntegrand_pair p * ‖chiHat D (p.1 - p.2)‖ ^ 2) ≤
    (c_m ^ 2 * (1 / 2 : ℝ) * ∫ p in B₁ ×ˢ B₁, (cWt p.1 - cWt p.2) ^ 2 * ‖chiHat D (p.1 - p.2)‖ ^ 2) -
    omegaC * (c_m ^ 2 * ∫ p in B₁ ×ˢ B₁, (cWt p.1 - cWt p.2) ^ 2 * (xF p.1 p.2 * starRingEnd ℂ (chiHat D (p.1 - p.2))).re) +
    (c_m ^ 2 * ∫ p in B₁ ×ˢ B₁, cWt p.1 * cWt p.2 * ‖xF p.1 p.2 - (alphaC : ℂ) * chiHat D (p.1 - p.2)‖ ^ 2)
  have hB_m : MeasurableSet B₁ := Metric.isOpen_ball.measurableSet
  have hc_int_B1 : ∀ (f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) → ℝ), Continuous f →
      IntegrableOn f (B₁ ×ˢ B₁) volume := fun f hf =>
    (hf.continuousOn.integrableOn_compact ((isCompact_closedBall 0 1).prod (isCompact_closedBall 0 1))).mono_set
      (Set.prod_mono Metric.ball_subset_closedBall Metric.ball_subset_closedBall)
  have hi_1 : IntegrableOn (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) =>
      (cWt p.1 - cWt p.2) ^ 2 * ‖chiHat D (p.1 - p.2)‖ ^ 2) (B₁ ×ˢ B₁) volume :=
    hc_int_B1 _ ((((cWt_continuous.comp continuous_fst).sub (cWt_continuous.comp continuous_snd)).pow 2).mul
      (((chiHat_continuous hD hD_fin).comp (continuous_fst.sub continuous_snd)).norm.pow 2))
  have hi_2 : IntegrableOn (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) =>
      (cWt p.1 - cWt p.2) ^ 2 * (xF p.1 p.2 * starRingEnd ℂ (chiHat D (p.1 - p.2))).re) (B₁ ×ˢ B₁) volume :=
    hc_int_B1 _ ((((cWt_continuous.comp continuous_fst).sub (cWt_continuous.comp continuous_snd)).pow 2).mul
      (Complex.continuous_re.comp (hxF_cont.mul
        (Complex.continuous_conj.comp ((chiHat_continuous hD hD_fin).comp (continuous_fst.sub continuous_snd))))))
  have hi_3 : IntegrableOn (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) =>
      cWt p.1 * cWt p.2 * ‖xF p.1 p.2 - (alphaC : ℂ) * chiHat D (p.1 - p.2)‖ ^ 2) (B₁ ×ˢ B₁) volume :=
    hc_int_B1 _ (((cWt_continuous.comp continuous_fst).mul (cWt_continuous.comp continuous_snd)).mul
      ((hxF_cont.sub (((chiHat_continuous hD hD_fin).comp (continuous_fst.sub continuous_snd)).const_mul (alphaC : ℂ))).norm.pow 2))
  have hi_1m : IntegrableOn (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) =>
      (1 / 2 : ℝ) * ((cWt p.1 - cWt p.2) ^ 2 * ‖chiHat D (p.1 - p.2)‖ ^ 2)) (B₁ ×ˢ B₁) volume := hi_1.const_mul _
  have hi_2m : IntegrableOn (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) =>
      omegaC * ((cWt p.1 - cWt p.2) ^ 2 * (xF p.1 p.2 * starRingEnd ℂ (chiHat D (p.1 - p.2))).re)) (B₁ ×ˢ B₁) volume := hi_2.const_mul _
  have hi_12 : IntegrableOn (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) =>
      (1 / 2 : ℝ) * ((cWt p.1 - cWt p.2) ^ 2 * ‖chiHat D (p.1 - p.2)‖ ^ 2) -
        omegaC * ((cWt p.1 - cWt p.2) ^ 2 * (xF p.1 p.2 * starRingEnd ℂ (chiHat D (p.1 - p.2))).re)) (B₁ ×ˢ B₁) volume := hi_1m.sub hi_2m
  have hpt : ∫ p in B₁ ×ˢ B₁, -(uIntegrand_pair p * ‖chiHat D (p.1 - p.2)‖ ^ 2) ≤
      ∫ p in B₁ ×ˢ B₁,
        ((1 / 2 : ℝ) * ((cWt p.1 - cWt p.2) ^ 2 * ‖chiHat D (p.1 - p.2)‖ ^ 2) -
          omegaC * ((cWt p.1 - cWt p.2) ^ 2 * (xF p.1 p.2 * starRingEnd ℂ (chiHat D (p.1 - p.2))).re)) +
        cWt p.1 * cWt p.2 * ‖xF p.1 p.2 - (alphaC : ℂ) * chiHat D (p.1 - p.2)‖ ^ 2 :=
    setIntegral_mono_on hLow_int.neg (hi_12.add hi_3) (hB_m.prod hB_m) fun p ⟨h1, h2⟩ => by
      have ha : 0 < cWt p.1 := Real.sqrt_pos.mpr (lt_max_of_lt_left (by
        have : ‖p.1‖ < 1 := by simpa [B₁, Metric.mem_ball] using h1
        nlinarith [norm_nonneg p.1]))
      have hb : 0 < cWt p.2 := Real.sqrt_pos.mpr (lt_max_of_lt_left (by
        have : ‖p.2‖ < 1 := by simpa [B₁, Metric.mem_ball] using h2
        nlinarith [norm_nonneg p.2]))
      have h := low_low_pointwise_ge (v := (cWt p.1 - cWt p.2) ^ 2 / 2) ha hb (xF p.1 p.2) (chiHat D (p.1 - p.2))
      dsimp only [uIntegrand_pair]; linarith
  rw [integral_neg, integral_add hi_12 hi_3, integral_sub hi_1m hi_2m,
    integral_const_mul, integral_const_mul] at hpt
  have := mul_le_mul_of_nonneg_left hpt (sq_nonneg c_m)
  linarith

set_option maxHeartbeats 400000 in
/-- **Proposition `prop:section` (unconditional section inequality):**
for `m ≥ 1`, measurable `D ⊆ ℝ^m` of finite measure, symmetric `T` with `|λ_i(T)| < 1`,
and `A_i ∈ L¹ ∩ L²` supported in `D` with `sWt * Ahat (A_i) ∈ L²`,
```
  gammaC * (((2π)^m)⁻¹ * sectionRem m D)
    ≤ normPC2 m D - normAC2 A + normAS2 A + normKA2 T hT A - normfACP2 T hT A D.
``` -/
theorem section_ineq {m N : ℕ} (hm : 1 ≤ m)
    (D : Set (EuclideanSpace ℝ (Fin m))) (hD : MeasurableSet D) (hD_fin : volume D < ⊤)
    (T : Matrix (Fin N) (Fin N) ℝ) (hT : T.IsHermitian) (hspec : ∀ i, |hT.eigenvalues i| < 1)
    (A : Fin N → EuclideanSpace ℝ (Fin m) → ℝ)
    (hA : ∀ i, Integrable (A i) volume) (hA2 : ∀ i, MemLp (A i) 2 volume)
    (hAS : ∀ i, MemLp (fun ξ => (sWt ξ : ℂ) * Ahat (A i) ξ) 2 volume)
    (hsupp : ∀ i, ∀ y, y ∉ D → A i y = 0) :
    gammaC * (((2 * Real.pi) ^ m)⁻¹ * sectionRem m D) ≤
      normPC2 m D - normAC2 A + normAS2 A + normKA2 T hT A - normfACP2 T hT A D := by
  by_cases hN0 : N = 0
  · subst hN0
    simpa [normAC2, normAS2, normKA2, normfACP2, Matrix.trace, Matrix.diag] using
      sectionRem_le_normPC2 hm hD hD_fin
  set c_m : ℝ := ((2 * Real.pi) ^ m)⁻¹
  have hc_pos : 0 < c_m := by positivity [Real.pi_pos]
  set B₁ : Set (EuclideanSpace ℝ (Fin m)) := Metric.ball 0 1
  have hB_m : MeasurableSet B₁ := Metric.isOpen_ball.measurableSet
  have hB_fin : volume B₁ < ⊤ := measure_ball_lt_top
  let μD : Measure (EuclideanSpace ℝ (Fin m)) := volume.restrict D
  haveI : IsFiniteMeasure μD := ⟨by simp [μD, hD_fin]⟩
  set M := matM T hT
  have hM : M.IsHermitian := matM_isHermitian T hT
  have hM_ge1 : ∀ i, 1 ≤ hM.eigenvalues i := matM_eigenvalues_ge_one T hT hspec
  set q := matQ T hT
  set K := Kmat T hT A
  set b := bWMat hM
  have hM_sym : Mᵀ = M := (symMatFun_isSymm _ hT).eq
  have hq_sym : qᵀ = q := by unfold q matQ; rw [Matrix.transpose_smul, hM_sym]
  have hb_sym : bᵀ = b := (symMatFun_isSymm _ hM).eq
  have hK_sym : Kᵀ = K := (Kmat_isSymm T hT A).eq
  have hqb_comm : q * b = b * q := by
    have hq_eq : q = symMatFun (fun t => t / 2) M hM := by
      change (1 / 2 : ℝ) • M = _
      conv_lhs => rw [← symMatFun_id M hM]
      rw [symMatFun_smul]; exact symMatFun_congr hM fun _ => by simp [id]; ring
    rw [hq_eq]; unfold b bWMat; rw [symMatFun_mul, symMatFun_mul]
    exact symMatFun_congr hM fun _ => mul_comm _ _
  have hbq_sym : (b * q)ᵀ = b * q := by rw [Matrix.transpose_mul, hq_sym, hb_sym, hqb_comm]
  have hA_neg : ∀ i ξ, Ahat (A i) (-ξ) = starRingEnd ℂ (Ahat (A i) ξ) := fun i ξ => by
    unfold Ahat fourierBar; rw [← integral_conj]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    dsimp only; rw [map_mul, Complex.conj_ofReal, inner_neg_left, ← Complex.exp_conj]
    congr 2; simp [map_mul, Complex.conj_I, Complex.conj_ofReal]
  have hchi_neg : ∀ δ, chiHat D (-δ) = starRingEnd ℂ (chiHat D δ) := fun δ => by
    unfold chiHat fourierBar; rw [← integral_conj]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    by_cases hz : z ∈ D
    · simp only [Set.indicator_of_mem hz, map_mul, map_one, inner_neg_left, ← Complex.exp_conj]
      congr 2; simp [map_mul, Complex.conj_I, Complex.conj_ofReal]
    · simp [Set.indicator_of_notMem hz]
  have hchi_bd : ∀ δ, ‖chiHat D δ‖ ≤ (volume D).toReal := fun δ => by
    unfold chiHat
    have := Ahat_norm_le ((integrableOn_const (hs := hD_fin.ne) (C := (1 : ℝ))).integrable_indicator hD) δ
    refine (by
      have h1 := norm_integral_le_integral_norm (μ := volume)
        (fun y => Complex.exp (-Complex.I * (inner ℝ δ y : ℂ)) * D.indicator (fun _ => (1 : ℂ)) y)
      calc ‖∫ y, Complex.exp (-Complex.I * (inner ℝ δ y : ℂ)) * D.indicator (fun _ => (1 : ℂ)) y‖
          ≤ ∫ y, ‖Complex.exp (-Complex.I * (inner ℝ δ y : ℂ)) * D.indicator (fun _ => (1 : ℂ)) y‖ := h1
        _ = ∫ y, D.indicator (fun _ => (1 : ℝ)) y := integral_congr_ae (Eventually.of_forall fun y => by
              dsimp only; rw [norm_mul, norm_exp_neg_I_mul, one_mul]; by_cases hy : y ∈ D <;> simp [Set.indicator, hy])
        _ = (volume D).toReal := by rw [integral_indicator hD]; simp [Measure.real_def])
  have hA_L2 : ∀ i, MemLp (Ahat (A i)) 2 volume := fun i => by
    have hft := fourierL2_ae_eq_fourierIntegral (Complex.ofRealCLM.integrable_comp (hA i))
      (Complex.ofRealCLM.comp_memLp' (hA2 i))
    have hL2 := Lp.memLp (Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin m)) ℂ
      ((Complex.ofRealCLM.comp_memLp' (hA2 i)).toLp _))
    have hc : (2 * Real.pi : ℝ) ≠ 0 := by positivity [Real.pi_pos]
    have hsm : MemLp (fun ξ => 𝓕 (fun y => (A i y : ℂ)) ((2 * Real.pi)⁻¹ • ξ)) 2 volume :=
      memLp_two_comp_smul (hL2.ae_eq hft) (inv_ne_zero hc)
    exact hsm.ae_eq (Eventually.of_forall fun ξ => (fourierBar_eq_fourierIntegral _ ξ).symm)
  -- Step 1: `sFun i` via `exists_real_inv_fourier` for `g_i(ξ) = sWt ξ * Ahat (A i) ξ`.
  have hsFun_ex : ∀ i : Fin N, ∃ h : EuclideanSpace ℝ (Fin m) → ℝ,
      MemLp h 2 volume ∧
      ∫ y, h y ^ 2 = c_m * ∫ ξ, sWt ξ ^ 2 * ‖Ahat (A i) ξ‖ ^ 2 ∧
      (∀ f : EuclideanSpace ℝ (Fin m) → ℝ, Integrable f volume → MemLp f 2 volume →
        ∫ y, h y * f y = c_m * ∫ ξ, sWt ξ * (starRingEnd ℂ (Ahat (A i) ξ) * Ahat f ξ).re) ∧
      (∀ (g₂ : EuclideanSpace ℝ (Fin m) → ℂ), Integrable g₂ volume → MemLp g₂ 2 volume →
        (∀ ξ, ξ ∉ B₁ → g₂ ξ = 0) →
        ∀ f : EuclideanSpace ℝ (Fin m) → ℝ, MemLp f 2 volume →
          (∀ y, (f y : ℂ) = c_m * fourierBar g₂ (-y)) →
          ∫ y, h y * f y = 0) := fun i => by
    obtain ⟨h, h2, hsq, hin, horth⟩ := exists_real_inv_fourier (fun ξ => (sWt ξ : ℂ) * Ahat (A i) ξ) (hAS i)
      (fun ξ => by
        have hs_neg : sWt (-ξ) = sWt ξ := by unfold sWt; simp
        simp [hs_neg, hA_neg i ξ])
    refine ⟨h, h2, ?_, ?_, ?_⟩
    · rw [hsq]; congr 1; refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
      dsimp only
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sWt_nonneg _), mul_pow]
    · intro f hf1 hf2; rw [hin f hf1 hf2]; congr 1
      refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
      dsimp only
      rw [map_mul, Complex.conj_ofReal, mul_assoc, Complex.re_ofReal_mul]
    · intro g₂ hg2_1 hg2_2 hsupp_g f hf2 hrel
      refine horth g₂ hg2_1 hg2_2 (fun ξ => ?_) f hf2 hrel
      by_cases hξ : ξ ∈ B₁
      · left; have hs0 : sWt ξ = 0 := by
          unfold sWt; rw [max_eq_right (by
            have hlt : ‖ξ‖ < 1 := by simpa [B₁, Metric.mem_ball, dist_zero_right] using hξ
            nlinarith [hlt, norm_nonneg ξ]), Real.sqrt_zero]
        simp [hs0]
      · right; exact hsupp_g ξ hξ
  choose sFun hsFun2 hsFun_sq hsFun_in hsFun_orth using hsFun_ex
  have hsum_sFun_sq : ∑ i : Fin N, ∫ y, sFun i y ^ 2 = normAS2 A := by
    unfold normAS2; simp_rw [hsFun_sq, ← Finset.mul_sum]; rfl
  have hsFun_A_in : ∀ i j, ∫ y in D, sFun i y * A j y = gramS1 A i j := fun i j => by
    have heq : ∫ y in D, sFun i y * A j y = ∫ y, sFun i y * A j y := by
      rw [← integral_indicator hD]; refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      by_cases hy : y ∈ D
      · simp [Set.indicator_of_mem hy]
      · simp [Set.indicator_of_notMem hy, hsupp j y hy]
    rw [heq, hsFun_in i (A j) (hA j) (hA2 j)]; unfold gramS1; simp only [Matrix.of_apply]
    congr 1; refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    dsimp only; congr 1
    rw [show starRingEnd ℂ (Ahat (A i) ξ) * Ahat (A j) ξ =
      starRingEnd ℂ (Ahat (A i) ξ * starRingEnd ℂ (Ahat (A j) ξ)) by simp]
    exact Complex.conj_re _
  have hsFun_lCheck : ∀ (i : Fin N) (f : Lp ℝ 2 μD),
      ∫ y, sFun i y * lCheckFun f y = 0 :=
    fun i f => section_sFun_lCheck hD hD_fin (sFun i) (hsFun_orth i) f
  -- Step 2: `mat_anti_KM1`, `mat_anti_KM2`, `bWMat_Kb_add_bK_ge` paired with `gramS1 A ⪰ 0`.
  have hS1_psd := gramS1_posSemidef A hA hA2 hAS
  have hanti : ((K * b + b * K) - (omegaC ^ 2 / betaC) • (q * gramC A * q)).PosSemidef := by
    have hG_psd := gramC_posSemidef A hA
    have hG_h : (gramC A).IsHermitian := hG_psd.isHermitian
    set S : Matrix (Fin N) (Fin N) ℝ := symMatFun Real.sqrt (gramC A) hG_h
    have hS_sym : Sᵀ = S := (symMatFun_isSymm _ hG_h).eq
    have hSS : S * S = gramC A := by
      rw [symMatFun_mul]
      exact (symMatFun_congr hG_h fun i => Real.mul_self_sqrt (hG_psd.eigenvalues_nonneg i)).trans
        (symMatFun_id _ hG_h)
    set Z : Matrix (Fin N) (Fin N) ℝ := q * S
    have hZZ : Z * Zᵀ = q * gramC A * q := by
      dsimp only [Z]
      rw [Matrix.transpose_mul, hS_sym, hq_sym, Matrix.mul_assoc, ← Matrix.mul_assoc S S q, hSS, Matrix.mul_assoc]
    have h := bWMat_Kb_add_bK_ge (Z := Z) hM hM_ge1
      (by rw [hZZ]; exact mat_anti_KM1 T hT hspec A hA)
      (by rw [hZZ]; exact mat_anti_KM2 T hT hspec A hA)
    rwa [hZZ] at h
  have htr_ge : (omegaC ^ 2 / betaC) * (q * gramC A * q * gramS1 A).trace ≤
      2 * (b * K * gramS1 A).trace := by
    have h := trace_mul_nonneg_of_posSemidef hanti hS1_psd
    rw [Matrix.sub_mul, Matrix.trace_sub, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
      Matrix.add_mul, Matrix.trace_add] at h
    have hsym_tr : (K * b * gramS1 A).trace = (b * K * gramS1 A).trace := by
      have ht := Matrix.trace_transpose (K * b * gramS1 A)
      rw [Matrix.transpose_mul, Matrix.transpose_mul, (gramS1_isSymm A).eq, hb_sym, hK_sym] at ht
      rw [← ht, Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
    linarith
  -- Express `tr(q * gramC A * q * gramS1 A)` as `c_m² ∬_{B₁ × B₁ᶜ} cWt ξ sWt ζ ‖xKer ξ ζ‖²`.
  have hxKer_mixed_eq := section_xKer_mixed_eq hD hD_fin T hT A hA hA2 hAS hA_L2 hA_neg
  -- Step 3: Split `2 tr(b K gramS1 A) = 2 ⟨b E_0, A S P⟩ + 2 ⟨b q A C P, A S P⟩` and apply `b² ⪯ (2/3) I`.
  let E0 (i : Fin N) (y : EuclideanSpace ℝ (Fin m)) : ℝ :=
    (∑ j, K i j * A j y) - ∑ l, q i l * cFun (A l) y
  let fAC (i : Fin N) (y : EuclideanSpace ℝ (Fin m)) : ℝ :=
    ∑ j, (b * q) i j * cFun (A j) y
  have hfAC_L2_D : ∀ i, MemLp (fAC i) 2 μD := fun i => by
    have hbd : ∀ j, ∃ M : ℝ, ∀ y, |cFun (A j) y| ≤ M := fun j => cFun_bounded (hA j)
    choose Mf hMf using hbd
    exact MemLp.of_bound
      (continuous_finsetSum _ fun j _ => continuous_const.mul (cFun_continuous (hA j))).aestronglyMeasurable
      (∑ j, |(b * q) i j| * max (Mf j) 0)
      (Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs]
        exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left ((hMf j y).trans (le_max_left _ _)) (abs_nonneg _)))
  have hE0_L2_D : ∀ i, MemLp (E0 i) 2 μD := fun i => by
    have h1 : MemLp (fun y => ∑ j, K i j * A j y) 2 μD := by
      have : ∀ t : Finset (Fin N), MemLp (fun y => ∑ j ∈ t, K i j * A j y) 2 μD := fun t => by
        classical induction t using Finset.induction_on with
        | empty => simp
        | @insert a u ha ih =>
          exact MemLp.ae_eq (Eventually.of_forall fun y => (Finset.sum_insert (f := fun j => K i j * A j y) ha).symm)
            ((((hA2 a).mono_measure Measure.restrict_le_self).const_mul _).add ih)
      exact this Finset.univ
    have h2 : MemLp (fun y => ∑ l, q i l * cFun (A l) y) 2 μD := by
      choose Mf hMf using fun l => cFun_bounded (hA l)
      exact MemLp.of_bound
        (continuous_finsetSum _ fun l _ => continuous_const.mul (cFun_continuous (hA l))).aestronglyMeasurable
        (∑ l, |q i l| * max (Mf l) 0)
        (Eventually.of_forall fun y => by
          rw [Real.norm_eq_abs]
          exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_left ((hMf l y).trans (le_max_left _ _)) (abs_nonneg _)))
    exact h1.sub h2
  have hsplit_tr : 2 * (b * K * gramS1 A).trace =
      (2 * ∑ i : Fin N, ∫ y in D, (∑ l, b i l * E0 l y) * sFun i y) +
      (2 * ∑ i : Fin N, ∫ y in D, fAC i y * sFun i y) := by
    rw [← mul_add, ← Finset.sum_add_distrib]; congr 1
    have htr_eq : (b * K * gramS1 A).trace = ∑ i : Fin N, ∑ j : Fin N, (b * K) i j * gramS1 A i j := by
      unfold Matrix.trace Matrix.diag; simp only [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [(gramS1_isSymm A).apply i j]
    rw [htr_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi_E0 : IntegrableOn (fun y => (∑ l, b i l * E0 l y) * sFun i y) D volume := by
      have hm : MemLp (fun y => ∑ l, b i l * E0 l y) 2 μD := by
        have : ∀ t : Finset (Fin N), MemLp (fun y => ∑ l ∈ t, b i l * E0 l y) 2 μD := fun t => by
          classical induction t using Finset.induction_on with
          | empty => simp
          | @insert a u ha ih =>
            exact MemLp.ae_eq (Eventually.of_forall fun y => (Finset.sum_insert (f := fun l => b i l * E0 l y) ha).symm)
              (((hE0_L2_D a).const_mul _).add ih)
        exact this Finset.univ
      exact hm.integrable_mul ((hsFun2 i).mono_measure Measure.restrict_le_self)
    have hi_fAC : IntegrableOn (fun y => fAC i y * sFun i y) D volume :=
      (hfAC_L2_D i).integrable_mul ((hsFun2 i).mono_measure Measure.restrict_le_self)
    rw [← integral_add hi_E0 hi_fAC]
    have hpt : (fun y => (∑ l, b i l * E0 l y) * sFun i y + fAC i y * sFun i y) =
        fun y => ∑ j, (b * K) i j * (sFun i y * A j y) := funext fun y => by
      dsimp only [E0, fAC]
      have : (∑ l, b i l * (∑ j, K l j * A j y - ∑ r, q l r * cFun (A r) y)) +
          ∑ r, (b * q) i r * cFun (A r) y = ∑ j, (b * K) i j * A j y := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
        rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun l j => b i l * (K l j * A j y)),
          Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun l r => b i l * (q l r * cFun (A r) y))]
        simp only [Matrix.mul_apply, Finset.sum_mul, mul_assoc]; ring
      rw [← add_mul, this, Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [hpt, integral_finsetSum (s := Finset.univ) (f := fun j y => (b * K) i j * (sFun i y * A j y)) fun j _ =>
      (((hsFun2 i).mono_measure Measure.restrict_le_self).integrable_mul
        ((hA2 j).mono_measure Measure.restrict_le_self)).const_mul _]
    exact Finset.sum_congr rfl fun j _ => by rw [integral_const_mul, hsFun_A_in i j]
  -- `2 ⟨b E_0, A S P⟩ ≤ normE02 + (2/3) ∑_i ∫_D (sFun i)²`
  have hE0_bound := section_E0_bound hD hD_fin T hT hspec A hA sFun hsFun2 hE0_L2_D
  -- Step 4: Spectral decomposition of `lKerOp` and `bHat` orthonormality!
  obtain ⟨ι, e, μ, he_orth, hμ_bd, heig, _, hker_zero⟩ := exists_lKerOp_eigenbasis hD hD_fin
  classical
  have hlCheck_ex : ∀ α : ι,
      MemLp (lCheckFun (e α)) 2 volume ∧
      (∀ β : ι, ∫ y, lCheckFun (e α) y * lCheckFun (e β) y = if α = β then μ α else 0) ∧
      (∀ i : Fin N, ∫ y, sFun i y * lCheckFun (e α) y = 0) ∧
      (lCheckFun (e α) =ᵐ[μD] fun y => μ α * e α y) := by
    intro α
    have ⟨h2, _⟩ := lCheckFun_memLp_and_inner hD hD_fin (e α) (e α)
    refine ⟨h2, fun β => ?_, fun i => hsFun_lCheck i (e α), ?_⟩
    · rw [(lCheckFun_memLp_and_inner hD hD_fin (e α) (e β)).2, heig β,
        inner_smul_right, orthonormal_iff_ite.mp he_orth α β]
      by_cases h : α = β <;> simp [h]
    · -- `lCheckFun (e α)|_D = lKerOp (e α) = μ α • e α` a.e. on `D`!
      have hk := kernOp_coeFn hD_fin (fun p => lKer m p.1 p.2) (lKer_continuous m)
        (((2 * Real.pi) ^ m)⁻¹ * unitBallVolume m)
        (mul_nonneg (inv_nonneg.mpr (pow_nonneg (mul_nonneg zero_le_two Real.pi_pos.le) _))
          (by unfold unitBallVolume; exact ENNReal.toReal_nonneg))
        (lKer_abs_le m) (e α)
      have he_eq : (lKerOp hD_fin (e α) : EuclideanSpace ℝ (Fin m) → ℝ) =ᵐ[μD] fun y => μ α * e α y := by
        rw [heig α]; exact (Lp.coeFn_smul (μ α) (e α)).mono fun y hy => by simpa [Pi.smul_apply] using hy
      filter_upwards [hk, he_eq] with y hy1 hy2
      exact hy1.symm.trans hy2
  -- Parseval for `fAC i` on `L²(D)`: `HasSum (fun α => ⟪e α, fAC_i⟫ * ⟪e α, sFun_i⟫) (∫_D fAC i * sFun i)`.
  have hparseval_fAC : ∀ i : Fin N,
      HasSum (fun α : ι => (∫ y in D, e α y * fAC i y) * (∫ y in D, e α y * sFun i y))
        (∫ y in D, fAC i y * sFun i y) :=
    fun i => section_parseval_fAC hD hD_fin T hT A hA sFun hsFun2 e he_orth hker_zero i
  -- Choose finite `F : Finset ι` approximating `2 ∑_i ∫_D fAC i * sFun i` within any `ε > 0`!
  apply le_of_forall_pos_le_add; intro ε hε
  have hF_ex : ∃ F : Finset ι,
      2 * ∑ i : Fin N, ∫ y in D, fAC i y * sFun i y ≤
        2 * ∑ i : Fin N, ∑ α ∈ F, (∫ y in D, e α y * fAC i y) * (∫ y in D, e α y * sFun i y) + ε := by
    have htot := hasSum_sum (s := Finset.univ) fun i (_ : i ∈ Finset.univ) => hparseval_fAC i
    have htend : Tendsto (fun F : Finset ι =>
        2 * ∑ α ∈ F, ∑ i : Fin N, (∫ y in D, e α y * fAC i y) * (∫ y in D, e α y * sFun i y))
        atTop (𝓝 (2 * ∑ i : Fin N, ∫ y in D, fAC i y * sFun i y)) :=
      htot.const_mul 2
    obtain ⟨F, hF⟩ := (htend.eventually (Ioo_mem_nhds
      (sub_lt_self _ hε) (lt_add_of_pos_right _ hε))).exists
    refine ⟨F, ?_⟩
    have h1 := hF.1
    rw [Finset.sum_comm] at h1
    linarith
  obtain ⟨F, hF_approx⟩ := hF_ex
  -- Apply `W_finite_ineq` to each `sFun i` on `F`!
  have hW_sum : 2 * ∑ i : Fin N, ∑ α ∈ F, (∫ y in D, e α y * fAC i y) * (∫ y in D, e α y * sFun i y) ≤
      (normAS2 A - (2 / 3 : ℝ) * ∑ i : Fin N, ∫ y in D, sFun i y ^ 2) +
      ∑ α ∈ F, ∑ i : Fin N, (3 * (1 - μ α) / (1 + 2 * μ α)) * (∫ y in D, e α y * fAC i y) ^ 2 := by
    have hi : ∀ i : Fin N,
        2 * ∑ α ∈ F, (∫ y in D, e α y * fAC i y) * (∫ y in D, e α y * sFun i y) ≤
        ((∫ y, sFun i y ^ 2) - (2 / 3 : ℝ) * ∫ y in D, sFun i y ^ 2) +
        ∑ α ∈ F, (3 * (1 - μ α) / (1 + 2 * μ α)) * (∫ y in D, e α y * fAC i y) ^ 2 := fun i =>
      W_finite_ineq hD hD_fin e μ he_orth hμ_bd (sFun i) (hsFun2 i)
        (fun α => lCheckFun (e α)) (fun α => (hlCheck_ex α).1)
        (fun α => (hlCheck_ex α).2.2.1 i) (fun α β => (hlCheck_ex α).2.1 β)
        (fun α => (hlCheck_ex α).2.2.2) F (fun α => ∫ y in D, e α y * fAC i y)
    have hs := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hi i
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, hsum_sFun_sq] at hs
    exact hs.trans_eq (by congr 1; exact Finset.sum_comm)
  -- Define `bHat α ξ := (√(μ α))⁻¹ * Ahat (D.indicator (e α)) ξ` and `v α i := c_m ∫_{B₁} cWt ξ (Ahat (A i) ξ * conj(bHat α ξ)).re`.
  let bHat (α : ι) (ξ : EuclideanSpace ℝ (Fin m)) : ℂ :=
    ((Real.sqrt (μ α))⁻¹ : ℂ) * Ahat (D.indicator (e α)) ξ
  have hbHat_orth : ∀ α β : ι,
      c_m * ∫ ξ in B₁, bHat α ξ * starRingEnd ℂ (bHat β ξ) = if α = β then 1 else 0 :=
    fun α β => section_bHat_orth hD hD_fin e μ he_orth hμ_bd heig α β
  have hbHat_neg : ∀ α ξ, bHat α (-ξ) = starRingEnd ℂ (bHat α ξ) := fun α ξ => by
    dsimp only [bHat]; simp only [map_mul, map_inv₀, Complex.conj_ofReal]; congr 1
    unfold Ahat fourierBar; rw [← integral_conj]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    by_cases hz : z ∈ D
    · simp only [Set.indicator_of_mem hz, map_mul, Complex.conj_ofReal, inner_neg_left, ← Complex.exp_conj]
      congr 2; simp [map_mul, Complex.conj_I, Complex.conj_ofReal]
    · simp [Set.indicator_of_notMem hz]
  let vVec (α : ι) (i : Fin N) : ℝ :=
    (Real.sqrt (μ α))⁻¹ * ∫ y in D, e α y * cFun (A i) y
  have hvVec_fourier : ∀ α i, (vVec α i : ℂ) =
      (c_m : ℂ) * ∫ ξ in B₁, (cWt ξ : ℂ) * (Ahat (A i) ξ * starRingEnd ℂ (bHat α ξ)) :=
    fun α i => section_vVec_fourier hD hD_fin A hA hA_neg e μ α i
  have hfAC_eq_v : ∀ α i, ∫ y in D, e α y * fAC i y = Real.sqrt (μ α) * ((b * q).mulVec (vVec α)) i := fun α i => by
    dsimp only [fAC, Matrix.mulVec, dotProduct, vVec]
    rw [show (fun y => e α y * ∑ j, (b * q) i j * cFun (A j) y) =
      fun y => ∑ j, (b * q) i j * (e α y * cFun (A j) y) by
        ext y; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring,
      integral_finsetSum _ fun j _ => (by
        obtain ⟨Mf, hMf⟩ := cFun_bounded (hA j)
        exact (((Lp.memLp (e α)).integrable one_le_two).norm.const_mul Mf).mono'
          ((Lp.aestronglyMeasurable (e α)).mul (cFun_continuous (hA j)).aestronglyMeasurable)
          (Eventually.of_forall fun y => by
            dsimp only [Pi.mul_apply]
            rw [norm_mul, Real.norm_eq_abs, mul_comm Mf]
            exact mul_le_mul_of_nonneg_left (hMf y) (abs_nonneg _)) |>.const_mul _)]
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul]
    have hne : Real.sqrt (μ α) ≠ 0 := (Real.sqrt_pos.mpr (hμ_bd α).1).ne'
    field_simp [hne]
  have hg_quad_eq : ∀ α : ι,
      ∑ i : Fin N, (3 * (1 - μ α) / (1 + 2 * μ α)) * (∫ y in D, e α y * fAC i y) ^ 2 =
      gFun (μ α) * (vVec α ⬝ᵥ (b * b * (q * q)).mulVec (vVec α)) := fun α => by
    have h1 : ∀ i, (∫ y in D, e α y * fAC i y) ^ 2 = μ α * ((b * q).mulVec (vVec α) i) ^ 2 := fun i => by
      rw [hfAC_eq_v α i, mul_pow, Real.sq_sqrt (hμ_bd α).1.le]
    simp_rw [h1, ← Finset.mul_sum]
    have hsum_eq : ∑ i : Fin N, ((b * q).mulVec (vVec α) i) ^ 2 =
        vVec α ⬝ᵥ (b * b * (q * q)).mulVec (vVec α) := by
      have : ∑ i : Fin N, ((b * q).mulVec (vVec α) i) ^ 2 =
          ((b * q).mulVec (vVec α)) ⬝ᵥ ((b * q).mulVec (vVec α)) := by
        simp only [dotProduct, sq]
      rw [this, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hbq_sym,
        Matrix.mulVec_mulVec,
        show (b * q) * (b * q) = b * b * (q * q) by
          calc (b * q) * (b * q) = b * (q * b) * q := by simp only [Matrix.mul_assoc]
            _ = b * b * (q * q) := by rw [hqb_comm]; simp only [Matrix.mul_assoc]]
      exact dotProduct_comm _ _
    rw [hsum_eq]; unfold gFun; ring
  -- Step 5: Define `GF`, `D1F`, and apply `bWMat_sq_q_sq_le` + `gFun_le_one_sub` + `G ≤ I - R`!
  let GF (ξ ζ : EuclideanSpace ℝ (Fin m)) : ℂ :=
    ∑ α ∈ F, (gFun (μ α) : ℂ) * bHat α ξ * starRingEnd ℂ (bHat α ζ)
  let gramCQ : Matrix (Fin N) (Fin N) ℝ :=
    Matrix.of fun i j => ∫ y in Dᶜ, cFun (A i) y * cFun (A j) y
  have hgramCQ_sym : gramCQ.IsSymm := by
    ext i j; simp [gramCQ, mul_comm]
  have hgramCQ_psd : gramCQ.PosSemidef := by
    refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr
      ⟨by simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hgramCQ_sym.eq, fun u => ?_⟩
    have hci : ∀ i, MemLp (cFun (A i)) 2 volume := fun i => cFun_memLp (hA i)
    have hpt : (fun y => (∑ i, u i * cFun (A i) y) ^ 2) =
        fun y => ∑ i, ∑ j, u i * u j * (cFun (A i) y * cFun (A j) y) := funext fun y => by
      rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    simp only [dotProduct, Matrix.mulVec, star_trivial, gramCQ, Matrix.of_apply]
    have heq : ∑ i, u i * ∑ j, (∫ y in Dᶜ, cFun (A i) y * cFun (A j) y) * u j =
        ∫ y in Dᶜ, (∑ i, u i * cFun (A i) y) ^ 2 := by
      symm; rw [hpt, integral_finsetSum (s := Finset.univ)
        (f := fun i y => ∑ j, u i * u j * (cFun (A i) y * cFun (A j) y))
        fun i _ => integrable_finsetSum _ fun j _ =>
          (((hci i).mono_measure Measure.restrict_le_self).integrable_mul
            ((hci j).mono_measure Measure.restrict_le_self)).const_mul _]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_finsetSum (s := Finset.univ)
        (f := fun j y => u i * u j * (cFun (A i) y * cFun (A j) y))
        fun j _ =>
          (((hci i).mono_measure Measure.restrict_le_self).integrable_mul
            ((hci j).mono_measure Measure.restrict_le_self)).const_mul _, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [integral_const_mul]; ring
    rw [heq]; exact setIntegral_nonneg hD.compl fun _ _ => sq_nonneg _
  have hbessel_G_le_CQ := section_bessel_G_le_CQ hD hD_fin A hA e μ he_orth hμ_bd (fun α => ⟨(hlCheck_ex α).1, (hlCheck_ex α).2.1, (hlCheck_ex α).2.2.2⟩) F
  -- Combine `bWMat_sq_q_sq_le` + `hbessel_G_le_CQ`!
  have hbq_bound := section_bq_bound T hT hspec A e μ hμ_bd F hbessel_G_le_CQ
  -- Step 6: Combine `section_reserve` + Steps 2–5, shift `xKer` and `vKer` by `GF`!
  have hres := section_reserve D hD hD_fin T hT hspec A hA hA2 hsupp
  -- Assemble the `G_F`-shifted kernel lower bound (`eq:kernelbound` with `GF`):
  let xF (ξ ζ : EuclideanSpace ℝ (Fin m)) : ℂ := xKer T hT A ξ ζ - ((betaG / 2 : ℝ) : ℂ) * GF ξ ζ
  have hGF_neg : ∀ ξ ζ, GF (-ξ) (-ζ) = starRingEnd ℂ (GF ξ ζ) := fun ξ ζ => by
    dsimp only [GF]; simp [map_sum, map_mul, Complex.conj_ofReal, hbHat_neg]
  have hGF_sym : ∀ ξ ζ, GF ζ ξ = starRingEnd ℂ (GF ξ ζ) := fun ξ ζ => by
    dsimp only [GF]; simp only [map_sum, map_mul, Complex.conj_ofReal, starRingEnd_self_apply]
    exact Finset.sum_congr rfl fun _ _ => by ring
  -- Pointwise inner products of `GF` with `xKer`, `vKer`, `H_0`, `D_C`, and `‖GF‖²`!
  have hI_ex : ∀ α : ι,
      0 ≤ c_m * ∫ ξ in B₁, cSqWt ξ * ‖bHat α ξ‖ ^ 2 := fun α =>
    mul_nonneg hc_pos.le (setIntegral_nonneg hB_m fun _ _ => mul_nonneg (cSqWt_nonneg _) (sq_nonneg _))
  -- Exact Bessel bound on `B₁ᶜ` for `∑_{α ∈ F} μ_α (1 - μ_α) * (c_m ∫_{B₁} cSqWt ξ * ‖bHat α ξ‖²)`!
  have hbessel_R_minus_Rsq := section_bessel_R_minus_Rsq hD hD_fin e μ he_orth hμ_bd (fun α => ⟨(hlCheck_ex α).1, (hlCheck_ex α).2.1, (hlCheck_ex α).2.2.2⟩) hbHat_orth F
  -- Steps 6–7: `GF` inner products, square completion, pointwise minimization, and `Fint_pair_integral_eq`!
  have hGF_int_prod : IntegrableOn (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) =>
      ‖GF p.1 p.2‖ ^ 2) (B₁ ×ˢ B₁) volume := by
    have hc : Continuous (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) => ‖GF p.1 p.2‖ ^ 2) :=
      ((continuous_finsetSum _ fun α _ =>
        (continuous_const.mul ((Ahat_continuous (integrable_indicator_of_lp hD hD_fin (e α))).comp continuous_fst |>.const_mul _)).mul
          (Complex.continuous_conj.comp ((Ahat_continuous (integrable_indicator_of_lp hD hD_fin (e α))).comp continuous_snd |>.const_mul _))).norm.pow 2)
    exact (hc.continuousOn.integrableOn_compact ((isCompact_closedBall 0 1).prod (isCompact_closedBall 0 1))).mono_set
      (Set.prod_mono Metric.ball_subset_closedBall Metric.ball_subset_closedBall)
  have hGF_cont : Continuous (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) => GF p.1 p.2) :=
    continuous_finsetSum _ fun α _ =>
      (continuous_const.mul ((Ahat_continuous (integrable_indicator_of_lp hD hD_fin (e α))).comp continuous_fst |>.const_mul _)).mul
        (Complex.continuous_conj.comp ((Ahat_continuous (integrable_indicator_of_lp hD hD_fin (e α))).comp continuous_snd |>.const_mul _))
  have hxKer_cont : Continuous (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) => xKer T hT A p.1 p.2) :=
    continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      (continuous_const.mul ((Ahat_continuous (hA i)).comp continuous_fst)).mul
        (Complex.continuous_conj.comp ((Ahat_continuous (hA j)).comp continuous_snd))
  have hvKer_cont : Continuous (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) => vKer T hT A D p.1 p.2) :=
    (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      (continuous_const.mul ((Ahat_continuous (hA i)).comp continuous_fst)).mul
        (Complex.continuous_conj.comp ((Ahat_continuous (hA j)).comp continuous_snd))).sub
      (((chiHat_continuous hD hD_fin).comp (continuous_fst.sub continuous_snd)).div_const 2)
  have hc_int_B1 : ∀ (f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) → ℝ), Continuous f →
      IntegrableOn f (B₁ ×ˢ B₁) volume := fun f hf =>
    (hf.continuousOn.integrableOn_compact ((isCompact_closedBall 0 1).prod (isCompact_closedBall 0 1))).mono_set
      (Set.prod_mono Metric.ball_subset_closedBall Metric.ball_subset_closedBall)
  have hvol_BB : (volume : Measure (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m))).restrict (B₁ ×ˢ B₁) =
      (volume.restrict B₁).prod (volume.restrict B₁) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  have hvol_BBc : (volume : Measure (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m))).restrict (B₁ ×ˢ B₁ᶜ) =
      (volume.restrict B₁).prod (volume.restrict B₁ᶜ) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  set H0D1 : ℝ := c_m ^ 2 * ∫ p in B₁ ×ˢ B₁, cWt p.1 * cWt p.2 * (chiHat D (p.1 - p.2) * starRingEnd ℂ (GF p.1 p.2)).re
  set xGF : ℝ := c_m ^ 2 * ∫ p in B₁ ×ˢ B₁, cWt p.1 * cWt p.2 * (xKer T hT A p.1 p.2 * starRingEnd ℂ (GF p.1 p.2)).re
  set vGF : ℝ := c_m ^ 2 * ∫ p in B₁ ×ˢ B₁, cWt p.1 * cWt p.2 * (vKer T hT A D p.1 p.2 * starRingEnd ℂ (GF p.1 p.2)).re
  set GFsq : ℝ := c_m ^ 2 * ∫ p in B₁ ×ˢ B₁, cWt p.1 * cWt p.2 * ‖GF p.1 p.2‖ ^ 2
  have ⟨hH0D1_nn, hxGF_eq, hvGF_eq, hGFsq_le⟩ := section_GF_quad_facts hD hD_fin T hT A hA e μ hμ_bd F hbHat_orth hvVec_fourier
  -- Commutator identity for `GF` on `B₁ × B₁`: `⟨GF, D_C⟩_{B₁²} = 2 (∑_{α ∈ F} gFun (μ α) * μ α * I_α - H0D1)`.
  have hGF_DC := section_GF_DC hD hD_fin e μ hμ_bd (fun α => ⟨(hlCheck_ex α).1, (hlCheck_ex α).2.1, (hlCheck_ex α).2.2.2⟩) F hchi_neg
  -- Exact identity `2 * (q * gramCQ).trace = ⟨xKer, D_C⟩`!
  have hxKer_DC := section_xKer_DC hD hD_fin T hT A hA hA2 hsupp hA_neg hchi_neg
  -- Combine Steps 2–6: shift `xKer → xF = xKer - (betaG / 2) * GF` and `vKer → vKer - (betaG * gammaG / 4) * GF`!
  have hRHS_comb :
      normPCQ2 m D
        + (omegaC ^ 2 / betaC) * (c_m ^ 2 * ∫ p in B₁ ×ˢ B₁ᶜ, cWt p.1 * sWt p.2 * ‖xKer T hT A p.1 p.2‖ ^ 2)
        - 2 * omegaC * (q * gramCQ).trace
        - betaG * xGF
        - betaG * gammaG * (vGF + H0D1 / 2)
        + (c_m ^ 2 * ∫ p in B₁ ×ˢ B₁, cWt p.1 * cWt p.2 * ‖xKer T hT A p.1 p.2 - (alphaC : ℂ) * chiHat D (p.1 - p.2)‖ ^ 2)
        + 2 * (c_m ^ 2 * ∫ p in B₁ ×ˢ B₁, cWt p.1 * cWt p.2 * ‖vKer T hT A D p.1 p.2‖ ^ 2) ≤
      normPC2 m D - normAC2 A + normAS2 A + normKA2 T hT A - normfACP2 T hT A D + ε := by
    have hsum_g : ∑ α ∈ F, gFun (μ α) * (vVec α ⬝ᵥ (b * b * (q * q)).mulVec (vVec α)) =
        ∑ α ∈ F, ∑ i : Fin N, (3 * (1 - μ α) / (1 + 2 * μ α)) * (∫ y in D, e α y * fAC i y) ^ 2 :=
      Finset.sum_congr rfl fun α _ => (hg_quad_eq α).symm
    have hq_add : ∑ α ∈ F, gFun (μ α) * (vVec α ⬝ᵥ (q + gammaG • (q * q)).mulVec (vVec α)) =
        xGF + gammaG * (vGF + H0D1 / 2) := by
      have hv_add : vGF + H0D1 / 2 = ∑ α ∈ F, gFun (μ α) * (vVec α ⬝ᵥ (q * q).mulVec (vVec α)) := by
        dsimp only [vGF, H0D1, GF, bHat, c_m, B₁] at hvGF_eq ⊢
        linarith [hvGF_eq]
      have hx_eq' : xGF = ∑ α ∈ F, gFun (μ α) * (vVec α ⬝ᵥ q.mulVec (vVec α)) := hxGF_eq
      rw [hx_eq', hv_add, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun α _ => ?_
      simp only [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]; ring
    have hxKer_mixed_eq' : (q * gramC A * q * gramS1 A).trace =
        c_m ^ 2 * ∫ p in B₁ ×ˢ B₁ᶜ, cWt p.1 * sWt p.2 * ‖xKer T hT A p.1 p.2‖ ^ 2 := by
      exact hxKer_mixed_eq.symm
    have htr_ge' : (omegaC ^ 2 / betaC) * (c_m ^ 2 * ∫ p in B₁ ×ˢ B₁ᶜ, cWt p.1 * sWt p.2 * ‖xKer T hT A p.1 p.2‖ ^ 2) ≤
        2 * (b * K * gramS1 A).trace := by
      rw [← hxKer_mixed_eq']; exact htr_ge
    have hbq_bound' : normACQ2 A D + ∑ α ∈ F, gFun (μ α) * (vVec α ⬝ᵥ (b * b * (q * q)).mulVec (vVec α)) ≤
        2 * omegaC * (q * gramCQ).trace + betaG * ∑ α ∈ F, gFun (μ α) * (vVec α ⬝ᵥ (q + gammaG • (q * q)).mulVec (vVec α)) :=
      hbq_bound
    rw [hsum_g, hq_add] at hbq_bound'
    have hres' :
        (normPCQ2 m D - normACQ2 A D + normAS2 A + normE02 T hT A D
          + c_m ^ 2 * ∫ p in B₁ ×ˢ B₁, cWt p.1 * cWt p.2 * ‖xKer T hT A p.1 p.2 - (alphaC : ℂ) * chiHat D (p.1 - p.2)‖ ^ 2)
          + 2 * (c_m ^ 2 * ∫ p in B₁ ×ˢ B₁, cWt p.1 * cWt p.2 * ‖vKer T hT A D p.1 p.2‖ ^ 2) ≤
        normPC2 m D - normAC2 A + normAS2 A + normKA2 T hT A - normfACP2 T hT A D := by
      dsimp only [c_m, B₁]; rw [← mul_assoc]; exact hres
    have hE0_bound' :
        2 * ∑ i : Fin N, ∫ y in D, (∑ l, b i l * E0 l y) * sFun i y ≤
        normE02 T hT A D + (2 / 3 : ℝ) * ∑ i : Fin N, ∫ y in D, sFun i y ^ 2 := hE0_bound
    have hA1 : (omegaC ^ 2 / betaC) * (c_m ^ 2 * ∫ p in B₁ ×ˢ B₁ᶜ, cWt p.1 * sWt p.2 * ‖xKer T hT A p.1 p.2‖ ^ 2) +
        normACQ2 A D ≤
        normE02 T hT A D + normAS2 A + 2 * omegaC * (q * gramCQ).trace +
        betaG * (xGF + gammaG * (vGF + H0D1 / 2)) + ε := by
      have s1 := add_le_add hE0_bound' (hF_approx.trans (add_le_add hW_sum le_rfl))
      have s2 := (htr_ge'.trans_eq hsplit_tr).trans s1
      have s3 := add_le_add s2 hbq_bound'
      have s4 :
          (omegaC ^ 2 / betaC) * (c_m ^ 2 * ∫ p in B₁ ×ˢ B₁ᶜ, cWt p.1 * sWt p.2 * ‖xKer T hT A p.1 p.2‖ ^ 2) + normACQ2 A D ≤
          (normE02 T hT A D + normAS2 A + 2 * omegaC * (q * gramCQ).trace +
            betaG * (xGF + gammaG * (vGF + H0D1 / 2)) + ε) := by
        linarith [s3]
      exact s4
    rw [mul_add, ← mul_assoc betaG gammaG] at hA1
    have hsum := add_le_add hres' hA1
    rw [← sub_nonneg] at hsum ⊢
    convert hsum using 1; ring
  -- Expand the two shifted squares on `B₁ × B₁`!
  have hx_shift :
      c_m ^ 2 * ∫ p in B₁ ×ˢ B₁, cWt p.1 * cWt p.2 * ‖xKer T hT A p.1 p.2 - (alphaC : ℂ) * chiHat D (p.1 - p.2)‖ ^ 2 =
      (c_m ^ 2 * ∫ p in B₁ ×ˢ B₁, cWt p.1 * cWt p.2 * ‖xF p.1 p.2 - (alphaC : ℂ) * chiHat D (p.1 - p.2)‖ ^ 2) +
      betaG * xGF - betaG * alphaC * H0D1 - (betaG ^ 2 / 4) * GFsq := by
    have hpt : ∀ p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m),
        cWt p.1 * cWt p.2 * ‖xKer T hT A p.1 p.2 - (alphaC : ℂ) * chiHat D (p.1 - p.2)‖ ^ 2 =
        ((cWt p.1 * cWt p.2 * ‖xF p.1 p.2 - (alphaC : ℂ) * chiHat D (p.1 - p.2)‖ ^ 2 +
          betaG * (cWt p.1 * cWt p.2 * (xKer T hT A p.1 p.2 * starRingEnd ℂ (GF p.1 p.2)).re)) -
          betaG * alphaC * (cWt p.1 * cWt p.2 * (chiHat D (p.1 - p.2) * starRingEnd ℂ (GF p.1 p.2)).re)) -
          (betaG ^ 2 / 4) * (cWt p.1 * cWt p.2 * ‖GF p.1 p.2‖ ^ 2) := fun p => by
      dsimp only [xF]
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
      ring
    rw [show (∫ p in B₁ ×ˢ B₁, _) = ∫ p in B₁ ×ˢ B₁, _ from setIntegral_congr_fun (hB_m.prod hB_m) fun p _ => hpt p]
    have hi1 : IntegrableOn (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) =>
        cWt p.1 * cWt p.2 * ‖xF p.1 p.2 - (alphaC : ℂ) * chiHat D (p.1 - p.2)‖ ^ 2) (B₁ ×ˢ B₁) volume :=
      hc_int_B1 _ (((cWt_continuous.comp continuous_fst).mul (cWt_continuous.comp continuous_snd)).mul
        (((hxKer_cont.sub (hGF_cont.const_mul ((betaG / 2 : ℝ) : ℂ))).sub
          (((chiHat_continuous hD hD_fin).comp (continuous_fst.sub continuous_snd)).const_mul (alphaC : ℂ))).norm.pow 2))
    have hi2 : IntegrableOn (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) =>
        betaG * (cWt p.1 * cWt p.2 * (xKer T hT A p.1 p.2 * starRingEnd ℂ (GF p.1 p.2)).re)) (B₁ ×ˢ B₁) volume :=
      (hc_int_B1 _ (((cWt_continuous.comp continuous_fst).mul (cWt_continuous.comp continuous_snd)).mul
        (Complex.continuous_re.comp (hxKer_cont.mul (Complex.continuous_conj.comp hGF_cont))))).const_mul betaG
    have hi3 : IntegrableOn (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) =>
        betaG * alphaC * (cWt p.1 * cWt p.2 * (chiHat D (p.1 - p.2) * starRingEnd ℂ (GF p.1 p.2)).re)) (B₁ ×ˢ B₁) volume :=
      (hc_int_B1 _ (((cWt_continuous.comp continuous_fst).mul (cWt_continuous.comp continuous_snd)).mul
        (Complex.continuous_re.comp (((chiHat_continuous hD hD_fin).comp (continuous_fst.sub continuous_snd)).mul (Complex.continuous_conj.comp hGF_cont))))).const_mul (betaG * alphaC)
    have hi4 : IntegrableOn (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) =>
        (betaG ^ 2 / 4) * (cWt p.1 * cWt p.2 * ‖GF p.1 p.2‖ ^ 2)) (B₁ ×ˢ B₁) volume :=
      (hc_int_B1 _ (((cWt_continuous.comp continuous_fst).mul (cWt_continuous.comp continuous_snd)).mul (hGF_cont.norm.pow 2))).const_mul (betaG ^ 2 / 4)
    have hi12 : IntegrableOn (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) =>
        cWt p.1 * cWt p.2 * ‖xF p.1 p.2 - (alphaC : ℂ) * chiHat D (p.1 - p.2)‖ ^ 2 +
          betaG * (cWt p.1 * cWt p.2 * (xKer T hT A p.1 p.2 * starRingEnd ℂ (GF p.1 p.2)).re)) (B₁ ×ˢ B₁) volume :=
      hi1.add hi2
    have hi123 : IntegrableOn (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) =>
        (cWt p.1 * cWt p.2 * ‖xF p.1 p.2 - (alphaC : ℂ) * chiHat D (p.1 - p.2)‖ ^ 2 +
          betaG * (cWt p.1 * cWt p.2 * (xKer T hT A p.1 p.2 * starRingEnd ℂ (GF p.1 p.2)).re)) -
          betaG * alphaC * (cWt p.1 * cWt p.2 * (chiHat D (p.1 - p.2) * starRingEnd ℂ (GF p.1 p.2)).re)) (B₁ ×ˢ B₁) volume :=
      hi12.sub hi3
    rw [integral_sub hi123 hi4, integral_sub hi12 hi3, integral_add hi1 hi2,
      integral_const_mul, integral_const_mul, integral_const_mul]
    dsimp only [xGF, H0D1, GFsq]; ring
  have hv_shift :
      betaG * gammaG * vGF - (betaG ^ 2 * gammaG ^ 2 / 8) * GFsq ≤
      2 * (c_m ^ 2 * ∫ p in B₁ ×ˢ B₁, cWt p.1 * cWt p.2 * ‖vKer T hT A D p.1 p.2‖ ^ 2) := by
    have hnn : 0 ≤ 2 * (c_m ^ 2 * ∫ p in B₁ ×ˢ B₁, cWt p.1 * cWt p.2 * ‖vKer T hT A D p.1 p.2 - ((betaG * gammaG / 4 : ℝ) : ℂ) * GF p.1 p.2‖ ^ 2) :=
      mul_nonneg (by norm_num) (mul_nonneg (sq_nonneg _) (setIntegral_nonneg (hB_m.prod hB_m) fun _ _ =>
        mul_nonneg (mul_nonneg (cWt_nonneg _) (cWt_nonneg _)) (sq_nonneg _)))
    have hpt : ∀ p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m),
        2 * (cWt p.1 * cWt p.2 * ‖vKer T hT A D p.1 p.2‖ ^ 2) =
        (2 * (cWt p.1 * cWt p.2 * ‖vKer T hT A D p.1 p.2 - ((betaG * gammaG / 4 : ℝ) : ℂ) * GF p.1 p.2‖ ^ 2) +
          betaG * gammaG * (cWt p.1 * cWt p.2 * (vKer T hT A D p.1 p.2 * starRingEnd ℂ (GF p.1 p.2)).re)) -
          (betaG ^ 2 * gammaG ^ 2 / 8) * (cWt p.1 * cWt p.2 * ‖GF p.1 p.2‖ ^ 2) := fun p => by
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
      ring
    have hi1 : IntegrableOn (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) =>
        2 * (cWt p.1 * cWt p.2 * ‖vKer T hT A D p.1 p.2 - ((betaG * gammaG / 4 : ℝ) : ℂ) * GF p.1 p.2‖ ^ 2)) (B₁ ×ˢ B₁) volume :=
      (hc_int_B1 _ (((cWt_continuous.comp continuous_fst).mul (cWt_continuous.comp continuous_snd)).mul
        ((hvKer_cont.sub (hGF_cont.const_mul ((betaG * gammaG / 4 : ℝ) : ℂ))).norm.pow 2))).const_mul 2
    have hi2 : IntegrableOn (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) =>
        betaG * gammaG * (cWt p.1 * cWt p.2 * (vKer T hT A D p.1 p.2 * starRingEnd ℂ (GF p.1 p.2)).re)) (B₁ ×ˢ B₁) volume :=
      (hc_int_B1 _ (((cWt_continuous.comp continuous_fst).mul (cWt_continuous.comp continuous_snd)).mul
        (Complex.continuous_re.comp (hvKer_cont.mul (Complex.continuous_conj.comp hGF_cont))))).const_mul (betaG * gammaG)
    have hi3 : IntegrableOn (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) =>
        (betaG ^ 2 * gammaG ^ 2 / 8) * (cWt p.1 * cWt p.2 * ‖GF p.1 p.2‖ ^ 2)) (B₁ ×ˢ B₁) volume :=
      (hc_int_B1 _ (((cWt_continuous.comp continuous_fst).mul (cWt_continuous.comp continuous_snd)).mul (hGF_cont.norm.pow 2))).const_mul (betaG ^ 2 * gammaG ^ 2 / 8)
    have hi12 : IntegrableOn (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) =>
        2 * (cWt p.1 * cWt p.2 * ‖vKer T hT A D p.1 p.2 - ((betaG * gammaG / 4 : ℝ) : ℂ) * GF p.1 p.2‖ ^ 2) +
          betaG * gammaG * (cWt p.1 * cWt p.2 * (vKer T hT A D p.1 p.2 * starRingEnd ℂ (GF p.1 p.2)).re)) (B₁ ×ˢ B₁) volume :=
      hi1.add hi2
    have heq : 2 * (c_m ^ 2 * ∫ p in B₁ ×ˢ B₁, cWt p.1 * cWt p.2 * ‖vKer T hT A D p.1 p.2‖ ^ 2) =
        2 * (c_m ^ 2 * ∫ p in B₁ ×ˢ B₁, cWt p.1 * cWt p.2 * ‖vKer T hT A D p.1 p.2 - ((betaG * gammaG / 4 : ℝ) : ℂ) * GF p.1 p.2‖ ^ 2) +
        betaG * gammaG * vGF - (betaG ^ 2 * gammaG ^ 2 / 8) * GFsq := by
      rw [show 2 * (c_m ^ 2 * ∫ p in B₁ ×ˢ B₁, cWt p.1 * cWt p.2 * ‖vKer T hT A D p.1 p.2‖ ^ 2) =
        c_m ^ 2 * ∫ p in B₁ ×ˢ B₁, 2 * (cWt p.1 * cWt p.2 * ‖vKer T hT A D p.1 p.2‖ ^ 2) by
          rw [integral_const_mul]; ring,
        setIntegral_congr_fun (hB_m.prod hB_m) fun p _ => hpt p,
        integral_sub hi12 hi3, integral_add hi1 hi2,
        integral_const_mul, integral_const_mul, integral_const_mul]
      dsimp only [vGF, GFsq]; ring
    linarith
  -- Bound the `GF` cost terms using `alphaC_add_half_gammaG_le_omegaC`, `betaG_quad_le_omegaC_div_three`, `gFun_comm_le`, `hbessel_R_minus_Rsq`, `kappaC_le_one_sub_omegaC_betaG`!
  have hcost_bd :
      -(omegaC * betaG * (∑ α ∈ F, gFun (μ α) * μ α * (c_m * ∫ ξ in B₁, cSqWt ξ * ‖bHat α ξ‖ ^ 2) - H0D1)) -
      betaG * (alphaC + gammaG / 2) * H0D1 -
      betaG ^ 2 * (1 / 4 + gammaG ^ 2 / 8) * GFsq ≥
      -(omegaC * betaG) * (c_m ^ 2 * ∫ p in B₁ ×ˢ B₁ᶜ, cSqWt p.1 * ‖chiHat D (p.1 - p.2)‖ ^ 2) := by
    have hH0_term : 0 ≤ betaG * (omegaC - (alphaC + gammaG / 2)) * H0D1 :=
      mul_nonneg (mul_nonneg (by unfold betaG; norm_num) (sub_nonneg.mpr alphaC_add_half_gammaG_le_omegaC)) hH0D1_nn
    have hG1 : betaG ^ 2 * (1 / 4 + gammaG ^ 2 / 8) * GFsq ≤
        (omegaC * betaG / 3) * ∑ α ∈ F, gFun (μ α) ^ 2 * (c_m * ∫ ξ in B₁, cSqWt ξ * ‖bHat α ξ‖ ^ 2) := by
      have h1 : betaG * (1 / 4 + gammaG ^ 2 / 8) ≤ omegaC / 3 := betaG_quad_le_omegaC_div_three
      have hGFsq_nn : 0 ≤ GFsq := mul_nonneg (sq_nonneg _) (setIntegral_nonneg (hB_m.prod hB_m) fun _ _ =>
        mul_nonneg (mul_nonneg (cWt_nonneg _) (cWt_nonneg _)) (sq_nonneg _))
      calc betaG ^ 2 * (1 / 4 + gammaG ^ 2 / 8) * GFsq
          = betaG * (betaG * (1 / 4 + gammaG ^ 2 / 8)) * GFsq := by ring
        _ ≤ betaG * (omegaC / 3) * GFsq := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left h1 (by unfold betaG; norm_num)) hGFsq_nn
        _ = (omegaC * betaG / 3) * GFsq := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hGFsq_le (by unfold omegaC betaG; norm_num)
    have hG2 : ∑ α ∈ F, (gFun (μ α) * μ α + gFun (μ α) ^ 2 / 3) * (c_m * ∫ ξ in B₁, cSqWt ξ * ‖bHat α ξ‖ ^ 2) ≤
        ∑ α ∈ F, μ α * (1 - μ α) * (c_m * ∫ ξ in B₁, cSqWt ξ * ‖bHat α ξ‖ ^ 2) :=
      Finset.sum_le_sum fun α _ => mul_le_mul_of_nonneg_right
        (by linarith [gFun_comm_le (hμ_bd α).1.le (hμ_bd α).2]) (hI_ex α)
    have hG3 := mul_le_mul_of_nonneg_left (hG2.trans hbessel_R_minus_Rsq)
      (by unfold omegaC betaG; norm_num : 0 ≤ omegaC * betaG)
    have heq_sum : omegaC * betaG * ∑ α ∈ F, gFun (μ α) * μ α * (c_m * ∫ ξ in B₁, cSqWt ξ * ‖bHat α ξ‖ ^ 2) +
        (omegaC * betaG / 3) * ∑ α ∈ F, gFun (μ α) ^ 2 * (c_m * ∫ ξ in B₁, cSqWt ξ * ‖bHat α ξ‖ ^ 2) =
        omegaC * betaG * ∑ α ∈ F, (gFun (μ α) * μ α + gFun (μ α) ^ 2 / 3) * (c_m * ∫ ξ in B₁, cSqWt ξ * ‖bHat α ξ‖ ^ 2) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    linarith [hH0_term, hG1, hG3, heq_sum]
  -- Pointwise minimization via `low_low_pointwise_ge` and `section_mixed_pointwise_ge`!
  have ⟨hLow_int, hV_int, hT_int, hFint_eq⟩ := Fint_pair_integral_eq hm hD hD_fin
  have hlow_pt := section_low_pt hD hD_fin xF (hxKer_cont.sub (hGF_cont.const_mul ((betaG / 2 : ℝ) : ℂ))) hLow_int
  have hmix_pt := section_mix_pt hm hD hD_fin T hT A hA hA2 hAS hA_L2 hV_int hT_int
  -- Combine with `indicator_Fint_ge_sectionRem`!
  have hcomp := mul_le_mul_of_nonneg_left (indicator_Fint_ge_sectionRem hm hD hD_fin) hc_pos.le
  rw [show c_m * (c_m * ∫ δ, ‖chiHat D δ‖ ^ 2 * ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin (m - 1))) 1,
        Real.sqrt (1 - ‖y‖ ^ 2) ^ 3 * Fint (‖δ‖ / Real.sqrt (1 - ‖y‖ ^ 2))) =
      c_m ^ 2 * ∫ δ, ‖chiHat D δ‖ ^ 2 * ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin (m - 1))) 1,
        Real.sqrt (1 - ‖y‖ ^ 2) ^ 3 * Fint (‖δ‖ / Real.sqrt (1 - ‖y‖ ^ 2)) by ring,
    ← hFint_eq] at hcomp
  have hV_nonneg : 0 ≤ c_m ^ 2 * ∫ p in B₁ ×ˢ B₁ᶜ, cSqWt p.1 * ‖chiHat D (p.1 - p.2)‖ ^ 2 :=
    mul_nonneg (sq_nonneg _) (setIntegral_nonneg (hB_m.prod hB_m.compl) fun _ _ => mul_nonneg (cSqWt_nonneg _) (sq_nonneg _))
  have hκ_le := mul_le_mul_of_nonneg_right kappaC_le_one_sub_omegaC_betaG hV_nonneg
  have hnormPCQ_eq : normPCQ2 m D =
      (c_m ^ 2 * (1 / 2 : ℝ) * ∫ p in B₁ ×ˢ B₁, (cWt p.1 - cWt p.2) ^ 2 * ‖chiHat D (p.1 - p.2)‖ ^ 2) +
      c_m ^ 2 * ∫ p in B₁ ×ˢ B₁ᶜ, cSqWt p.1 * ‖chiHat D (p.1 - p.2)‖ ^ 2 := by
    unfold normPCQ2; rw [mul_add, ← mul_assoc]
  have hlow_eq_xF :
      c_m ^ 2 * ∫ p in B₁ ×ˢ B₁, (cWt p.1 - cWt p.2) ^ 2 * (xKer T hT A p.1 p.2 * starRingEnd ℂ (chiHat D (p.1 - p.2))).re =
      (c_m ^ 2 * ∫ p in B₁ ×ˢ B₁, (cWt p.1 - cWt p.2) ^ 2 * (xF p.1 p.2 * starRingEnd ℂ (chiHat D (p.1 - p.2))).re) +
      (betaG / 2) * (c_m ^ 2 * ∫ p in B₁ ×ˢ B₁, (cWt p.1 - cWt p.2) ^ 2 * (GF p.1 p.2 * starRingEnd ℂ (chiHat D (p.1 - p.2))).re) := by
    have hi_a : IntegrableOn (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) =>
        (cWt p.1 - cWt p.2) ^ 2 * (xF p.1 p.2 * starRingEnd ℂ (chiHat D (p.1 - p.2))).re) (B₁ ×ˢ B₁) volume :=
      hc_int_B1 _ ((((cWt_continuous.comp continuous_fst).sub (cWt_continuous.comp continuous_snd)).pow 2).mul
        (Complex.continuous_re.comp ((hxKer_cont.sub (hGF_cont.const_mul ((betaG / 2 : ℝ) : ℂ))).mul
          (Complex.continuous_conj.comp ((chiHat_continuous hD hD_fin).comp (continuous_fst.sub continuous_snd))))))
    have hi_b : IntegrableOn (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) =>
        (betaG / 2) * ((cWt p.1 - cWt p.2) ^ 2 * (GF p.1 p.2 * starRingEnd ℂ (chiHat D (p.1 - p.2))).re)) (B₁ ×ˢ B₁) volume :=
      (hc_int_B1 _ ((((cWt_continuous.comp continuous_fst).sub (cWt_continuous.comp continuous_snd)).pow 2).mul
        (Complex.continuous_re.comp (hGF_cont.mul
          (Complex.continuous_conj.comp ((chiHat_continuous hD hD_fin).comp (continuous_fst.sub continuous_snd))))))).const_mul _
    have hpt : (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) =>
        (cWt p.1 - cWt p.2) ^ 2 * (xKer T hT A p.1 p.2 * starRingEnd ℂ (chiHat D (p.1 - p.2))).re) =
      fun p => (cWt p.1 - cWt p.2) ^ 2 * (xF p.1 p.2 * starRingEnd ℂ (chiHat D (p.1 - p.2))).re +
        (betaG / 2) * ((cWt p.1 - cWt p.2) ^ 2 * (GF p.1 p.2 * starRingEnd ℂ (chiHat D (p.1 - p.2))).re) := funext fun p => by
      have hx : xKer T hT A p.1 p.2 = xF p.1 p.2 + ((betaG / 2 : ℝ) : ℂ) * GF p.1 p.2 := by
        dsimp only [xF]; ring
      rw [hx, add_mul, Complex.add_re, mul_add]; congr 1
      rw [show ((betaG / 2 : ℝ) : ℂ) * GF p.1 p.2 * starRingEnd ℂ (chiHat D (p.1 - p.2)) =
        ((betaG / 2 : ℝ) : ℂ) * (GF p.1 p.2 * starRingEnd ℂ (chiHat D (p.1 - p.2))) by ring,
        Complex.re_ofReal_mul]; ring
    rw [hpt, integral_add hi_a hi_b, integral_const_mul, mul_add, mul_left_comm (c_m ^ 2) (betaG / 2)]
  have hxKer_DC' : 2 * (q * gramCQ).trace =
      (c_m ^ 2 * ∫ p in B₁ ×ˢ B₁, (cWt p.1 - cWt p.2) ^ 2 * (xKer T hT A p.1 p.2 * starRingEnd ℂ (chiHat D (p.1 - p.2))).re) +
      2 * (c_m ^ 2 * ∫ p in B₁ ×ˢ B₁ᶜ, cSqWt p.1 * (xKer T hT A p.1 p.2 * starRingEnd ℂ (chiHat D (p.1 - p.2))).re) := by
    dsimp only [c_m, B₁, q, gramCQ]; exact hxKer_DC
  have hGF_DC' :
      c_m ^ 2 * ∫ p in B₁ ×ˢ B₁, (cWt p.1 - cWt p.2) ^ 2 * (GF p.1 p.2 * starRingEnd ℂ (chiHat D (p.1 - p.2))).re =
      2 * (∑ α ∈ F, gFun (μ α) * μ α * (c_m * ∫ ξ in B₁, cSqWt ξ * ‖bHat α ξ‖ ^ 2) - H0D1) := by
    dsimp only [c_m, B₁, bHat, GF, H0D1]; exact hGF_DC
  have hmix_pt' :
      (c_m ^ 2 * ∫ p in B₁ ×ˢ {ζ | 1 < ‖ζ‖}, kappaC * (cSqWt p.1 * ‖chiHat D (p.1 - p.2)‖ ^ 2)) -
      c_m ^ 2 * ∫ p in B₁ ×ˢ B₁ᶜ, betaC * (cWt p.1 ^ 3 / sWt p.2 * ‖chiHat D (p.1 - p.2)‖ ^ 2) ≤
      (kappaC * (c_m ^ 2 * ∫ p in B₁ ×ˢ B₁ᶜ, cSqWt p.1 * ‖chiHat D (p.1 - p.2)‖ ^ 2) +
      (omegaC ^ 2 / betaC) * (c_m ^ 2 * ∫ p in B₁ ×ˢ B₁ᶜ, cWt p.1 * sWt p.2 * ‖xKer T hT A p.1 p.2‖ ^ 2)) -
      2 * omegaC * (c_m ^ 2 * ∫ p in B₁ ×ˢ B₁ᶜ, cSqWt p.1 * (xKer T hT A p.1 p.2 * starRingEnd ℂ (chiHat D (p.1 - p.2))).re) := by
    dsimp only [c_m, B₁]; exact hmix_pt
  have hcomp' :
      c_m * (gammaC * sectionRem m D) ≤
      -(c_m ^ 2 * ∫ p in B₁ ×ˢ B₁, uIntegrand_pair p * ‖chiHat D (p.1 - p.2)‖ ^ 2) +
      (c_m ^ 2 * ∫ p in B₁ ×ˢ {ζ | 1 < ‖ζ‖}, kappaC * (cSqWt p.1 * ‖chiHat D (p.1 - p.2)‖ ^ 2)) -
      c_m ^ 2 * ∫ p in B₁ ×ˢ B₁ᶜ, betaC * (cWt p.1 ^ 3 / sWt p.2 * ‖chiHat D (p.1 - p.2)‖ ^ 2) := by
    rw [integral_neg, mul_sub, mul_add, mul_neg] at hcomp
    exact hcomp
  exact (show gammaC * (c_m * sectionRem m D) = c_m * (gammaC * sectionRem m D) by ring).trans_le
    (section_ineq_combine hRHS_comb hx_shift hv_shift hxKer_DC' hlow_eq_xF hGF_DC'
      hcost_bd hnormPCQ_eq hκ_le hlow_pt hmix_pt' hcomp')

end SectionIneqFinalProof

end DirichletHalfOrder
