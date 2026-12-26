module

public import DirichletHalfOrder.Defs
public import DirichletHalfOrder.Constants
public import DirichletHalfOrder.Spectrum
public import DirichletHalfOrder.DimensionOne
public import DirichletHalfOrder.PolyaLift
public import DirichletHalfOrder.LatticeCount

/-!
# Product eigenbasis, cylinder counting, Pólya inequalities, and optimality (`sec:product`)

The Dirichlet product argument uses the following ingredients.
* `prodSplitMeasEquiv d`: measure-preserving measurable equivalence
  `EuclideanSpace ℝ (Fin (d + 1)) ≃ᵐ EuclideanSpace ℝ (Fin d) × ℝ` mapping `x` to
  `((x 0, ..., x (d-1)), x d)`.
* `volume_cylinderWithBase`: `volume (cylinderWithBase d Ω a ℓ) = volume Ω * ENNReal.ofReal ℓ`.
* `product_dirichletEigenbasis`: given `DirichletEigenbasis Ω` and the interval sine basis on
  `(a, a + ℓ)`, constructs `DirichletEigenbasis (cylinderWithBase d Ω a ℓ)` with eigenvalues
  `B.eig j + sinEig ℓ m` (`lem:product`).
* `polya_count_lt_of_riesz`: `R_Ω(L) < C_d |Ω| L^{(d+1)/2} ⇒ N_O(L) < W_{d+1} |O| L^{(d+1)/2}`.
* `polya_cylinder_equiv`: equivalence of counting and eigenvalue forms (`thm:polya`).
* `riesz_optimal_cube_witness` and `polya_count_optimal_of_cube` give sharpness using open cubes.
-/

@[expose] public section

open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Real InnerProductSpace BigOperators Topology

namespace DirichletHalfOrder

/-! ### Measure-preserving split `ℝ^{d+1} ≃ᵐ ℝ^d × ℝ` -/

/-- Measure-preserving equivalence `ℝ^{d+1} ≃ᵐ ℝ^d × ℝ` separating the last coordinate. -/
noncomputable def prodSplitMeasEquiv (d : ℕ) :
    EuclideanSpace ℝ (Fin (d + 1)) ≃ᵐ EuclideanSpace ℝ (Fin d) × ℝ :=
  (((MeasurableEquiv.toLp 2 (Fin (d + 1) → ℝ)).symm).trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) (Fin.last d))).trans
    ((MeasurableEquiv.prodComm).trans
      (MeasurableEquiv.prodCongr
        (MeasurableEquiv.toLp 2 (Fin d → ℝ))
        (MeasurableEquiv.refl ℝ)))

lemma prodSplitMeasEquiv_apply (d : ℕ) (x : EuclideanSpace ℝ (Fin (d + 1))) :
    prodSplitMeasEquiv d x = (WithLp.toLp 2 (fun i : Fin d => x i.castSucc), x (Fin.last d)) := by
  ext i
  · change ((Fin.last d).removeNth x.ofLp) i = x.ofLp i.castSucc
    simp [Fin.removeNth, Fin.succAbove_last]
  · change x.ofLp (Fin.last d) = x.ofLp (Fin.last d)
    rfl

lemma prodSplitMeasEquiv_symm_fst (d : ℕ) (y : EuclideanSpace ℝ (Fin d)) (t : ℝ) (i : Fin d) :
    (prodSplitMeasEquiv d).symm (y, t) i.castSucc = y i := by
  have h := congrArg Prod.fst ((prodSplitMeasEquiv d).apply_symm_apply (y, t))
  rw [prodSplitMeasEquiv_apply] at h
  exact congrArg (fun z : EuclideanSpace ℝ (Fin d) => z i) h

lemma prodSplitMeasEquiv_symm_last (d : ℕ) (y : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    (prodSplitMeasEquiv d).symm (y, t) (Fin.last d) = t := by
  have h := congrArg Prod.snd ((prodSplitMeasEquiv d).apply_symm_apply (y, t))
  rw [prodSplitMeasEquiv_apply] at h
  exact h

lemma measurePreserving_prodSplit (d : ℕ) :
    MeasurePreserving (prodSplitMeasEquiv d) volume (volume.prod volume) := by
  have h1 := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (d + 1))
  have h2 := volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) (Fin.last d)
  have h3 := Measure.measurePreserving_swap (μ := (volume : Measure ℝ))
    (ν := (volume : Measure (Fin d → ℝ)))
  have h4 := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).symm.prod
    (MeasurePreserving.id (volume : Measure ℝ))
  exact h4.comp (h3.comp (h2.comp h1))

lemma cylinderWithBase_eq_preimage (d : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin d))) (a ℓ : ℝ) :
    cylinderWithBase d Ω a ℓ = (prodSplitMeasEquiv d) ⁻¹' (Ω ×ˢ Set.Ioo a (a + ℓ)) := by
  ext x; simp [cylinderWithBase, prodSplitMeasEquiv_apply]

lemma isOpen_cylinderWithBase {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsOpen Ω) (a ℓ : ℝ) : IsOpen (cylinderWithBase d Ω a ℓ) := by
  have hc1 : Continuous (fun x : EuclideanSpace ℝ (Fin (d + 1)) =>
      WithLp.toLp 2 (fun i : Fin d => x i.castSucc)) :=
    (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.comp
      (continuous_pi fun i => (EuclideanSpace.proj i.castSucc).continuous)
  have hc2 : Continuous (fun x : EuclideanSpace ℝ (Fin (d + 1)) => x (Fin.last d)) :=
    (EuclideanSpace.proj (Fin.last d)).continuous
  exact (hΩ.preimage hc1).inter (isOpen_Ioo.preimage hc2)

lemma volume_cylinderWithBase {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : MeasurableSet Ω) (a ℓ : ℝ) :
    volume (cylinderWithBase d Ω a ℓ) = volume Ω * ENNReal.ofReal ℓ := by
  rw [cylinderWithBase_eq_preimage,
    (measurePreserving_prodSplit d).measure_preimage (hΩ.prod measurableSet_Ioo).nullMeasurableSet,
    Measure.prod_prod, Real.volume_Ioo]
  congr 2; ring

lemma volume_cylinderWithBase_toReal {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : MeasurableSet Ω) (a : ℝ) {ℓ : ℝ} (hℓ : 0 ≤ ℓ) :
    (volume (cylinderWithBase d Ω a ℓ)).toReal = (volume Ω).toReal * ℓ := by
  rw [volume_cylinderWithBase hΩ a ℓ, ENNReal.toReal_mul, ENNReal.toReal_ofReal hℓ]

lemma cylinderWithBase_nonempty {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hne : Ω.Nonempty) (a : ℝ) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    (cylinderWithBase d Ω a ℓ).Nonempty := by
  obtain ⟨y, hy⟩ := hne
  refine ⟨(prodSplitMeasEquiv d).symm (y, a + ℓ / 2), ?_⟩
  rw [cylinderWithBase_eq_preimage, Set.mem_preimage,
    (prodSplitMeasEquiv d).apply_symm_apply]
  exact ⟨hy, by linarith, by linarith⟩

lemma cylinderWithBase_volume_lt_top {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : MeasurableSet Ω) (hfin : volume Ω < ⊤) (a ℓ : ℝ) :
    volume (cylinderWithBase d Ω a ℓ) < ⊤ := by
  rw [volume_cylinderWithBase hΩ a ℓ]
  exact ENNReal.mul_lt_top hfin ENNReal.ofReal_lt_top

/-! ### Cube eigenvalue counting from product spectrum (`lem:cube`) -/

/-- Exact cube volume `volume (cube d s) = s^d`. -/
def openCube (n : ℕ) (s : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i : Fin n, x i ∈ Set.Ioo 0 s}

lemma openCube_isOpen (n : ℕ) (s : ℝ) : IsOpen (openCube n s) := by
  have heq : openCube n s = ⋂ i : Fin n, (fun x : EuclideanSpace ℝ (Fin n) => x i) ⁻¹' Set.Ioo 0 s := by
    ext x; simp [openCube]
  rw [heq]; exact isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage (EuclideanSpace.proj i).continuous

lemma openCube_nonempty (n : ℕ) {s : ℝ} (hs : 0 < s) : (openCube n s).Nonempty :=
  ⟨WithLp.toLp 2 (fun _ : Fin n => s / 2), fun _ => ⟨by linarith, by linarith⟩⟩

lemma openCube_volume (n : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    volume (openCube n s) = ENNReal.ofReal (s ^ n) := by
  have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)
  have hpre : (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm ⁻¹'
      Set.univ.pi (fun _ : Fin n => Set.Ioo 0 s) = openCube n s := by
    ext x; simp [openCube]
  rw [← hpre, hmp.measure_preimage (MeasurableSet.univ_pi fun _ => measurableSet_Ioo).nullMeasurableSet,
    volume_pi_pi]
  simp only [Real.volume_Ioo, sub_zero, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← ENNReal.ofReal_pow hs]

lemma openCube_volume_lt_top (n : ℕ) {s : ℝ} (hs : 0 ≤ s) : volume (openCube n s) < ⊤ := by
  rw [openCube_volume n hs]; exact ENNReal.ofReal_lt_top

lemma openCube_succ_eq_cylinder (d : ℕ) (s : ℝ) :
    openCube (d + 1) s = cylinderWithBase d (openCube d s) 0 s := by
  ext x; simp only [openCube, cylinderWithBase, Set.mem_ofPred_eq, zero_add]
  constructor
  · intro h; exact ⟨fun i => h i.castSucc, h (Fin.last d)⟩
  · rintro ⟨h1, h2⟩ i
    exact Fin.lastCases h2 h1 i

/-! ### Lifting from half-order Riesz bound to strict Pólya inequalities and optimality -/

/-- Pure lifting from `R_Ω(L) < C_d |Ω| L^{(d+1)/2}` and `N_O(L) ≤ (ℓ / π) R_Ω(L)` to
`N_O(L) < W_{d+1} |O| L^{(d+1)/2}` (`thm:polya`, counting form). -/
theorem polya_count_lt_of_riesz {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : MeasurableSet Ω) (_hfin : volume Ω < ⊤) {a ℓ L : ℝ} (hℓ : 0 < ℓ) (_hL : 0 < L)
    (hcount_le : (dirichletCount (cylinderWithBase d Ω a ℓ) L : ENNReal) ≤
      ENNReal.ofReal (ℓ / Real.pi) * dirichletRieszMean Ω L)
    (hriesz : dirichletRieszMean Ω L <
      ENNReal.ofReal (rieszConstant d * (volume Ω).toReal * L ^ (((d : ℝ) + 1) / 2))) :
    (dirichletCount (cylinderWithBase d Ω a ℓ) L : ENNReal) <
      ENNReal.ofReal (weylConstant (d + 1) * (volume (cylinderWithBase d Ω a ℓ)).toReal *
        L ^ (((d : ℝ) + 1) / 2)) := by
  have hmul_pos : ENNReal.ofReal (ℓ / Real.pi) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (by positivity [Real.pi_pos])).ne'
  have hlt := ENNReal.mul_lt_mul_right hmul_pos ENNReal.ofReal_ne_top hriesz
  refine lt_of_le_of_lt hcount_le (hlt.trans_eq ?_)
  rw [← ENNReal.ofReal_mul (by positivity [Real.pi_pos])]
  congr 1
  rw [volume_cylinderWithBase_toReal hΩ a hℓ.le]
  unfold rieszConstant
  field_simp [Real.pi_pos.ne']

/-- Optimality of `W_{d+1}` in `thm:polya` from `lem:cube` (`tendsto_posLatticeBall_div_pow`). -/
theorem polya_count_optimal_of_cube (d : ℕ) (_hd : 1 ≤ d)
    (W : ℝ) (hW : W < weylConstant (d + 1))
    (hcube_count : ∀ s : ℝ, 0 < s →
      dirichletCount (openCube (d + 1) s) 1 = ((posLatticeBall (d + 1) (s / Real.pi)).ncard : ℕ∞)) :
    ∃ (Ω : Set (EuclideanSpace ℝ (Fin d))) (_ : Ω.Nonempty) (_ : IsOpen Ω) (_ : volume Ω < ⊤)
      (a ℓ : ℝ) (_ : 0 < ℓ) (L : ℝ) (_ : 0 < L),
      ENNReal.ofReal (W * (volume (cylinderWithBase d Ω a ℓ)).toReal *
        L ^ (((d : ℝ) + 1) / 2)) <
        (dirichletCount (cylinderWithBase d Ω a ℓ) L : ENNReal) := by
  have htend := tendsto_posLatticeBall_div_pow (d + 1)
  have hev_one : ∀ᶠ s : ℝ in atTop, Real.pi * Real.sqrt ((d + 1 : ℕ) : ℝ) < s :=
    eventually_gt_atTop _
  obtain ⟨s, ⟨hs_pos, hs_big⟩, hs_gt⟩ :=
    (((eventually_gt_atTop (0 : ℝ)).and hev_one).and (htend.eventually (Ioi_mem_nhds hW))).exists
  have hncard_pos : (0 : ℝ) < ((posLatticeBall (d + 1) (s / Real.pi)).ncard : ℝ) := by
    have hb := (posLatticeBall_card_bounds (d + 1) (R := s / Real.pi)
      (by rwa [lt_div_iff₀ Real.pi_pos, mul_comm])).1
    have h1 : 0 < s / Real.pi - Real.sqrt ((d + 1 : ℕ) : ℝ) := by
      have := (lt_div_iff₀ Real.pi_pos).mpr (by linarith : Real.sqrt ((d + 1 : ℕ) : ℝ) * Real.pi < s)
      linarith
    have hvol_pos : 0 < unitBallVolume (d + 1) := by
      unfold unitBallVolume
      have hpos_m : 0 < volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :=
        Metric.measure_ball_pos volume 0 zero_lt_one
      exact ENNReal.toReal_pos hpos_m.ne' measure_ball_lt_top.ne
    exact lt_of_lt_of_le (by positivity) hb
  refine ⟨openCube d s, openCube_nonempty d hs_pos, openCube_isOpen d s,
    openCube_volume_lt_top d hs_pos.le, 0, s, hs_pos, 1, zero_lt_one, ?_⟩
  rw [← openCube_succ_eq_cylinder d s, hcube_count s hs_pos,
    openCube_volume (d + 1) hs_pos.le, ENNReal.toReal_ofReal (by positivity),
    Real.one_rpow, mul_one]
  change ENNReal.ofReal (W * s ^ (d + 1)) <
    ((posLatticeBall (d + 1) (s / Real.pi)).ncard : ENNReal)
  rw [show ((posLatticeBall (d + 1) (s / Real.pi)).ncard : ENNReal) =
    ENNReal.ofReal ((posLatticeBall (d + 1) (s / Real.pi)).ncard : ℝ) by simp]
  refine (ENNReal.ofReal_lt_ofReal_iff hncard_pos).mpr ?_
  have h1 : W < s⁻¹ ^ (d + 1) * ((posLatticeBall (d + 1) (s / Real.pi)).ncard : ℝ) := hs_gt
  have hpos : (0 : ℝ) < s ^ (d + 1) := by positivity
  calc W * s ^ (d + 1)
      < s⁻¹ ^ (d + 1) * ((posLatticeBall (d + 1) (s / Real.pi)).ncard : ℝ) * s ^ (d + 1) :=
        mul_lt_mul_of_pos_right h1 hpos
    _ = ((posLatticeBall (d + 1) (s / Real.pi)).ncard : ℝ) := by
        rw [inv_pow]; field_simp [hpos.ne']

/-- Keep the cube witness at energy one so that its geometric properties can be used
when restricting sharpness to a smaller class of domains. -/
theorem riesz_optimal_cube_witness (d : ℕ)
    (C : ℝ) (hC : C < rieszConstant d)
    (hcube_count : ∀ s : ℝ, 0 < s →
      dirichletCount (openCube (d + 1) s) 1 = ((posLatticeBall (d + 1) (s / Real.pi)).ncard : ℕ∞))
    (hcount_le : ∀ s : ℝ, 0 < s →
      (dirichletCount (openCube (d + 1) s) 1 : ENNReal) ≤
        ENNReal.ofReal (s / Real.pi) * dirichletRieszMean (openCube d s) 1) :
    ∃ s : ℝ, 0 < s ∧
      ENNReal.ofReal (C * (volume (openCube d s)).toReal) < dirichletRieszMean (openCube d s) 1 := by
  have hW : C / Real.pi < weylConstant (d + 1) := by
    unfold rieszConstant at hC
    exact (div_lt_iff₀ Real.pi_pos).mpr (by linarith)
  have htend := tendsto_posLatticeBall_div_pow (d + 1)
  have hev_one : ∀ᶠ s : ℝ in atTop, Real.pi * Real.sqrt ((d + 1 : ℕ) : ℝ) < s :=
    eventually_gt_atTop _
  obtain ⟨s, ⟨hs_pos, hs_big⟩, hs_gt⟩ :=
    (((eventually_gt_atTop (0 : ℝ)).and hev_one).and (htend.eventually (Ioi_mem_nhds hW))).exists
  have hncard_pos : (0 : ℝ) < ((posLatticeBall (d + 1) (s / Real.pi)).ncard : ℝ) := by
    have hb := (posLatticeBall_card_bounds (d + 1) (R := s / Real.pi)
      (by rwa [lt_div_iff₀ Real.pi_pos, mul_comm])).1
    have h1 : 0 < s / Real.pi - Real.sqrt ((d + 1 : ℕ) : ℝ) := by
      have := (lt_div_iff₀ Real.pi_pos).mpr (by linarith : Real.sqrt ((d + 1 : ℕ) : ℝ) * Real.pi < s)
      linarith
    have hvol_pos : 0 < unitBallVolume (d + 1) := by
      unfold unitBallVolume
      have hpos_m : 0 < volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :=
        Metric.measure_ball_pos volume 0 zero_lt_one
      exact ENNReal.toReal_pos hpos_m.ne' measure_ball_lt_top.ne
    exact lt_of_lt_of_le (by positivity) hb
  refine ⟨s, hs_pos, ?_⟩
  rw [openCube_volume d hs_pos.le, ENNReal.toReal_ofReal (by positivity)]
  have h1 : ENNReal.ofReal (s / Real.pi) * ENNReal.ofReal (C * s ^ d) <
      ENNReal.ofReal (s / Real.pi) * dirichletRieszMean (openCube d s) 1 := by
    have hlt_l : ENNReal.ofReal (s / Real.pi) * ENNReal.ofReal (C * s ^ d) <
        (dirichletCount (openCube (d + 1) s) 1 : ENNReal) := by
      rw [hcube_count s hs_pos, ← ENNReal.ofReal_mul (by positivity [Real.pi_pos])]
      change ENNReal.ofReal _ < ((posLatticeBall (d + 1) (s / Real.pi)).ncard : ENNReal)
      rw [show ((posLatticeBall (d + 1) (s / Real.pi)).ncard : ENNReal) =
        ENNReal.ofReal ((posLatticeBall (d + 1) (s / Real.pi)).ncard : ℝ) by simp]
      refine (ENNReal.ofReal_lt_ofReal_iff hncard_pos).mpr ?_
      have hratio : C / Real.pi < s⁻¹ ^ (d + 1) * ((posLatticeBall (d + 1) (s / Real.pi)).ncard : ℝ) :=
        hs_gt
      have hpos : (0 : ℝ) < s ^ (d + 1) := by positivity
      have hmul : C / Real.pi * s ^ (d + 1) <
          ((posLatticeBall (d + 1) (s / Real.pi)).ncard : ℝ) := by
        calc C / Real.pi * s ^ (d + 1)
            < s⁻¹ ^ (d + 1) * ((posLatticeBall (d + 1) (s / Real.pi)).ncard : ℝ) * s ^ (d + 1) :=
              mul_lt_mul_of_pos_right hratio hpos
          _ = ((posLatticeBall (d + 1) (s / Real.pi)).ncard : ℝ) := by
              rw [inv_pow]; field_simp [hpos.ne']
      have heq : s / Real.pi * (C * s ^ d) = C / Real.pi * s ^ (d + 1) := by
        rw [pow_succ]; ring
      linarith
    exact lt_of_lt_of_le hlt_l (hcount_le s hs_pos)
  by_contra hle; push Not at hle
  exact not_le_of_gt h1 (mul_le_mul_right hle _)

/-- Optimality of the half-order constant on all nonempty finite-measure open sets. -/
theorem riesz_optimal_of_cube (d : ℕ) (_hd : 1 ≤ d)
    (C : ℝ) (hC : C < rieszConstant d)
    (hcube_count : ∀ s : ℝ, 0 < s →
      dirichletCount (openCube (d + 1) s) 1 = ((posLatticeBall (d + 1) (s / Real.pi)).ncard : ℕ∞))
    (hcount_le : ∀ s : ℝ, 0 < s →
      (dirichletCount (openCube (d + 1) s) 1 : ENNReal) ≤
        ENNReal.ofReal (s / Real.pi) * dirichletRieszMean (openCube d s) 1) :
    ∃ (Ω : Set (EuclideanSpace ℝ (Fin d))) (_ : Ω.Nonempty) (_ : IsOpen Ω) (_ : volume Ω < ⊤)
      (L : ℝ) (_ : 0 < L),
      ENNReal.ofReal (C * (volume Ω).toReal * L ^ (((d : ℝ) + 1) / 2)) <
        dirichletRieszMean Ω L := by
  obtain ⟨s, hs, h⟩ := riesz_optimal_cube_witness d C hC hcube_count hcount_le
  refine ⟨openCube d s, openCube_nonempty d hs, openCube_isOpen d s,
    openCube_volume_lt_top d hs.le, 1, zero_lt_one, ?_⟩
  rwa [Real.one_rpow, mul_one]

end DirichletHalfOrder
