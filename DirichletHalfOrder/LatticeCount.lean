module

public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import DirichletHalfOrder.Constants

/-!
# Lattice-point counting in the positive orthant ball (`lem:cube`)

Proves the elementary volume-comparison sandwich for positive integer lattice points:
`2^{-n} ω_n (R - √n)^n ≤ #{j ∈ (ℕ_{≥1})^n : |j| ≤ R} ≤ 2^{-n} ω_n R^n`,
and hence `lim_{s → ∞} s^{-n} #{j ∈ (ℕ_{≥1})^n : |j| ≤ s/π} = W_n`.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Real BigOperators Topology

namespace DirichletHalfOrder

/-- The set of positive integer lattice vectors `j : Fin n → ℕ` with `∑ (j_i + 1)² ≤ R²`. -/
def posLatticeBall (n : ℕ) (R : ℝ) : Set (Fin n → ℕ) :=
  {j | ∑ i : Fin n, ((j i : ℝ) + 1) ^ 2 ≤ R ^ 2}

theorem posLatticeBall_finite (n : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    (posLatticeBall n R).Finite := by
  let N : ℕ := Nat.ceil R
  refine (Set.Finite.pi fun _ : Fin n => Set.finite_lt_nat N).subset fun j hj i _ => ?_
  have hle : ((j i : ℝ) + 1) ^ 2 ≤ R ^ 2 :=
    (Finset.single_le_sum (f := fun k : Fin n => ((j k : ℝ) + 1) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans hj
  have hlt : (j i : ℝ) < R := by nlinarith [Nat.cast_nonneg (α := ℝ) (j i)]
  exact Nat.lt_ceil.mpr hlt

/-- Unit cube `∏_i (j_i, j_i + 1]` associated to `j : Fin n → ℕ`. -/
def unitCube (n : ℕ) (j : Fin n → ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i : Fin n, (j i : ℝ) < x i ∧ x i ≤ (j i : ℝ) + 1}

theorem unitCube_volume (n : ℕ) (j : Fin n → ℕ) :
    volume (unitCube n j) = 1 := by
  let e : (Fin n → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin n) := MeasurableEquiv.toLp 2 (Fin n → ℝ)
  have hmp : MeasurePreserving e volume volume := PiLp.volume_preserving_toLp (Fin n)
  have hpre : e ⁻¹' unitCube n j = Set.pi Set.univ fun i : Fin n => Set.Ioc (j i : ℝ) ((j i : ℝ) + 1) := by
    ext f; simp [e, unitCube]
  rw [← hmp.measure_preimage_equiv (s := unitCube n j), hpre]
  change Measure.pi (fun _ : Fin n => (volume : Measure ℝ))
    (Set.pi Set.univ fun i : Fin n => Set.Ioc (j i : ℝ) ((j i : ℝ) + 1)) = 1
  rw [Measure.pi_pi]
  simp [Real.volume_Ioc]

theorem unitCube_measurableSet (n : ℕ) (j : Fin n → ℕ) :
    MeasurableSet (unitCube n j) := by
  have : unitCube n j = ⋂ i : Fin n, {x : EuclideanSpace ℝ (Fin n) | (j i : ℝ) < x i ∧ x i ≤ (j i : ℝ) + 1} := by
    ext x; simp [unitCube]
  rw [this]
  refine MeasurableSet.iInter fun i => ?_
  have hc : Continuous (fun x : EuclideanSpace ℝ (Fin n) => x i) := (EuclideanSpace.proj i).continuous
  exact (isOpen_lt continuous_const hc).measurableSet.inter
    (isClosed_le hc continuous_const).measurableSet

theorem unitCube_pairwise_disjoint (n : ℕ) :
    Pairwise fun j₁ j₂ : Fin n → ℕ => Disjoint (unitCube n j₁) (unitCube n j₂) := by
  intro j₁ j₂ hne
  rw [Set.disjoint_left]
  intro x h1 h2
  apply hne; ext i
  have a1 := h1 i; have a2 := h2 i
  have hlt1 : (j₁ i : ℝ) < (j₂ i : ℝ) + 1 := lt_of_lt_of_le a1.1 a2.2
  have hlt2 : (j₂ i : ℝ) < (j₁ i : ℝ) + 1 := lt_of_lt_of_le a2.1 a1.2
  have h1' : j₁ i < j₂ i + 1 := by exact_mod_cast hlt1
  have h2' : j₂ i < j₁ i + 1 := by exact_mod_cast hlt2
  omega

/-- Volume of the strictly positive orthant of `B(0, r)` equals `2^{-n} ω_n r^n` for `r > 0`. -/
theorem posOrthant_ball_volume (n : ℕ) {r : ℝ} (hr : 0 < r) :
    volume {x : EuclideanSpace ℝ (Fin n) | ‖x‖ < r ∧ ∀ i : Fin n, 0 < x i} =
      ENNReal.ofReal ((2 : ℝ)⁻¹ ^ n * unitBallVolume n * r ^ n) := by
  let orth (s : Fin n → Bool) : Set (EuclideanSpace ℝ (Fin n)) :=
    {x | ‖x‖ < r ∧ ∀ i : Fin n, if s i then 0 < x i else x i < 0}
  have hmeas_orth : ∀ s : Fin n → Bool, MeasurableSet (orth s) := fun s => by
    have hset : orth s = Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r ∩
        ⋂ i : Fin n, {x : EuclideanSpace ℝ (Fin n) | if s i then 0 < x i else x i < 0} := by
      ext x; simp [orth, Metric.mem_ball, dist_zero_right]
    rw [hset]
    refine MeasurableSet.inter Metric.isOpen_ball.measurableSet (MeasurableSet.iInter fun i => ?_)
    have hc : Continuous (fun x : EuclideanSpace ℝ (Fin n) => x i) := (EuclideanSpace.proj i).continuous
    cases hs : s i
    · exact (isOpen_lt hc continuous_const).measurableSet
    · exact (isOpen_lt continuous_const hc).measurableSet
  have hdisj : Pairwise fun s₁ s₂ => Disjoint (orth s₁) (orth s₂) := by
    intro s₁ s₂ hne; rw [Set.disjoint_left]
    intro x h1 h2; apply hne; ext i
    have a1 := h1.2 i; have a2 := h2.2 i
    cases hs1 : s₁ i <;> cases hs2 : s₂ i <;> simp [hs1, hs2] at a1 a2
    · rfl
    · linarith
    · linarith
    · rfl
  have hvol_eq : ∀ s : Fin n → Bool, volume (orth s) = volume (orth fun _ => true) := fun s => by
    let flip : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
      { toFun := fun x => WithLp.toLp 2 fun i => if s i then x i else -x i
        invFun := fun x => WithLp.toLp 2 fun i => if s i then x i else -x i
        left_inv := fun x => by ext i; by_cases hs : s i <;> simp [hs]
        right_inv := fun x => by ext i; by_cases hs : s i <;> simp [hs]
        map_add' := fun x y => by ext i; by_cases hs : s i <;> simp [hs, neg_add_rev]; ring
        map_smul' := fun c x => by ext i; by_cases hs : s i <;> simp [hs]
        norm_map' := fun x => by
          have hsq : ‖WithLp.toLp 2 fun i => if s i then x i else -x i‖ ^ 2 = ‖x‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
            exact Finset.sum_congr rfl fun i _ => by by_cases hs : s i <;> simp [hs]
          exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq }
    have hpre : flip ⁻¹' orth s = orth (fun _ => true) := by
      ext x; simp only [Set.mem_preimage, orth, Set.mem_ofPred_eq, flip.norm_map, ↓reduceIte]
      constructor
      · rintro ⟨hn, hcoord⟩; refine ⟨hn, fun i => ?_⟩
        have h := hcoord i; cases hs : s i <;> simp only [flip, hs, LinearIsometryEquiv.coe_mk,
          LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, ↓reduceIte,
          Bool.false_eq_true] at h ⊢ <;> linarith
      · rintro ⟨hn, hcoord⟩; refine ⟨hn, fun i => ?_⟩
        have h := hcoord i; cases hs : s i <;> simp only [flip, hs, LinearIsometryEquiv.coe_mk,
          LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, ↓reduceIte,
          Bool.false_eq_true] <;> linarith
    rw [← hpre, flip.measurePreserving.measure_preimage (hmeas_orth s).nullMeasurableSet]
  have hhyper_null : volume (⋃ i : Fin n, {x : EuclideanSpace ℝ (Fin n) | x i = 0}) = 0 := by
    refine measure_iUnion_null fun i => ?_
    let e : (Fin n → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin n) := MeasurableEquiv.toLp 2 (Fin n → ℝ)
    have hmp : MeasurePreserving e volume volume := PiLp.volume_preserving_toLp (Fin n)
    rw [← hmp.measure_preimage_equiv]
    have hpre : e ⁻¹' {x : EuclideanSpace ℝ (Fin n) | x i = 0} =
        Set.pi Set.univ fun j : Fin n => if j = i then ({0} : Set ℝ) else Set.univ := by
      ext f; simp only [e, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ,
        true_implies, MeasurableEquiv.toLp_apply]
      constructor
      · intro h j; split_ifs with hj
        · exact hj ▸ h
        · trivial
      · intro h; simpa using h i
    rw [hpre]
    change Measure.pi (fun _ : Fin n => (volume : Measure ℝ))
      (Set.pi Set.univ fun j : Fin n => if j = i then ({0} : Set ℝ) else Set.univ) = 0
    rw [Measure.pi_pi]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  have hunion_ae : (⋃ s : Fin n → Bool, orth s) =ᵐ[volume] Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r := by
    have hsub : ⋃ s : Fin n → Bool, orth s ⊆ Metric.ball 0 r := by
      rintro x hx; obtain ⟨s, hx⟩ := Set.mem_iUnion.mp hx; simpa [Metric.mem_ball, dist_zero_right] using hx.1
    have hdiff_sub : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r \ ⋃ s, orth s ⊆
        ⋃ i : Fin n, {x : EuclideanSpace ℝ (Fin n) | x i = 0} := by
      intro x ⟨hball, hnot⟩
      by_contra hnone
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists] at hnone
      apply hnot
      refine Set.mem_iUnion.mpr ⟨fun i => decide (0 < x i),
        by simpa [Metric.mem_ball, dist_zero_right] using hball, fun i => ?_⟩
      by_cases hp : 0 < x i
      · simp [hp]
      · simp [hp]; exact lt_of_le_of_ne (le_of_not_gt hp) (hnone i)
    exact ae_eq_set.mpr ⟨measure_mono_null (fun x hx => absurd (hsub hx.1) hx.2) measure_empty,
      measure_mono_null hdiff_sub hhyper_null⟩
  have hsum : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r) =
      (2 ^ n : ENNReal) * volume (orth fun _ => true) := by
    rw [← measure_congr hunion_ae, measure_iUnion hdisj hmeas_orth, tsum_fintype]
    simp_rw [hvol_eq]
    simp [Fintype.card_bool]
  have hball_vol : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r) =
      ENNReal.ofReal (unitBallVolume n * r ^ n) := by
    by_cases hn : n = 0
    · subst hn
      have : Metric.ball (0 : EuclideanSpace ℝ (Fin 0)) r = Metric.ball 0 1 := by
        ext x; simp [Subsingleton.elim x 0, hr]
      rw [this, unitBallVolume, pow_zero, mul_one, ENNReal.ofReal_toReal]
      have : Metric.ball (0 : EuclideanSpace ℝ (Fin 0)) 1 ⊆ Metric.closedBall 0 1 :=
        Metric.ball_subset_closedBall
      exact (lt_of_le_of_lt (measure_mono this) measure_closedBall_lt_top).ne
    · have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
      rw [EuclideanSpace.volume_ball, unitBallVolume_eq]
      have hsq : Real.sqrt Real.pi ^ n = Real.pi ^ ((n : ℝ) / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le]
        congr 1; ring
      have hG : 0 < Real.Gamma (1 + (n : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
      simp only [Fintype.card_fin]
      rw [show (n : ℝ) / 2 + 1 = 1 + (n : ℝ) / 2 by ring]
      rw [← ENNReal.ofReal_pow hr.le, ← ENNReal.ofReal_mul (pow_nonneg hr.le n)]
      congr 1; rw [hsq]; ring
  have h2n_ne0 : (2 ^ n : ENNReal) ≠ 0 := by positivity
  have h2n_top : (2 ^ n : ENNReal) ≠ ⊤ := by simp
  have hfinal : volume (orth fun _ => true) =
      ENNReal.ofReal ((2 : ℝ)⁻¹ ^ n * unitBallVolume n * r ^ n) := by
    have hmul : (2 ^ n : ENNReal) * ENNReal.ofReal ((2 : ℝ)⁻¹ ^ n * unitBallVolume n * r ^ n) =
        ENNReal.ofReal (unitBallVolume n * r ^ n) := by
      rw [show (2 ^ n : ENNReal) = ENNReal.ofReal ((2 : ℝ) ^ n) by
        rw [ENNReal.ofReal_pow (by norm_num)]; norm_num,
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1; rw [← mul_assoc, ← mul_assoc, ← mul_pow]; norm_num
    exact (ENNReal.mul_right_inj h2n_ne0 h2n_top).mp (hsum.symm.trans (hball_vol.trans hmul.symm))
  simpa [orth] using hfinal

/-- Sandwich inequality of Lemma `lem:cube`. -/
theorem posLatticeBall_card_bounds (n : ℕ) {R : ℝ} (hR : Real.sqrt n < R) :
    (2 : ℝ)⁻¹ ^ n * unitBallVolume n * (R - Real.sqrt n) ^ n ≤
      ((posLatticeBall n R).ncard : ℝ) ∧
    ((posLatticeBall n R).ncard : ℝ) ≤
      (2 : ℝ)⁻¹ ^ n * unitBallVolume n * R ^ n := by
  have hR_pos : 0 < R := lt_of_le_of_lt (Real.sqrt_nonneg n) hR
  have hfin := posLatticeBall_finite n hR_pos.le
  let S : Finset (Fin n → ℕ) := hfin.toFinset
  have hcard : (posLatticeBall n R).ncard = S.card := by
    rw [Set.ncard_eq_toFinset_card _ hfin]
  rw [hcard]
  have hunion_vol : volume (⋃ j ∈ S, unitCube n j) = (S.card : ENNReal) := by
    rw [measure_biUnion_finset (fun j₁ _ j₂ _ hne => unitCube_pairwise_disjoint n hne)
      (fun j _ => unitCube_measurableSet n j)]
    simp [unitCube_volume]
  have hupper_le : volume (⋃ j ∈ S, unitCube n j) ≤
      volume {x : EuclideanSpace ℝ (Fin n) | ‖x‖ ≤ R ∧ ∀ i : Fin n, 0 < x i} := by
    refine measure_mono ?_
    rintro x hx
    obtain ⟨j, hjS, hxj⟩ := Set.mem_iUnion₂.mp hx
    have hj : j ∈ posLatticeBall n R := hfin.mem_toFinset.mp hjS
    refine ⟨?_, fun i => lt_of_le_of_lt (Nat.cast_nonneg (j i)) (hxj i).1⟩
    have hsq : ‖x‖ ^ 2 ≤ R ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      exact (Finset.sum_le_sum fun i _ => by
        have hxpos : 0 < x i := lt_of_le_of_lt (Nat.cast_nonneg (j i)) (hxj i).1
        rw [Real.norm_eq_abs, abs_of_pos hxpos]
        exact pow_le_pow_left₀ hxpos.le (hxj i).2 2).trans hj
    nlinarith [norm_nonneg x]
  have hclosed_le : ∀ ε : ℝ, 0 < ε →
      volume {x : EuclideanSpace ℝ (Fin n) | ‖x‖ ≤ R ∧ ∀ i : Fin n, 0 < x i} ≤
        ENNReal.ofReal ((2 : ℝ)⁻¹ ^ n * unitBallVolume n * (R + ε) ^ n) := fun ε hε => by
    rw [← posOrthant_ball_volume n (by linarith)]
    exact measure_mono fun x ⟨hx1, hx2⟩ => ⟨by linarith, hx2⟩
  have hlower : {x : EuclideanSpace ℝ (Fin n) | ‖x‖ < R - Real.sqrt n ∧ ∀ i : Fin n, 0 < x i} ⊆
      ⋃ j ∈ S, unitCube n j := by
    intro x ⟨hxR, hxpos⟩
    let j : Fin n → ℕ := fun i => Nat.ceil (x i) - 1
    have hxj : x ∈ unitCube n j := fun i => by
      have hc_pos : 1 ≤ Nat.ceil (x i) := Nat.succ_le_of_lt (Nat.ceil_pos.mpr (hxpos i))
      have hcast : (j i : ℝ) = (Nat.ceil (x i) : ℝ) - 1 := by
        simp [j, Nat.cast_sub hc_pos]
      constructor
      · rw [hcast]; linarith [Nat.ceil_lt_add_one (hxpos i).le]
      · rw [hcast, sub_add_cancel]; exact Nat.le_ceil (x i)
    have hj_mem : j ∈ posLatticeBall n R := by
      unfold posLatticeBall
      let y : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i => (j i : ℝ) + 1
      have hdiff_le : ‖y - x‖ ≤ Real.sqrt n := by
        have hsq : ‖y - x‖ ^ 2 ≤ (n : ℝ) := by
          rw [EuclideanSpace.norm_sq_eq]
          calc ∑ i : Fin n, ‖(y - x) i‖ ^ 2
              ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ => by
                have h1 : 0 ≤ (j i : ℝ) + 1 - x i := sub_nonneg.mpr (hxj i).2
                have h2 : (j i : ℝ) + 1 - x i ≤ 1 := by linarith [(hxj i).1]
                change |(j i : ℝ) + 1 - x i| ^ 2 ≤ 1
                rw [abs_of_nonneg h1]; nlinarith
            _ = (n : ℝ) := by simp
        exact (Real.le_sqrt (norm_nonneg _) (Nat.cast_nonneg n)).mpr hsq
      have hyn : ‖y‖ ≤ R := by
        calc ‖y‖ = ‖x + (y - x)‖ := by congr 1; abel
          _ ≤ ‖x‖ + ‖y - x‖ := norm_add_le _ _
          _ ≤ (R - Real.sqrt n) + Real.sqrt n := add_le_add hxR.le hdiff_le
          _ = R := by ring
      have hysq : ‖y‖ ^ 2 ≤ R ^ 2 := by nlinarith [norm_nonneg y]
      rw [EuclideanSpace.norm_sq_eq] at hysq
      refine le_trans ?_ hysq
      exact le_of_eq (Finset.sum_congr rfl fun i _ => by
        change ((j i : ℝ) + 1) ^ 2 = |(j i : ℝ) + 1| ^ 2
        rw [sq_abs])
    exact Set.mem_biUnion (hfin.mem_toFinset.mpr hj_mem) hxj
  constructor
  · have hm : volume (⋃ j ∈ S, unitCube n j) ≥
        volume {x : EuclideanSpace ℝ (Fin n) | ‖x‖ < R - Real.sqrt n ∧ ∀ i : Fin n, 0 < x i} :=
      measure_mono hlower
    rw [posOrthant_ball_volume n (by linarith), hunion_vol] at hm
    have hnn : 0 ≤ (2 : ℝ)⁻¹ ^ n * unitBallVolume n * (R - Real.sqrt n) ^ n :=
      mul_nonneg (mul_nonneg (by positivity) (unitBallVolume_pos n).le) (pow_nonneg (by linarith) n)
    have h := ENNReal.toReal_mono (ENNReal.natCast_ne_top _) hm
    rwa [ENNReal.toReal_natCast, ENNReal.toReal_ofReal hnn] at h
  · have hle_all : ∀ k : ℕ,
        (S.card : ℝ) ≤ (2 : ℝ)⁻¹ ^ n * unitBallVolume n * (R + 1 / ((k : ℝ) + 1)) ^ n := fun k => by
      have hm := (hunion_vol ▸ hupper_le).trans (hclosed_le (1 / ((k : ℝ) + 1)) (by positivity))
      have hnn : 0 ≤ (2 : ℝ)⁻¹ ^ n * unitBallVolume n * (R + 1 / ((k : ℝ) + 1)) ^ n :=
        mul_nonneg (mul_nonneg (by positivity) (unitBallVolume_pos n).le) (pow_nonneg (by positivity) n)
      have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hm
      rwa [ENNReal.toReal_natCast, ENNReal.toReal_ofReal hnn] at h
    have htend : Tendsto (fun k : ℕ =>
        (2 : ℝ)⁻¹ ^ n * unitBallVolume n * (R + 1 / ((k : ℝ) + 1)) ^ n) atTop
        (𝓝 ((2 : ℝ)⁻¹ ^ n * unitBallVolume n * R ^ n)) := by
      have h0 : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using ((tendsto_const_nhds.add h0).pow n).const_mul ((2 : ℝ)⁻¹ ^ n * unitBallVolume n)
    exact ge_of_tendsto htend (Eventually.of_forall hle_all)

/-- Limit form of Lemma `lem:cube`:
`lim_{s → ∞} s^{-n} #{j ∈ (ℕ_{≥1})^n : |j| ≤ s / π} = W_n`. -/
theorem tendsto_posLatticeBall_div_pow (n : ℕ) :
    Tendsto (fun s : ℝ => s⁻¹ ^ n * ((posLatticeBall n (s / Real.pi)).ncard : ℝ))
      atTop (𝓝 (weylConstant n)) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hcoeff : (2 : ℝ)⁻¹ ^ n * unitBallVolume n * Real.pi⁻¹ ^ n = weylConstant n := by
    unfold weylConstant
    rw [div_eq_mul_inv, mul_pow, mul_inv, mul_comm (unitBallVolume n)]
    simp only [inv_pow]
    ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := fun s : ℝ => weylConstant n * (1 - Real.pi * Real.sqrt n / s) ^ n)
    (h := fun _ : ℝ => weylConstant n) ?_ tendsto_const_nhds ?_ ?_
  · have hsub : Tendsto (fun s : ℝ => (1 - Real.pi * Real.sqrt n / s) ^ n) atTop (𝓝 1) := by
      have h0 : Tendsto (fun s : ℝ => Real.pi * Real.sqrt n / s) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      have h1 := ((tendsto_const_nhds (x := (1 : ℝ))).sub h0).pow n
      simpa using h1
    simpa using hsub.const_mul (weylConstant n)
  · filter_upwards [eventually_gt_atTop (Real.pi * Real.sqrt n)] with s hs
    have hs_pos : 0 < s := lt_of_le_of_lt (by positivity) hs
    have hR : Real.sqrt n < s / Real.pi := (lt_div_iff₀ hpi).mpr (by linarith)
    have hb := (posLatticeBall_card_bounds n hR).1
    calc weylConstant n * (1 - Real.pi * Real.sqrt n / s) ^ n
        = (2 : ℝ)⁻¹ ^ n * unitBallVolume n * Real.pi⁻¹ ^ n * (1 - Real.pi * Real.sqrt n / s) ^ n := by
            rw [hcoeff]
      _ = s⁻¹ ^ n * ((2 : ℝ)⁻¹ ^ n * unitBallVolume n * (s / Real.pi - Real.sqrt n) ^ n) := by
            have : s⁻¹ * (s / Real.pi - Real.sqrt n) = Real.pi⁻¹ * (1 - Real.pi * Real.sqrt n / s) := by
              field_simp [hs_pos.ne', hpi.ne']
            rw [show s⁻¹ ^ n * ((2 : ℝ)⁻¹ ^ n * unitBallVolume n * (s / Real.pi - Real.sqrt n) ^ n) =
                (2 : ℝ)⁻¹ ^ n * unitBallVolume n * (s⁻¹ * (s / Real.pi - Real.sqrt n)) ^ n by
                rw [mul_pow]; ring, this, mul_pow]
            ring
      _ ≤ s⁻¹ ^ n * ((posLatticeBall n (s / Real.pi)).ncard : ℝ) :=
            mul_le_mul_of_nonneg_left hb (by positivity)
  · filter_upwards [eventually_gt_atTop (Real.pi * Real.sqrt n)] with s hs
    have hs_pos : 0 < s := lt_of_le_of_lt (by positivity) hs
    have hR : Real.sqrt n < s / Real.pi := (lt_div_iff₀ hpi).mpr (by linarith)
    have hb := (posLatticeBall_card_bounds n hR).2
    calc s⁻¹ ^ n * ((posLatticeBall n (s / Real.pi)).ncard : ℝ)
        ≤ s⁻¹ ^ n * ((2 : ℝ)⁻¹ ^ n * unitBallVolume n * (s / Real.pi) ^ n) :=
            mul_le_mul_of_nonneg_left hb (by positivity)
      _ = (2 : ℝ)⁻¹ ^ n * unitBallVolume n * Real.pi⁻¹ ^ n := by
            have : s⁻¹ * (s / Real.pi) = Real.pi⁻¹ := by field_simp [hs_pos.ne', hpi.ne']
            rw [show s⁻¹ ^ n * ((2 : ℝ)⁻¹ ^ n * unitBallVolume n * (s / Real.pi) ^ n) =
                (2 : ℝ)⁻¹ ^ n * unitBallVolume n * (s⁻¹ * (s / Real.pi)) ^ n by
                rw [mul_pow]; ring, this]
      _ = weylConstant n := hcoeff

end DirichletHalfOrder
