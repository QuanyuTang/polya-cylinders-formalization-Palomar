module

public import Mathlib
public import NeumannHalfOrder.Defs
public import NeumannHalfOrder.Constants
public import NeumannHalfOrder.LinePotential

/-!
# Transverse frequencies, shifted lattice, and strictness of the shifted bound

This module formalizes Sections 4 and 5 (`def:lattice`, `lem:waves`, `def:trial`,
`lem:trace-slice`, `lem:trial`, `prop:shift`, `lem:average`, `lem:strict-shift`, `prop:high`):
* `shiftedMom h θ k = θ + h • k`
* `activeSet h L θ = {k ∈ ℤ^n : |θ + h k|² < L}`
* `shiftedSum h L θ = ∑_{k ∈ S(θ)} (L - |θ + h k|²)`
* `continuous_shiftedSum`, `shiftedSum_periodic`, `shiftedSum_average` (`lem:average`).
* `exists_strict_shift`: some `θ ∈ [-h/2, h/2)^n` satisfies `F(θ) > F̄` (`lem:strict-shift`).
* `planeWave`, `planeWave_orthonormal` (`lem:waves`).
* `slicePotential`, `slicePotential_trace` (`def:trial`, `lem:trace-slice`).
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Real BigOperators Complex Topology

namespace NeumannHalfOrder

/-- Shifted lattice momentum `p_k(θ) = θ + h k ∈ ℝ^n`. -/
noncomputable def shiftedMom {n : ℕ} (h : ℝ) (θ : EuclideanSpace ℝ (Fin n)) (k : Fin n → ℤ) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i : Fin n => θ i + h * (k i : ℝ))

/-- The active finite set `S(θ) = {k ∈ ℤ^n : |θ + h k|² < L}` (Definition `def:lattice`). -/
noncomputable def activeSet {n : ℕ} (h L : ℝ) (θ : EuclideanSpace ℝ (Fin n)) :
    Set (Fin n → ℤ) :=
  {k | ‖shiftedMom h θ k‖ ^ 2 < L}

/-- Bounding box ensuring `activeSet h L θ` is contained in a fixed finite set when `‖θ‖ ≤ A`. -/
lemma activeSet_subset_box {n : ℕ} {h L A : ℝ} (hh : 0 < h) (_hL : 0 < L)
    {θ : EuclideanSpace ℝ (Fin n)} (hθ : ‖θ‖ ≤ A) :
    let B : ℤ := Nat.ceil ((A + Real.sqrt L) / h)
    activeSet h L θ ⊆ {k : Fin n → ℤ | ∀ i : Fin n, |k i| ≤ B} := by
  intro B k hk i
  have hnorm : ‖shiftedMom h θ k‖ < Real.sqrt L :=
    (Real.lt_sqrt (norm_nonneg _)).mpr hk
  have hci : |θ i + h * (k i : ℝ)| ≤ ‖shiftedMom h θ k‖ := by
    have := PiLp.norm_apply_le (shiftedMom h θ k) i
    simpa [shiftedMom, Real.norm_eq_abs] using this
  have hθi : |θ i| ≤ A := by
    have := PiLp.norm_apply_le θ i
    rw [Real.norm_eq_abs] at this
    exact this.trans hθ
  have htri : h * |(k i : ℝ)| ≤ |θ i + h * (k i : ℝ)| + |θ i| := by
    have := abs_sub (θ i + h * (k i : ℝ)) (θ i)
    simp only [add_sub_cancel_left] at this
    rwa [abs_mul, abs_of_pos hh] at this
  have hkle : |(k i : ℝ)| ≤ (A + Real.sqrt L) / h := by
    rw [le_div_iff₀ hh]; linarith
  have hB : (A + Real.sqrt L) / h ≤ (B : ℝ) := by
    dsimp [B]; exact_mod_cast Nat.le_ceil ((A + Real.sqrt L) / h)
  exact_mod_cast hkle.trans hB

/-- Finiteness of `activeSet h L θ` (Definition `def:lattice`). -/
lemma activeSet_finite {n : ℕ} {h L : ℝ} (hh : 0 < h) (hL : 0 < L)
    (θ : EuclideanSpace ℝ (Fin n)) :
    (activeSet h L θ).Finite := by
  set B : ℤ := (Nat.ceil ((‖θ‖ + Real.sqrt L) / h) : ℤ)
  have hfin : ({k : Fin n → ℤ | ∀ i : Fin n, |k i| ≤ B}).Finite := by
    have heq : {k : Fin n → ℤ | ∀ i : Fin n, |k i| ≤ B} =
        Set.pi Set.univ (fun _ : Fin n => Set.Icc (-B) B) := by
      ext k
      simp only [Set.mem_ofPred_eq, Set.mem_univ_pi, Set.mem_Icc, abs_le]
    rw [heq]
    exact Set.Finite.pi (fun _ => Set.finite_Icc (-B) B)
  exact hfin.subset (activeSet_subset_box hh hL le_rfl)

/-- The shifted lattice sum `F(θ) = ∑_{k ∈ ℤ^n} (L - |θ + h k|²)_+`. -/
noncomputable def shiftedSum {n : ℕ} (h L : ℝ) (θ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑' k : Fin n → ℤ, max (L - ‖shiftedMom h θ k‖ ^ 2) 0

/-- On any ball `‖θ‖ ≤ A`, `shiftedSum` equals a fixed finite sum over the box `[-B, B]^n`. -/
lemma shiftedSum_eq_finset_sum {n : ℕ} {h L A : ℝ} (hh : 0 < h) (hL : 0 < L)
    {θ : EuclideanSpace ℝ (Fin n)} (hθ : ‖θ‖ ≤ A) :
    let B : ℤ := Nat.ceil ((A + Real.sqrt L) / h)
    let box : Finset (Fin n → ℤ) := Fintype.piFinset (fun _ : Fin n => Finset.Icc (-B) B)
    shiftedSum h L θ = ∑ k ∈ box, max (L - ‖shiftedMom h θ k‖ ^ 2) 0 := by
  intro B box
  refine tsum_eq_sum fun k hk => ?_
  have hnot : k ∉ activeSet h L θ := by
    intro hmem
    have hsub := activeSet_subset_box hh hL hθ hmem
    apply hk
    simp only [box, Fintype.mem_piFinset, Finset.mem_Icc]
    intro i; exact abs_le.mp (hsub i)
  simp only [activeSet, Set.mem_ofPred_eq, not_lt] at hnot
  exact max_eq_right (sub_nonpos.mpr hnot)

lemma continuous_shiftedMom {n : ℕ} (h : ℝ) (k : Fin n → ℤ) :
    Continuous (fun θ : EuclideanSpace ℝ (Fin n) => shiftedMom h θ k) := by
  exact (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toLinearMap.continuous_of_finiteDimensional.comp
    (continuous_pi fun i => (EuclideanSpace.proj i).continuous.add continuous_const)

/-- Continuity of `shiftedSum h L` (Lemma `lem:average`). -/
theorem continuous_shiftedSum {n : ℕ} {h L : ℝ} (hh : 0 < h) (hL : 0 < L) :
    Continuous (shiftedSum h L : EuclideanSpace ℝ (Fin n) → ℝ) := by
  rw [continuous_iff_continuousAt]
  intro θ0
  set A : ℝ := ‖θ0‖ + 1
  set B : ℤ := (Nat.ceil ((A + Real.sqrt L) / h) : ℤ)
  set box : Finset (Fin n → ℤ) := Fintype.piFinset (fun _ : Fin n => Finset.Icc (-B) B)
  have heq : shiftedSum h L =ᶠ[𝓝 θ0]
      fun θ => ∑ k ∈ box, max (L - ‖shiftedMom h θ k‖ ^ 2) 0 := by
    filter_upwards [Metric.ball_mem_nhds θ0 one_pos] with θ hθ
    have hle : ‖θ‖ ≤ A := by
      rw [Metric.mem_ball, dist_eq_norm] at hθ
      have := norm_add_le (θ - θ0) θ0
      simp only [sub_add_cancel] at this
      linarith
    exact shiftedSum_eq_finset_sum hh hL hle
  refine ContinuousAt.congr ?_ heq.symm
  have hcont_sum : Continuous (fun θ : EuclideanSpace ℝ (Fin n) =>
      ∑ k ∈ box, max (L - ‖shiftedMom h θ k‖ ^ 2) 0) := by
    classical
    refine Finset.induction_on box continuous_const fun a s ha ih => ?_
    simp_rw [Finset.sum_insert ha]
    exact ((continuous_const.sub ((continuous_shiftedMom h a).norm.pow 2)).max continuous_const).add ih
  exact hcont_sum.continuousAt

/-- `h ℤ^n`-periodicity of `shiftedSum h L` (Lemma `lem:average`). -/
theorem shiftedSum_periodic {n : ℕ} (h L : ℝ) (θ : EuclideanSpace ℝ (Fin n)) (m : Fin n → ℤ) :
    shiftedSum h L (shiftedMom h θ m) = shiftedSum h L θ := by
  unfold shiftedSum
  have heq : (fun k : Fin n → ℤ => max (L - ‖shiftedMom h (shiftedMom h θ m) k‖ ^ 2) 0) =
      fun k : Fin n → ℤ => max (L - ‖shiftedMom h θ (m + k)‖ ^ 2) 0 := by
    ext k; congr 3; congr 1; ext i; simp [shiftedMom, Int.cast_add]; ring
  rw [heq]
  exact (Equiv.addLeft m).tsum_eq (fun k => max (L - ‖shiftedMom h θ k‖ ^ 2) 0)

/-- The fundamental cell `C = [-h/2, h/2)^n ⊂ ℝ^n` (Lemma `lem:average`). -/
def fundamentalCell (n : ℕ) (h : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {θ | ∀ i : Fin n, θ i ∈ Set.Ico (-h / 2) (h / 2)}

lemma measurableSet_fundamentalCell (n : ℕ) (h : ℝ) :
    MeasurableSet (fundamentalCell n h) := by
  have heq : fundamentalCell n h =
      (WithLp.equiv 2 (Fin n → ℝ)) ⁻¹' Set.pi Set.univ (fun _ : Fin n => Set.Ico (-h / 2) (h / 2)) := by
    ext θ; simp [fundamentalCell]
  rw [heq]
  exact (MeasurableSet.univ_pi fun _ => measurableSet_Ico).preimage
    (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toLinearMap.continuous_of_finiteDimensional.measurable

lemma fundamentalCell_subset_closedBall (n : ℕ) {h : ℝ} (hh : 0 < h) :
    fundamentalCell n h ⊆ Metric.closedBall 0 (Real.sqrt n * h) := by
  intro θ hθ
  rw [Metric.mem_closedBall, dist_zero_right]
  have hsq : ‖θ‖ ^ 2 ≤ (n : ℝ) * h ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ i : Fin n, ‖θ i‖ ^ 2
        ≤ ∑ _i : Fin n, h ^ 2 := Finset.sum_le_sum fun i _ => by
          have hi := hθ i; rw [Real.norm_eq_abs]
          have : |θ i| ≤ h := by rw [abs_le]; constructor <;> linarith [hi.1, hi.2]
          nlinarith [abs_nonneg (θ i)]
      _ = (n : ℝ) * h ^ 2 := by simp
  exact (sq_le_sq₀ (norm_nonneg θ) (by positivity)).mp (by
    calc ‖θ‖ ^ 2 ≤ (n : ℝ) * h ^ 2 := hsq
      _ = (Real.sqrt n * h) ^ 2 := by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)])

/-- Volume of the fundamental cell `C` is `h^n`. -/
lemma volume_fundamentalCell (n : ℕ) {h : ℝ} (hh : 0 < h) :
    (volume (fundamentalCell n h)).toReal = h ^ n := by
  have heq : fundamentalCell n h =
      (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm ⁻¹'
        Set.pi Set.univ (fun _ : Fin n => Set.Ico (-h / 2) (h / 2)) := by
    ext θ; simp [fundamentalCell]
  rw [heq, (PiLp.volume_preserving_ofLp (ι := Fin n)).measure_preimage_equiv]
  simp only [Real.volume_pi_Ico, Finset.prod_const, Finset.card_fin]
  have hlen : h / 2 - -h / 2 = h := by ring
  rw [hlen, ENNReal.toReal_pow, ENNReal.toReal_ofReal hh.le]

lemma volume_fundamentalCell_ne_top (n : ℕ) {h : ℝ} (hh : 0 < h) :
    volume (fundamentalCell n h) ≠ ⊤ :=
  ne_top_of_le_ne_top (measure_closedBall_lt_top.ne) (measure_mono (fundamentalCell_subset_closedBall n hh))

/-- Lemma `lem:average`: cell average equals `h^{-n} ∫_{ℝ^n} (L - ‖p‖²)_+ dp`. -/
theorem shiftedSum_average {n : ℕ} {h L : ℝ} (hh : 0 < h) (hL : 0 < L) :
    h ^ (-(n : ℤ)) * ∫ θ in fundamentalCell n h, shiftedSum h L θ =
      h ^ (-(n : ℤ)) * ∫ p : EuclideanSpace ℝ (Fin n), max (L - ‖p‖ ^ 2) 0 := by
  congr 1
  let cell (k : Fin n → ℤ) : Set (EuclideanSpace ℝ (Fin n)) :=
    (fun θ => shiftedMom h θ k) '' fundamentalCell n h
  let vec (k : Fin n → ℤ) : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 (fun i : Fin n => h * (k i : ℝ))
  have hmom_eq : ∀ θ k, shiftedMom h θ k = θ + vec k := fun θ k => by
    ext i; simp [shiftedMom, vec]
  have hcell_eq_pre : ∀ k : Fin n → ℤ, cell k = (fun p => p - vec k) ⁻¹' fundamentalCell n h := by
    intro k; ext p
    simp only [cell, Set.mem_image, Set.mem_preimage, hmom_eq]
    exact ⟨fun ⟨θ, hθ, he⟩ => by simpa [← he] using hθ,
      fun hp => ⟨p - vec k, hp, sub_add_cancel p (vec k)⟩⟩
  have hcell_meas : ∀ k : Fin n → ℤ, MeasurableSet (cell k) := fun k => by
    rw [hcell_eq_pre]
    exact (measurableSet_fundamentalCell n h).preimage (measurable_sub_const (vec k))
  -- Cells `C + h k` partition `ℝ^n` pairwise disjointly.
  have hcell_mem : ∀ (p : EuclideanSpace ℝ (Fin n)) (k : Fin n → ℤ),
      p ∈ cell k ↔ ∀ i : Fin n, k i = ⌊p i / h + 1 / 2⌋ := by
    intro p k
    rw [hcell_eq_pre]
    simp only [fundamentalCell, Set.mem_preimage, Set.mem_ofPred_eq, PiLp.sub_apply, vec,
      Set.mem_Ico]
    refine forall_congr' fun i => ?_
    constructor
    · rintro ⟨h1, h2⟩
      have ha : (k i : ℝ) ≤ p i / h + 1 / 2 := by
        rw [show p i / h + 1 / 2 = (p i + h / 2) / h by field_simp [hh.ne'], le_div_iff₀ hh]; linarith
      have hb : p i / h + 1 / 2 < (k i : ℝ) + 1 := by
        rw [show p i / h + 1 / 2 = (p i + h / 2) / h by field_simp [hh.ne'], div_lt_iff₀ hh]; linarith
      have hle : k i ≤ ⌊p i / h + 1 / 2⌋ := Int.le_floor.mpr ha
      have hlt : ⌊p i / h + 1 / 2⌋ < k i + 1 := Int.floor_lt.mpr (by push_cast; exact hb)
      omega
    · intro hk
      rw [hk]
      have ha : (⌊p i / h + 1 / 2⌋ : ℝ) ≤ p i / h + 1 / 2 := Int.floor_le _
      have hb : p i / h + 1 / 2 < (⌊p i / h + 1 / 2⌋ : ℝ) + 1 := Int.lt_floor_add_one _
      have ha' := mul_le_mul_of_nonneg_left ha hh.le
      have hb' := mul_lt_mul_of_pos_left hb hh
      have hmul : h * (p i / h + 1 / 2) = p i + h / 2 := by field_simp [hh.ne']
      rw [hmul] at ha' hb'
      exact ⟨by linarith, by linarith⟩
  have hdisj : Pairwise (fun k l : Fin n → ℤ => Disjoint (cell k) (cell l)) := by
    intro k l hkl
    rw [Set.disjoint_left]
    intro p hk hl
    apply hkl; ext i
    exact ((hcell_mem p k).mp hk i).trans ((hcell_mem p l).mp hl i).symm
  -- Choose a finite box `box` covering all cells meeting `{‖p‖ < √L}`.
  set B : ℤ := Nat.ceil (Real.sqrt L / h) + 1
  set box : Finset (Fin n → ℤ) := Fintype.piFinset (fun _ : Fin n => Finset.Icc (-B) B)
  have hzero_outside : ∀ (k : Fin n → ℤ), k ∉ box → ∀ p ∈ cell k,
      max (L - ‖p‖ ^ 2) 0 = 0 := by
    intro k hk p hp
    have hθ : p - vec k ∈ fundamentalCell n h := by rwa [hcell_eq_pre] at hp
    have hnot : ∃ i, B < |k i| := by
      simp only [box, Fintype.mem_piFinset, Finset.mem_Icc] at hk
      push Not at hk
      obtain ⟨i, hi⟩ := hk
      refine ⟨i, ?_⟩
      by_cases h1 : -B ≤ k i
      · have h2 := hi h1; rw [abs_of_pos (by omega)]; exact h2
      · rw [abs_of_neg (by omega)]; omega
    obtain ⟨i, hi⟩ := hnot
    have hB_ge : Real.sqrt L / h + 1 ≤ (B : ℝ) := by
      dsimp [B]; push_cast; linarith [Nat.le_ceil (Real.sqrt L / h)]
    have hki : Real.sqrt L / h + 1 < |(k i : ℝ)| := hB_ge.trans_lt (by exact_mod_cast hi)
    have hθi : |p i - h * (k i : ℝ)| ≤ h / 2 := by
      have hi' := hθ i
      simp only [PiLp.sub_apply, vec, Set.mem_Ico] at hi'
      rw [abs_le]; constructor <;> linarith [hi'.1, hi'.2]
    have hcomp : Real.sqrt L < |p i| := by
      have h1 : h * |(k i : ℝ)| - |p i - h * (k i : ℝ)| ≤ |p i| := by
        have := abs_sub_abs_le_abs_sub (h * (k i : ℝ)) (h * (k i : ℝ) - p i)
        rw [show h * (k i : ℝ) - (h * (k i : ℝ) - p i) = p i by ring, abs_sub_comm] at this
        rwa [abs_mul, abs_of_pos hh] at this
      have h2 : Real.sqrt L + h < h * |(k i : ℝ)| := by
        have := mul_lt_mul_of_pos_left hki hh
        rw [mul_add, mul_div_cancel₀ _ hh.ne', mul_one] at this; exact this
      linarith
    have hnorm_gt : Real.sqrt L < ‖p‖ :=
      hcomp.trans_le (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le p i)
    have hsq : L ≤ ‖p‖ ^ 2 := by
      have := pow_le_pow_left₀ (Real.sqrt_nonneg L) hnorm_gt.le 2
      rwa [Real.sq_sqrt hL.le] at this
    exact max_eq_right (sub_nonpos.mpr hsq)
  have hcell_sum_eq : ∫ θ in fundamentalCell n h, shiftedSum h L θ =
      ∑ k ∈ box, ∫ θ in fundamentalCell n h, max (L - ‖shiftedMom h θ k‖ ^ 2) 0 := by
    have hcongr : ∫ θ in fundamentalCell n h, shiftedSum h L θ =
        ∫ θ in fundamentalCell n h, ∑ k ∈ box, max (L - ‖shiftedMom h θ k‖ ^ 2) 0 := by
      refine setIntegral_congr_fun (measurableSet_fundamentalCell n h) fun θ hθ => ?_
      refine tsum_eq_sum fun k hk => ?_
      exact hzero_outside k hk (shiftedMom h θ k) ⟨θ, hθ, rfl⟩
    rw [hcongr]
    classical
    have hint_k : ∀ k : Fin n → ℤ,
        IntegrableOn (fun θ : EuclideanSpace ℝ (Fin n) => max (L - ‖shiftedMom h θ k‖ ^ 2) 0)
          (fundamentalCell n h) volume := fun k =>
      ((continuous_const.sub ((continuous_shiftedMom h k).norm.pow 2)).max continuous_const).continuousOn.integrableOn_compact
        (isCompact_closedBall 0 (Real.sqrt n * h)) |>.mono_set (fundamentalCell_subset_closedBall n hh)
    refine Finset.induction_on box (by simp) fun a s ha ih => ?_
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hint_k a) (by
      clear ih ha a
      refine Finset.induction_on s (by simp) fun b t hb iht => ?_
      simp_rw [Finset.sum_insert hb]
      exact (hint_k b).add iht), ih]
  rw [hcell_sum_eq]
  -- Translate each cell integral to `∫_{cell k} (L - ‖p‖²)_+ dp`.
  have htrans : ∀ k : Fin n → ℤ,
      ∫ θ in fundamentalCell n h, max (L - ‖shiftedMom h θ k‖ ^ 2) 0 =
        ∫ p in cell k, max (L - ‖p‖ ^ 2) 0 := by
    intro k
    simp_rw [hmom_eq]
    rw [hcell_eq_pre,
      ← integral_indicator (measurableSet_fundamentalCell n h),
      ← integral_indicator ((measurableSet_fundamentalCell n h).preimage (measurable_sub_const (vec k)))]
    have heq := MeasureTheory.integral_add_right_eq_self (μ := volume)
      (fun p : EuclideanSpace ℝ (Fin n) =>
        Set.indicator ((fun q => q - vec k) ⁻¹' fundamentalCell n h)
          (fun q => max (L - ‖q‖ ^ 2) 0) p) (vec k)
    have hfn : ∀ θ, Set.indicator ((fun q => q - vec k) ⁻¹' fundamentalCell n h)
        (fun q => max (L - ‖q‖ ^ 2) 0) (θ + vec k) =
        Set.indicator (fundamentalCell n h) (fun θ => max (L - ‖θ + vec k‖ ^ 2) 0) θ := by
      intro θ
      by_cases hθ : θ ∈ fundamentalCell n h <;> simp [hθ]
    simpa [hfn] using heq
  simp_rw [htrans]
  have hint_pos : Integrable (fun p : EuclideanSpace ℝ (Fin n) => max (L - ‖p‖ ^ 2) 0) volume := by
    refine Continuous.integrable_of_hasCompactSupport
      ((continuous_const.sub (continuous_norm.pow 2)).max continuous_const) ?_
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (Real.sqrt L)) fun p hp => ?_
    simp only [Function.mem_support, ne_eq, max_eq_right_iff, not_le] at hp
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (Real.le_sqrt (norm_nonneg p) hL.le).mpr (by linarith)
  have hbiu : ∫ p in ⋃ k ∈ box, cell k, max (L - ‖p‖ ^ 2) 0 =
      ∑ k ∈ box, ∫ p in cell k, max (L - ‖p‖ ^ 2) 0 :=
    MeasureTheory.integral_biUnion_finset box (fun k _ => hcell_meas k)
      (fun k _ l _ hkl => hdisj hkl) (fun k _ => hint_pos.integrableOn)
  rw [← hbiu]
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp => ?_
  let k0 : Fin n → ℤ := fun i => ⌊p i / h + 1 / 2⌋
  have hp_in : p ∈ cell k0 := (hcell_mem p k0).mpr fun _ => rfl
  have hk0_not : k0 ∉ box := fun hk => hp (Set.mem_biUnion hk hp_in)
  exact hzero_outside k0 hk0_not p hp_in

/-- Lemma `lem:strict-shift`: for `n ≥ 1`, `h > 0`, `L > 0`, there exists `θ ∈ [-h/2, h/2)^n`
such that `F(θ) > F̄`. -/
theorem exists_strict_shift {n : ℕ} (hn : 1 ≤ n) {h L : ℝ} (hh : 0 < h) (hL : 0 < L) :
    ∃ θ ∈ fundamentalCell n h,
      h ^ (-(n : ℤ)) * ∫ p : EuclideanSpace ℝ (Fin n), max (L - ‖p‖ ^ 2) 0 <
        shiftedSum h L θ := by
  have havg := shiftedSum_average (n := n) hh hL
  set Fbar := h ^ (-(n : ℤ)) * ∫ θ in fundamentalCell n h, shiftedSum h L θ
  rw [← havg]
  by_contra hall
  push Not at hall
  let i0 : Fin n := ⟨0, by omega⟩
  let e0 : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i0 1
  set c : ℝ := min (h / 2) (Real.sqrt L)
  have hc : 0 < c := lt_min (by linarith) (Real.sqrt_pos.mpr hL)
  set B : ℤ := (Nat.ceil ((c + Real.sqrt L) / h) : ℤ)
  set box : Finset (Fin n → ℤ) := Fintype.piFinset (fun _ : Fin n => Finset.Icc (-B) B)
  let bad : Set ℝ := ⋃ k ∈ box, {t : ℝ | ‖shiftedMom h (t • e0) k‖ ^ 2 = L}
  have hbad_fin : bad.Finite := by
    refine box.finite_toSet.biUnion fun k _ => ?_
    have hquad : ∀ t : ℝ, ‖shiftedMom h (t • e0) k‖ ^ 2 = L ↔
        (t + h * (k i0 : ℝ)) ^ 2 = L - ∑ i ∈ Finset.univ.erase i0, (h * (k i : ℝ)) ^ 2 := by
      intro t
      rw [EuclideanSpace.norm_sq_eq, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i0)]
      have h0 : ‖(shiftedMom h (t • e0) k) i0‖ ^ 2 = (t + h * (k i0 : ℝ)) ^ 2 := by
        simp [shiftedMom, e0]
      have hrest : ∀ i ∈ Finset.univ.erase i0,
          ‖(shiftedMom h (t • e0) k) i‖ ^ 2 = (h * (k i : ℝ)) ^ 2 := by
        intro i hi
        have hne : i ≠ i0 := (Finset.mem_erase.mp hi).1
        simp [shiftedMom, e0, hne, Real.norm_eq_abs, sq_abs, mul_pow]
      rw [h0, Finset.sum_congr rfl hrest]
      constructor <;> intro H <;> linarith
    set rhs := L - ∑ i ∈ Finset.univ.erase i0, (h * (k i : ℝ)) ^ 2
    have hsub : {t : ℝ | ‖shiftedMom h (t • e0) k‖ ^ 2 = L} ⊆
        {-h * (k i0 : ℝ) + Real.sqrt rhs, -h * (k i0 : ℝ) - Real.sqrt rhs} := by
      intro t ht
      change ‖shiftedMom h (t • e0) k‖ ^ 2 = L at ht
      rw [hquad] at ht
      have habs : |t + h * (k i0 : ℝ)| = Real.sqrt rhs := by
        rw [← ht, Real.sqrt_sq_eq_abs]
      rcases eq_or_eq_neg_of_abs_eq habs with heq | heq
      · left; rw [show t = (t + h * (k i0 : ℝ)) - h * (k i0 : ℝ) by ring, heq]; ring
      · right; rw [Set.mem_singleton_iff, show t = (t + h * (k i0 : ℝ)) - h * (k i0 : ℝ) by ring, heq]; ring
    exact (Set.toFinite _).subset hsub
  have hnonempty_open : ∃ t u : ℝ, 0 < u ∧ Set.Icc (t - u) (t + u) ⊆ Set.Ioo (-c) c \ bad := by
    obtain ⟨t, ht_in⟩ : (Set.Ioo (-c) c \ bad).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hempty
      exact (Set.Ioo_infinite (by linarith : -c < c)) (hbad_fin.subset hempty)
    have hopen : IsOpen (Set.Ioo (-c) c \ bad) := isOpen_Ioo.sdiff hbad_fin.isClosed
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen t ht_in
    refine ⟨t, ε / 2, by linarith, fun s hs => hball ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  obtain ⟨t, u, hu, hIcc⟩ := hnonempty_open
  set S : Finset (Fin n → ℤ) := box.filter (fun k => ‖shiftedMom h (t • e0) k‖ ^ 2 < L)
  have hS_ne : S.Nonempty := by
    refine ⟨0, Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
    · simp only [box, Fintype.mem_piFinset, Finset.mem_Icc, Pi.zero_apply]
      intro i; exact ⟨by dsimp [B]; omega, by dsimp [B]; omega⟩
    · have ht_mem := (hIcc (show t ∈ Set.Icc (t - u) (t + u) from ⟨by linarith, by linarith⟩)).1
      have hnorm : ‖shiftedMom h (t • e0) 0‖ = |t| := by
        have hsq : ‖shiftedMom h (t • e0) 0‖ ^ 2 = |t| ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i0)]
          simp [shiftedMom, e0, Real.norm_eq_abs]
        exact (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp hsq
      rw [hnorm]
      have : |t| < Real.sqrt L := (abs_lt.mpr ht_mem).trans_le (min_le_right _ _)
      have := pow_lt_pow_left₀ this (abs_nonneg t) two_ne_zero
      rwa [Real.sq_sqrt hL.le] at this
  have hconst_act : ∀ s ∈ Set.Icc (t - u) (t + u),
      shiftedSum h L (s • e0) = ∑ k ∈ S, (L - ‖shiftedMom h (s • e0) k‖ ^ 2) := by
    intro s hs
    have hs_mem := (hIcc hs).1
    have hnorm_e0 : ‖e0‖ = 1 := by
      have hsq : ‖e0‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single i0]
        · simp [e0]
        · intro i _ hi; simp [e0, hi]
        · intro hi; exact absurd (Finset.mem_univ i0) hi
      exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by linarith)
    have hnorm_s : ‖s • e0‖ ≤ c := by
      rw [norm_smul, Real.norm_eq_abs, hnorm_e0, mul_one]
      exact (abs_lt.mpr hs_mem).le
    rw [shiftedSum_eq_finset_sum hh hL hnorm_s]
    have hsign : ∀ k ∈ box, ‖shiftedMom h (s • e0) k‖ ^ 2 < L ↔ ‖shiftedMom h (t • e0) k‖ ^ 2 < L := by
      intro k hk
      let f : ℝ → ℝ := fun r => ‖shiftedMom h (r • e0) k‖ ^ 2 - L
      have hf_cont : Continuous f :=
        (((continuous_shiftedMom h k).comp (continuous_id.smul continuous_const)).norm.pow 2).sub continuous_const
      have hf_ne : ∀ r ∈ Set.Icc (t - u) (t + u), f r ≠ 0 := fun r hr hzero =>
        (hIcc hr).2 (Set.mem_biUnion hk (sub_eq_zero.mp hzero))
      have ht_in_I : t ∈ Set.Icc (t - u) (t + u) := ⟨by linarith, by linarith⟩
      constructor
      · intro hfs
        by_contra hft
        have hft_pos : 0 < f t := lt_of_le_of_ne (sub_nonneg.mpr (le_of_not_gt hft)) (hf_ne t ht_in_I).symm
        have hex : ∃ r ∈ Set.Icc (t - u) (t + u), f r = 0 := by
          rcases le_total s t with hst | hts
          · obtain ⟨r, hr, hfr⟩ := intermediate_value_Icc hst hf_cont.continuousOn ⟨(sub_neg.mpr hfs).le, hft_pos.le⟩
            exact ⟨r, ⟨hs.1.trans hr.1, hr.2.trans ht_in_I.2⟩, hfr⟩
          · obtain ⟨r, hr, hfr⟩ := intermediate_value_Icc' hts hf_cont.continuousOn ⟨(sub_neg.mpr hfs).le, hft_pos.le⟩
            exact ⟨r, ⟨ht_in_I.1.trans hr.1, hr.2.trans hs.2⟩, hfr⟩
        obtain ⟨r, hr, hfr⟩ := hex
        exact hf_ne r hr hfr
      · intro hft
        by_contra hfs
        have hfs_pos : 0 < f s := lt_of_le_of_ne (sub_nonneg.mpr (le_of_not_gt hfs)) (hf_ne s hs).symm
        have hex : ∃ r ∈ Set.Icc (t - u) (t + u), f r = 0 := by
          rcases le_total t s with hts | hst
          · obtain ⟨r, hr, hfr⟩ := intermediate_value_Icc hts hf_cont.continuousOn ⟨(sub_neg.mpr hft).le, hfs_pos.le⟩
            exact ⟨r, ⟨ht_in_I.1.trans hr.1, hr.2.trans hs.2⟩, hfr⟩
          · obtain ⟨r, hr, hfr⟩ := intermediate_value_Icc' hst hf_cont.continuousOn ⟨(sub_neg.mpr hft).le, hfs_pos.le⟩
            exact ⟨r, ⟨hs.1.trans hr.1, hr.2.trans ht_in_I.2⟩, hfr⟩
        obtain ⟨r, hr, hfr⟩ := hex
        exact hf_ne r hr hfr
    have hsplit_sum : ∑ k ∈ box, max (L - ‖shiftedMom h (s • e0) k‖ ^ 2) 0 =
        ∑ k ∈ box.filter (fun k => ‖shiftedMom h (s • e0) k‖ ^ 2 < L),
          max (L - ‖shiftedMom h (s • e0) k‖ ^ 2) 0 := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun k hk hnot => ?_
      simp only [Finset.mem_filter, hk, true_and, not_lt] at hnot
      exact max_eq_right (sub_nonpos.mpr hnot)
    rw [hsplit_sum, Finset.filter_congr hsign]
    refine Finset.sum_congr rfl fun k hk => ?_
    exact max_eq_left (sub_nonneg.mpr ((hsign k (Finset.mem_filter.mp hk).1).mpr (Finset.mem_filter.mp hk).2).le)
  have hdiff : shiftedSum h L ((t + u) • e0) + shiftedSum h L ((t - u) • e0) -
      2 * shiftedSum h L (t • e0) = -2 * (S.card : ℝ) * u ^ 2 := by
    rw [hconst_act (t + u) ⟨by linarith, le_rfl⟩,
        hconst_act (t - u) ⟨le_rfl, by linarith⟩,
        hconst_act t ⟨by linarith, by linarith⟩,
        Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    have hterm : ∀ k ∈ S,
        (L - ‖shiftedMom h ((t + u) • e0) k‖ ^ 2) + (L - ‖shiftedMom h ((t - u) • e0) k‖ ^ 2) -
        2 * (L - ‖shiftedMom h (t • e0) k‖ ^ 2) = -2 * u ^ 2 := by
      intro k _
      have hsq : ∀ r : ℝ, ‖shiftedMom h (r • e0) k‖ ^ 2 =
          (r + h * (k i0 : ℝ)) ^ 2 + ∑ i ∈ Finset.univ.erase i0, (h * (k i : ℝ)) ^ 2 := by
        intro r
        rw [EuclideanSpace.norm_sq_eq, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i0)]
        congr 1
        · simp [shiftedMom, e0]
        · refine Finset.sum_congr rfl fun i hi => ?_
          simp [shiftedMom, e0, (Finset.mem_erase.mp hi).1, Real.norm_eq_abs, sq_abs, mul_pow]
      rw [hsq (t + u), hsq (t - u), hsq t]; ring
    rw [Finset.sum_congr rfl hterm]; simp; ring
  have hneg_diff : shiftedSum h L ((t + u) • e0) + shiftedSum h L ((t - u) • e0) -
      2 * shiftedSum h L (t • e0) < 0 := by
    rw [hdiff]
    have hcard : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS_ne.card_pos
    nlinarith [sq_pos_of_pos hu]
  have hex_in_cell : ∀ r ∈ Set.Icc (t - u) (t + u), r • e0 ∈ fundamentalCell n h := by
    intro r hr i
    have hrc : |r| < h / 2 := (abs_lt.mpr (hIcc hr).1).trans_le (min_le_left _ _)
    by_cases hi : i = i0
    · subst hi; simp only [e0, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply,
        ↓reduceIte, mul_one, Set.mem_Ico]
      have := abs_lt.mp hrc; constructor <;> linarith
    · simp only [e0, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply,
        ite_eq_right hi, mul_zero, Set.mem_Ico]
      constructor <;> linarith
  have hex_strict_lt : ∃ θ1 ∈ fundamentalCell n h,
      (∀ i : Fin n, -h / 2 < θ1 i ∧ θ1 i < h / 2) ∧ shiftedSum h L θ1 < Fbar := by
    have hmem_int : ∀ r ∈ Set.Icc (t - u) (t + u), ∀ i : Fin n,
        -h / 2 < (r • e0) i ∧ (r • e0) i < h / 2 := by
      intro r hr i
      have hrc : |r| < h / 2 := (abs_lt.mpr (hIcc hr).1).trans_le (min_le_left _ _)
      by_cases hi : i = i0
      · subst hi; simp [e0]; constructor <;> linarith [(abs_lt.mp hrc).1, (abs_lt.mp hrc).2]
      · simp [e0, hi]; constructor <;> linarith
    have h1 := hall ((t + u) • e0) (hex_in_cell _ ⟨by linarith, le_rfl⟩)
    have h2 := hall ((t - u) • e0) (hex_in_cell _ ⟨le_rfl, by linarith⟩)
    have h3 := hall (t • e0) (hex_in_cell _ ⟨by linarith, by linarith⟩)
    by_cases hc1 : shiftedSum h L ((t + u) • e0) < Fbar
    · exact ⟨(t + u) • e0, hex_in_cell _ ⟨by linarith, le_rfl⟩, hmem_int _ ⟨by linarith, le_rfl⟩, hc1⟩
    · by_cases hc2 : shiftedSum h L ((t - u) • e0) < Fbar
      · exact ⟨(t - u) • e0, hex_in_cell _ ⟨le_rfl, by linarith⟩, hmem_int _ ⟨le_rfl, by linarith⟩, hc2⟩
      · exfalso; linarith [le_of_not_gt hc1, le_of_not_gt hc2]
  obtain ⟨θ1, _, hθ1_int, hθ1_lt⟩ := hex_strict_lt
  set δ : ℝ := (Fbar - shiftedSum h L θ1) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hnhds1 : ∀ᶠ θ in 𝓝 θ1, shiftedSum h L θ < Fbar - δ :=
    (continuous_shiftedSum (n := n) hh hL).continuousAt.eventually
      (gt_mem_nhds (by dsimp [δ]; linarith : shiftedSum h L θ1 < Fbar - δ))
  have hopen_int : IsOpen {θ : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, -h / 2 < θ i ∧ θ i < h / 2} := by
    have : {θ : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, -h / 2 < θ i ∧ θ i < h / 2} =
        ⋂ i : Fin n, (fun θ => θ i) ⁻¹' Set.Ioo (-h / 2) (h / 2) := by
      ext θ; simp
    rw [this]
    exact isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage (EuclideanSpace.proj i).continuous
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.mp (hnhds1.and (hopen_int.mem_nhds hθ1_int))
  set Bset : Set (EuclideanSpace ℝ (Fin n)) := Metric.ball θ1 ρ
  have hB_sub : Bset ⊆ fundamentalCell n h := fun θ hθ i => ⟨((hball hθ).2 i).1.le, ((hball hθ).2 i).2⟩
  have hB_pos : 0 < (volume Bset).toReal := by
    have : Nonempty (Fin n) := ⟨i0⟩
    rw [EuclideanSpace.volume_ball]
    have hG_pos : 0 < Real.Gamma ((n : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
    exact ENNReal.toReal_pos
      (mul_ne_zero (pow_ne_zero _ (ENNReal.ofReal_pos.mpr hρ).ne')
        (ENNReal.ofReal_pos.mpr (by positivity)).ne')
      (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top)
  have hC_meas := measurableSet_fundamentalCell n h
  have hC_fin := volume_fundamentalCell_ne_top n hh
  have hF_int : IntegrableOn (shiftedSum h L) (fundamentalCell n h) volume :=
    (continuous_shiftedSum hh hL).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 (Real.sqrt n * h)) |>.mono_set (fundamentalCell_subset_closedBall n hh)
  have hint_le : ∫ θ in fundamentalCell n h, shiftedSum h L θ ≤
      Fbar * (volume (fundamentalCell n h)).toReal - δ * (volume Bset).toReal := by
    have hsplit : ∫ θ in fundamentalCell n h, shiftedSum h L θ =
        (∫ θ in Bset, shiftedSum h L θ) + (∫ θ in fundamentalCell n h \ Bset, shiftedSum h L θ) := by
      rw [← setIntegral_union disjoint_sdiff_self_right (hC_meas.diff measurableSet_ball)
        (hF_int.mono_set hB_sub) (hF_int.mono_set Set.sdiff_subset),
        Set.union_sdiff_cancel hB_sub]
    rw [hsplit]
    have h1 : ∫ θ in Bset, shiftedSum h L θ ≤ (Fbar - δ) * (volume Bset).toReal :=
      (setIntegral_mono_on (hF_int.mono_set hB_sub) (integrableOn_const measure_ball_lt_top.ne)
        measurableSet_ball fun θ hθ => (hball hθ).1.le).trans_eq
        (by simp [MeasureTheory.integral_const, Measure.real_def, mul_comm])
    have h2 : ∫ θ in fundamentalCell n h \ Bset, shiftedSum h L θ ≤
        Fbar * (volume (fundamentalCell n h \ Bset)).toReal :=
      (setIntegral_mono_on (hF_int.mono_set Set.sdiff_subset)
        (integrableOn_const (ne_top_of_le_ne_top hC_fin (measure_mono Set.sdiff_subset)))
        (hC_meas.diff measurableSet_ball) fun θ hθ => hall θ hθ.1).trans_eq
        (by simp [MeasureTheory.integral_const, Measure.real_def, mul_comm]; left; rfl)
    have hvol_add : (volume Bset).toReal + (volume (fundamentalCell n h \ Bset)).toReal =
        (volume (fundamentalCell n h)).toReal := by
      rw [← ENNReal.toReal_add measure_ball_lt_top.ne
          (ne_top_of_le_ne_top hC_fin (measure_mono Set.sdiff_subset)),
        ← measure_union disjoint_sdiff_self_right (hC_meas.diff measurableSet_ball),
        Set.union_sdiff_cancel hB_sub]
    calc (∫ θ in Bset, shiftedSum h L θ) + ∫ θ in fundamentalCell n h \ Bset, shiftedSum h L θ
        ≤ (Fbar - δ) * (volume Bset).toReal + Fbar * (volume (fundamentalCell n h \ Bset)).toReal :=
          add_le_add h1 h2
      _ = Fbar * ((volume Bset).toReal + (volume (fundamentalCell n h \ Bset)).toReal) -
          δ * (volume Bset).toReal := by ring
      _ = Fbar * (volume (fundamentalCell n h)).toReal - δ * (volume Bset).toReal := by
          rw [hvol_add]
  have hFbar_mul : Fbar * (volume (fundamentalCell n h)).toReal =
      ∫ θ in fundamentalCell n h, shiftedSum h L θ := by
    rw [volume_fundamentalCell n hh]
    dsimp [Fbar]
    rw [mul_right_comm, ← zpow_natCast h n, ← zpow_add₀ hh.ne', neg_add_cancel, zpow_zero, one_mul]
  linarith [mul_pos hδ hB_pos]

/-- Plane wave `φ_p(y) = b^{-n/2} e^{i p · y}` (Lemma `lem:waves`). -/
noncomputable def planeWave {n : ℕ} (b : ℝ) (p y : EuclideanSpace ℝ (Fin n)) : ℂ :=
  ((b ^ (-(n : ℝ) / 2) : ℝ) : ℂ) * Complex.exp (Complex.I * (inner ℝ p y : ℂ))

/-- The box `Q = (-b/2, b/2)^n ⊂ ℝ^n` (Definition `def:lattice`). -/
def transBox (n : ℕ) (b : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {y | ∀ i : Fin n, y i ∈ Set.Ioo (-b / 2) (b / 2)}

/-- Lemma `lem:waves`: 1D orthogonality of `e^{2πi r t / b}` on `(-b/2, b/2)`. -/
lemma integral_exp_lattice_1d {b : ℝ} (hb : 0 < b) (r : ℤ) :
    ∫ t in (-b / 2)..(b / 2),
      Complex.exp (Complex.I * ((2 * Real.pi / b * (r : ℝ) * t : ℝ) : ℂ)) =
      if r = 0 then (b : ℂ) else 0 := by
  by_cases hr : r = 0
  · subst hr; simp; ring
  · simp only [ite_eq_right hr]
    set c : ℂ := Complex.I * ((2 * Real.pi / b * (r : ℝ) : ℝ) : ℂ)
    have hc : c ≠ 0 := mul_ne_zero Complex.I_ne_zero
      (Complex.ofReal_ne_zero.mpr (mul_ne_zero (div_ne_zero (by positivity) hb.ne')
        (Int.cast_ne_zero.mpr hr)))
    have hd : ∀ t : ℝ, HasDerivAt (fun s : ℝ => Complex.exp (c * (s : ℂ)) / c)
        (Complex.exp (c * (t : ℂ))) t := by
      intro t
      have hlin : HasDerivAt (fun s : ℝ => c * (s : ℂ)) c t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul c
      have he : HasDerivAt (fun s : ℝ => Complex.exp (c * (s : ℂ))) (Complex.exp (c * (t : ℂ)) * c) t :=
        (Complex.hasDerivAt_exp (c * (t : ℂ))).comp t hlin |> fun h => by
          simpa [Function.comp_def] using h
      convert he.div_const c using 1
      field_simp [hc]
    have hcongr : ∫ t in (-b / 2)..(b / 2),
        Complex.exp (Complex.I * ((2 * Real.pi / b * (r : ℝ) * t : ℝ) : ℂ)) =
        ∫ t in (-b / 2)..(b / 2), Complex.exp (c * (t : ℂ)) :=
      intervalIntegral.integral_congr fun t _ => by congr 1; push_cast; simp [c]; ring
    rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
      ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable _ _)]
    have hdiff : c * ((b / 2 : ℝ) : ℂ) - c * ((-b / 2 : ℝ) : ℂ) =
        (r : ℂ) * (2 * ↑Real.pi * Complex.I) := by
      simp only [c]; push_cast
      have hbC : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.ne'
      field_simp [hbC]; ring
    have hexp_eq : Complex.exp (c * ((b / 2 : ℝ) : ℂ)) = Complex.exp (c * ((-b / 2 : ℝ) : ℂ)) := by
      rw [← sub_eq_zero]
      have : Complex.exp (c * ((b / 2 : ℝ) : ℂ)) =
          Complex.exp (c * ((-b / 2 : ℝ) : ℂ)) * Complex.exp (c * ((b / 2 : ℝ) : ℂ) - c * ((-b / 2 : ℝ) : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; ring
      rw [this, hdiff, Complex.exp_int_mul_two_pi_mul_I, mul_one, sub_self]
    rw [hexp_eq, sub_self]

/-- Lemma `lem:waves`: `(planeWave b (shiftedMom (2π/b) θ k))` is orthonormal in `L²((-b/2, b/2)^n)`. -/
theorem planeWave_orthonormal {n : ℕ} {b : ℝ} (hb : 0 < b)
    (θ : EuclideanSpace ℝ (Fin n)) (j k : Fin n → ℤ) :
    ∫ y in transBox n b,
      (starRingEnd ℂ) (planeWave b (shiftedMom (2 * Real.pi / b) θ j) y) *
      planeWave b (shiftedMom (2 * Real.pi / b) θ k) y =
      if j = k then 1 else 0 := by
  let h := 2 * Real.pi / b
  have hprod : ∀ y : EuclideanSpace ℝ (Fin n),
      (starRingEnd ℂ) (planeWave b (shiftedMom h θ j) y) *
      planeWave b (shiftedMom h θ k) y =
      ((b ^ (-(n : ℝ)) : ℝ) : ℂ) *
        ∏ i : Fin n, Complex.exp (Complex.I * ((h * ((k i - j i : ℤ) : ℝ) * y i : ℝ) : ℂ)) := by
    intro y
    have hpow : ((b ^ (-(n : ℝ) / 2) : ℝ) : ℂ) * ((b ^ (-(n : ℝ) / 2) : ℝ) : ℂ) =
        ((b ^ (-(n : ℝ)) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Real.rpow_add hb]; congr 2; ring
    have hexp : Complex.exp ((starRingEnd ℂ) (Complex.I * (inner ℝ (shiftedMom h θ j) y : ℂ))) *
        Complex.exp (Complex.I * (inner ℝ (shiftedMom h θ k) y : ℂ)) =
        ∏ i : Fin n, Complex.exp (Complex.I * ((h * ((k i - j i : ℤ) : ℝ) * y i : ℝ) : ℂ)) := by
      rw [← Complex.exp_add, ← Complex.exp_sum]
      congr 1
      rw [map_mul, Complex.conj_I, Complex.conj_ofReal]
      simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial,
        shiftedMom, Int.cast_sub, Complex.ofReal_sum, Finset.mul_sum, neg_mul]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      push_cast; ring
    have hlhs : (starRingEnd ℂ) (planeWave b (shiftedMom h θ j) y) *
        planeWave b (shiftedMom h θ k) y =
        (((b ^ (-(n : ℝ) / 2) : ℝ) : ℂ) * ((b ^ (-(n : ℝ) / 2) : ℝ) : ℂ)) *
        (Complex.exp ((starRingEnd ℂ) (Complex.I * (inner ℝ (shiftedMom h θ j) y : ℂ))) *
          Complex.exp (Complex.I * (inner ℝ (shiftedMom h θ k) y : ℂ))) := by
      simp only [planeWave, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]; ring
    exact hlhs.trans (by rw [hpow, hexp])
  have hbox_meas : MeasurableSet (transBox n b) := by
    have : transBox n b =
        (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm ⁻¹'
          Set.pi Set.univ (fun _ : Fin n => Set.Ioo (-b / 2) (b / 2)) := by
      ext y; simp [transBox]
    rw [this]
    exact (MeasurableSet.univ_pi fun _ => measurableSet_Ioo).preimage
      (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm.measurable
  rw [setIntegral_congr_fun hbox_meas fun y _ => hprod y, integral_const_mul]
  -- Evaluate the product integral over `(-b/2, b/2)^n` by Fubini (`MeasureTheory.integral_fintype_prod_eq_prod`).
  have hbox_eq : transBox n b =
      (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm ⁻¹'
        Set.pi Set.univ (fun _ : Fin n => Set.Ioo (-b / 2) (b / 2)) := by
    ext y; simp [transBox]
  have hpull : ∫ y in transBox n b,
      ∏ i : Fin n, Complex.exp (Complex.I * ((h * ((k i - j i : ℤ) : ℝ) * y i : ℝ) : ℂ)) =
      ∏ i : Fin n, ∫ t in Set.Ioo (-b / 2) (b / 2),
        Complex.exp (Complex.I * ((h * ((k i - j i : ℤ) : ℝ) * t : ℝ) : ℂ)) := by
    let e := MeasurableEquiv.toLp 2 (Fin n → ℝ)
    have hmp : MeasurePreserving e.symm volume volume := PiLp.volume_preserving_ofLp (ι := Fin n)
    have h1 : ∫ y in transBox n b,
        ∏ i : Fin n, Complex.exp (Complex.I * ((h * ((k i - j i : ℤ) : ℝ) * y i : ℝ) : ℂ)) =
        ∫ y in Set.pi Set.univ (fun _ : Fin n => Set.Ioo (-b / 2) (b / 2)),
          ∏ i : Fin n, Complex.exp (Complex.I * ((h * ((k i - j i : ℤ) : ℝ) * y i : ℝ) : ℂ)) := by
      rw [hbox_eq]
      exact hmp.setIntegral_preimage_emb e.symm.measurableEmbedding
        (fun y : Fin n → ℝ =>
          ∏ i : Fin n, Complex.exp (Complex.I * ((h * ((k i - j i : ℤ) : ℝ) * y i : ℝ) : ℂ)))
        (Set.pi Set.univ fun _ : Fin n => Set.Ioo (-b / 2) (b / 2))
    rw [h1, show (volume : Measure (Fin n → ℝ)) = Measure.pi (fun _ : Fin n => volume) from rfl,
      Measure.restrict_pi_pi]
    exact MeasureTheory.integral_fintype_prod_eq_prod fun i t =>
      Complex.exp (Complex.I * ((h * ((k i - j i : ℤ) : ℝ) * t : ℝ) : ℂ))
  rw [hpull]
  have hfactor : ∀ i : Fin n,
      ∫ t in Set.Ioo (-b / 2) (b / 2),
        Complex.exp (Complex.I * ((h * ((k i - j i : ℤ) : ℝ) * t : ℝ) : ℂ)) =
        if j i = k i then (b : ℂ) else 0 := by
    intro i
    rw [setIntegral_congr_set Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le (by linarith : -b / 2 ≤ b / 2),
      integral_exp_lattice_1d hb (k i - j i)]
    by_cases hij : j i = k i
    · simp [hij]
    · have hsub : k i - j i ≠ 0 := sub_ne_zero.mpr (Ne.symm hij)
      simp [hij, hsub]
  simp_rw [hfactor]
  by_cases hjk : j = k
  · subst hjk
    simp only [↓reduceIte, Finset.prod_const, Finset.card_fin]
    have hb_cancel : ((b ^ (-(n : ℝ)) : ℝ) : ℂ) * (b : ℂ) ^ n = 1 := by
      rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Real.rpow_natCast b n,
        ← Real.rpow_add hb, neg_add_cancel, Real.rpow_zero, Complex.ofReal_one]
    exact hb_cancel
  · rw [ite_eq_right hjk]
    have ⟨i, hi⟩ : ∃ i, j i ≠ k i := by
      by_contra hall; push Not at hall; exact hjk (funext hall)
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi]), mul_zero]

end NeumannHalfOrder
