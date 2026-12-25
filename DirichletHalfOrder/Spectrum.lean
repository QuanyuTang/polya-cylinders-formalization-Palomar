module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import DirichletHalfOrder.Defs

/-!
# Dirichlet eigenbases, Courant–Fischer equivalence, and scaling (`lem:spectrum`, `lem:scale`)

This module proves:
* `exists_monotone_equiv_nat`: enumerating a countably infinite index type with nonnegative
  values and finite sublevel sets into a nondecreasing sequence indexed by `ℕ`.
* `isH10_ae_zero_outside`: every `(u, g) ∈ H¹₀(O)` vanishes a.e. outside `O`.
* `isH10_add`, `isH10_smul`, `isH10_finset_sum`: linearity of `H¹₀(O)`.
* `DirichletEigenbasis O`: ordered real orthonormal Dirichlet eigenbasis of `L²(O; ℝ)`.
* `DirichletEigenbasis.dirichletEigenvalue_eq`:
  `dirichletEigenvalue O (j + 1) = ENNReal.ofReal (B.eig j)`.
* `DirichletEigenbasis.dirichletRieszMean_eq`:
  `dirichletRieszMean O L = ∑' j, ENNReal.ofReal √((L - B.eig j)_+)`.
* `DirichletEigenbasis.dirichletCount_eq`:
  `dirichletCount O L = {j | B.eig j ≤ L}.encard`.
* `dirichletEigenvalue_smul` and `dirichletRieszMean_scale` (`lem:scale`).
-/

@[expose] public section

open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Real InnerProductSpace BigOperators Topology

namespace DirichletHalfOrder

/-! ### Helper: `ENNReal` norm squares -/

private lemma ofReal_norm_sq_eq_nnnorm_sq {E : Type*} [SeminormedAddCommGroup E] (x : E) :
    ENNReal.ofReal (‖x‖ ^ 2) = (‖x‖₊ : ENNReal) ^ 2 := by
  rw [ENNReal.ofReal_pow (norm_nonneg x), ← ENNReal.ofReal_coe_nnreal, coe_nnNorm]

/-! ### Enumeration of discrete spectra -/

/-- Any infinite type `I` equipped with `f : I → ℝ` bounded below by `0` and having finite
sublevel sets `{i | f i < t}` can be enumerated as `e : ℕ ≃ I` with `Monotone (f ∘ e)`. -/
theorem exists_monotone_equiv_nat {I : Type*} [Infinite I] (f : I → ℝ)
    (hf_nn : ∀ i, 0 ≤ f i) (hf_fin : ∀ t : ℝ, {i : I | f i < t}.Finite) :
    ∃ e : ℕ ≃ I, Monotone (f ∘ e) := by
  classical
  let shell (m : ℕ) : Finset I :=
    ((hf_fin ((m : ℝ) + 1)).subset fun i hi => hi).toFinset.filter fun i => (m : ℝ) ≤ f i
  have hmem_shell : ∀ m i, i ∈ shell m ↔ (m : ℝ) ≤ f i ∧ f i < (m : ℝ) + 1 := fun m i => by
    simp only [shell, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, and_comm]
  have hshell_disj : ∀ m₁ m₂, m₁ ≠ m₂ → Disjoint (shell m₁) (shell m₂) := by
    intro m₁ m₂ hne; rw [Finset.disjoint_left]; intro i h1 h2
    rw [hmem_shell] at h1 h2
    have hlt1 : m₁ < m₂ + 1 := by exact_mod_cast (h1.1.trans_lt h2.2)
    have hlt2 : m₂ < m₁ + 1 := by exact_mod_cast (h2.1.trans_lt h1.2)
    exact hne (by omega)
  have hshell_cover : ∀ i : I, i ∈ shell ⌊f i⌋₊ := fun i => by
    rw [hmem_shell]; exact ⟨Nat.floor_le (hf_nn i), Nat.lt_floor_add_one (f i)⟩
  have hsorted_shell : ∀ m : ℕ, ∃ L : List I, L.Nodup ∧ (∀ i, i ∈ L ↔ i ∈ shell m) ∧
      L.Pairwise (fun a b => f a ≤ f b) := fun m => by
    let L0 := (shell m).toList
    let r : I → I → Bool := fun a b => decide (f a ≤ f b)
    let L := L0.mergeSort (le := r)
    refine ⟨L, ((List.mergeSort_perm L0 r).nodup_iff).mpr (Finset.nodup_toList _),
      fun i => by rw [(List.mergeSort_perm L0 r).mem_iff, Finset.mem_toList], ?_⟩
    have hpw := List.pairwise_mergeSort (l := L0) (le := r)
      (fun a b c hab hbc => by
        simp only [r, decide_eq_true_eq] at hab hbc ⊢; exact hab.trans hbc)
      (fun a b => by
        by_cases h : f a ≤ f b
        · simp [r, h]
        · simp [r, le_of_not_ge h])
    exact hpw.imp fun h => by simpa [r] using h
  choose L hL_nd hL_mem hL_pw using hsorted_shell
  let cum : ℕ → ℕ := fun m => ∑ k ∈ Finset.range m, (L k).length
  have hcum_zero : cum 0 = 0 := by simp [cum]
  have hcum_succ : ∀ m, cum (m + 1) = cum m + (L m).length := fun m => by
    simp [cum, Finset.sum_range_succ]
  have hcum_mono : Monotone cum := fun _ _ h => Finset.sum_le_sum_of_subset (Finset.range_mono h)
  have hcum_unbdd : ∀ n : ℕ, ∃ m : ℕ, n < cum m := by
    intro n; by_contra hbdd; push Not at hbdd
    have hcard_le : ∀ m, (Finset.biUnion (Finset.range m) shell).card = cum m := fun m => by
      rw [Finset.card_biUnion fun a _ b _ hab => hshell_disj a b hab]
      refine Finset.sum_congr rfl fun k _ => ?_
      have heq : (L k).toFinset = shell k := by ext i; rw [List.mem_toFinset, hL_mem]
      rw [← heq, List.toFinset_card_of_nodup (hL_nd k)]
    obtain ⟨F, hF⟩ := Infinite.exists_subset_card_eq I (n + 1)
    let M := F.sup (fun i => ⌊f i⌋₊ + 1)
    have hFsub : F ⊆ Finset.biUnion (Finset.range M) shell := fun i hi =>
      Finset.mem_biUnion.mpr ⟨⌊f i⌋₊,
        Finset.mem_range.mpr (lt_of_lt_of_le (Nat.lt_succ_self _)
          (Finset.le_sup (f := fun x => ⌊f x⌋₊ + 1) hi)),
        hshell_cover i⟩
    have hle := (Finset.card_le_card hFsub).trans_eq (hcard_le M)
    rw [hF] at hle; exact absurd hle (not_le_of_gt (Nat.lt_succ_of_le (hbdd M)))
  have hex_shell : ∀ n : ℕ, ∃ m : ℕ, cum m ≤ n ∧ n < cum (m + 1) := fun n => by
    let P : ℕ → Prop := fun m => n < cum m
    let m1 := Nat.find (hcum_unbdd n)
    have hm1 : n < cum m1 := Nat.find_spec (hcum_unbdd n)
    have hm1_pos : 0 < m1 := by
      by_contra h0; push Not at h0
      have : m1 = 0 := by omega
      rw [this, hcum_zero] at hm1; omega
    exact ⟨m1 - 1, not_lt.mp (Nat.find_min (hcum_unbdd n) (by omega)),
      by rwa [Nat.sub_add_cancel hm1_pos]⟩
  choose mOf hmOf_le hmOf_lt using hex_shell
  have hmOf_unique : ∀ n m, cum m ≤ n → n < cum (m + 1) → m = mOf n := by
    intro n m h1 h2; by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · linarith [hcum_mono hlt, hmOf_le n]
    · linarith [hcum_mono hgt, hmOf_lt n]
  have hmOf_mono : Monotone mOf := fun n₁ n₂ h => by
    by_contra hlt; push Not at hlt
    linarith [hcum_mono hlt, hmOf_le n₁, hmOf_lt n₂]
  let toFun : ℕ → I := fun n => (L (mOf n))[n - cum (mOf n)]'(by
    have hlt := hmOf_lt n; have hle := hmOf_le n; rw [hcum_succ] at hlt; omega)
  have hbij : Function.Bijective toFun := by
    refine ⟨?_, ?_⟩
    · intro n₁ n₂ heq
      have hmem1 : toFun n₁ ∈ shell (mOf n₁) := (hL_mem _ _).mp (List.getElem_mem _)
      have hmem2 : toFun n₂ ∈ shell (mOf n₂) := (hL_mem _ _).mp (List.getElem_mem _)
      rw [heq] at hmem1
      have hm_eq : mOf n₁ = mOf n₂ := by
        by_contra hne; exact Finset.disjoint_left.mp (hshell_disj _ _ hne) hmem1 hmem2
      have hget : (L (mOf n₁))[n₁ - cum (mOf n₁)]'(by
            have hlt := hmOf_lt n₁; have hle := hmOf_le n₁; rw [hcum_succ] at hlt; omega) =
          (L (mOf n₁))[n₂ - cum (mOf n₁)]'(by
            rw [hm_eq]; have hlt := hmOf_lt n₂; have hle := hmOf_le n₂; rw [hcum_succ] at hlt; omega) := by
        simpa [toFun, hm_eq] using heq
      have hidx_fin := (List.nodup_iff_injective_getElem.mp (hL_nd (mOf n₁)))
        (a₁ := ⟨n₁ - cum (mOf n₁), by have hlt := hmOf_lt n₁; have hle := hmOf_le n₁; rw [hcum_succ] at hlt; omega⟩)
        (a₂ := ⟨n₂ - cum (mOf n₁), by rw [hm_eq]; have hlt := hmOf_lt n₂; have hle := hmOf_le n₂; rw [hcum_succ] at hlt; omega⟩)
        hget
      have hidx' : n₁ - cum (mOf n₁) = n₂ - cum (mOf n₁) := congr_arg Fin.val hidx_fin
      have h1 := hmOf_le n₁; have h2 := hmOf_le n₂; rw [← hm_eq] at h2; omega
    · intro i
      let m := ⌊f i⌋₊
      have hi : i ∈ L m := (hL_mem m i).mpr (hshell_cover i)
      obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hi
      let n := cum m + j
      have hm : m = mOf n := hmOf_unique n m (Nat.le_add_right _ _) (by rw [hcum_succ]; omega)
      exact ⟨n, by simpa [toFun, ← hm, n] using hget⟩
  refine ⟨Equiv.ofBijective toFun hbij, fun n₁ n₂ h => ?_⟩
  change f (toFun n₁) ≤ f (toFun n₂)
  rcases eq_or_lt_of_le (hmOf_mono h) with hm_eq | hm_lt
  · have hidx_le : n₁ - cum (mOf n₁) ≤ n₂ - cum (mOf n₁) := Nat.sub_le_sub_right h _
    rcases eq_or_lt_of_le hidx_le with hi_eq | hi_lt
    · have : toFun n₁ = toFun n₂ := by simp only [toFun, ← hm_eq, hi_eq]
      rw [this]
    · have hpw := List.pairwise_iff_getElem.mp (hL_pw (mOf n₁))
      have := hpw (n₁ - cum (mOf n₁)) (n₂ - cum (mOf n₁))
        (by have hlt := hmOf_lt n₁; have hle := hmOf_le n₁; rw [hcum_succ] at hlt; omega)
        (by rw [hm_eq]; have hlt := hmOf_lt n₂; have hle := hmOf_le n₂; rw [hcum_succ] at hlt; omega) hi_lt
      simpa [toFun, ← hm_eq] using this
  · have h1 : f (toFun n₁) < (mOf n₁ : ℝ) + 1 :=
      ((hmem_shell (mOf n₁) (toFun n₁)).mp ((hL_mem (mOf n₁) (toFun n₁)).mp (List.getElem_mem _))).2
    have h2 : (mOf n₂ : ℝ) ≤ f (toFun n₂) :=
      ((hmem_shell (mOf n₂) (toFun n₂)).mp ((hL_mem (mOf n₂) (toFun n₂)).mp (List.getElem_mem _))).1
    have hm1 : (mOf n₁ : ℝ) + 1 ≤ (mOf n₂ : ℝ) := by exact_mod_cast hm_lt
    exact (h1.le.trans hm1).trans h2

/-! ### Basic properties of `H¹₀(O)` (`IsH10Pair`) -/

/-- The raw test-pair set `{(φ, ∇φ) : φ ∈ C_c^∞(O; ℝ)}` in `H1Ambient n`. -/
def testPairSet {n : ℕ} (O : Set (EuclideanSpace ℝ (Fin n))) : Set (H1Ambient n) :=
  {p : H1Ambient n | ∃ φ : EuclideanSpace ℝ (Fin n) → ℝ, TestFunction O φ ∧
    (∀ᵐ x ∂volume, p.fst x = φ x) ∧
    (∀ i : Fin n, ∀ᵐ x ∂volume, p.snd i x = fderiv ℝ φ x (EuclideanSpace.single i 1))}

theorem isH10_zero {n : ℕ} (O : Set (EuclideanSpace ℝ (Fin n))) :
    IsH10Pair O 0 (fun _ => 0) := by
  refine subset_closure ⟨0, ⟨contDiff_const, HasCompactSupport.zero, by simp⟩, ?_, fun i => ?_⟩
  · filter_upwards [Lp.coeFn_zero ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))] with x hx
    exact hx
  · filter_upwards [Lp.coeFn_zero ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))] with x hx
    simp

theorem isH10_add {n : ℕ} {O : Set (EuclideanSpace ℝ (Fin n))}
    {u₁ u₂ : L2R n} {g₁ g₂ : Fin n → L2R n}
    (h₁ : IsH10Pair O u₁ g₁) (h₂ : IsH10Pair O u₂ g₂) :
    IsH10Pair O (u₁ + u₂) (fun i => g₁ i + g₂ i) := by
  have hadd : ∀ p ∈ testPairSet O, ∀ q ∈ testPairSet O, p + q ∈ testPairSet O := by
    rintro p ⟨φ, hφ, hpu, hpg⟩ q ⟨ψ, hψ, hqu, hqg⟩
    refine ⟨φ + ψ, ⟨hφ.1.add hψ.1, hφ.2.1.add hψ.2.1, (tsupport_add φ ψ).trans (Set.union_subset hφ.2.2 hψ.2.2)⟩,
      ?_, fun i => ?_⟩
    · filter_upwards [Lp.coeFn_add p.fst q.fst, hpu, hqu] with x h1 h2 h3
      change ((p.fst + q.fst : L2R n) : _ → ℝ) x = φ x + ψ x
      rw [h1, Pi.add_apply, h2, h3]
    · filter_upwards [Lp.coeFn_add (p.snd i) (q.snd i), hpg i, hqg i] with x h1 h2 h3
      have hd : fderiv ℝ (φ + ψ) x = fderiv ℝ φ x + fderiv ℝ ψ x :=
        fderiv_add (hφ.1.differentiable (by simp) x) (hψ.1.differentiable (by simp) x)
      change ((p.snd i + q.snd i : L2R n) : _ → ℝ) x = _
      rw [h1, Pi.add_apply, h2, h3, hd, add_apply]
  have hcl : ∀ p ∈ closure (testPairSet O), ∀ q ∈ closure (testPairSet O),
      p + q ∈ closure (testPairSet O) := fun p hp q hq => by
    have h1 : ∀ a ∈ testPairSet O, a + q ∈ closure (testPairSet O) := fun a ha =>
      map_mem_closure (f := fun b => a + b) (continuous_const_add a) hq (fun b hb => hadd a ha b hb)
    have h2 : (fun a => a + q) '' testPairSet O ⊆ closure (testPairSet O) := by
      rintro _ ⟨a, ha, rfl⟩; exact h1 a ha
    have h3 : p + q ∈ closure ((fun a => a + q) '' testPairSet O) :=
      image_closure_subset_closure_image (continuous_add_const q) ⟨p, hp, rfl⟩
    exact isClosed_closure.closure_subset_iff.mpr h2 h3
  exact hcl (WithLp.toLp 2 (u₁, WithLp.toLp 2 g₁)) h₁ (WithLp.toLp 2 (u₂, WithLp.toLp 2 g₂)) h₂

theorem isH10_smul {n : ℕ} {O : Set (EuclideanSpace ℝ (Fin n))}
    (c : ℝ) {u : L2R n} {g : Fin n → L2R n} (h : IsH10Pair O u g) :
    IsH10Pair O (c • u) (fun i => c • g i) := by
  have hsmul : ∀ p ∈ testPairSet O, c • p ∈ testPairSet O := by
    rintro p ⟨φ, hφ, hpu, hpg⟩
    refine ⟨c • φ, ⟨hφ.1.const_smul c, hφ.2.1.smul_left,
      (tsupport_smul_subset_right (fun _ => c) φ).trans hφ.2.2⟩, ?_, fun i => ?_⟩
    · filter_upwards [Lp.coeFn_smul c p.fst, hpu] with x h1 h2
      change ((c • p.fst : L2R n) : _ → ℝ) x = c * φ x
      rw [h1, Pi.smul_apply, smul_eq_mul, h2]
    · filter_upwards [Lp.coeFn_smul c (p.snd i), hpg i] with x h1 h2
      have hd : fderiv ℝ (c • φ) x = c • fderiv ℝ φ x :=
        fderiv_const_smul (hφ.1.differentiable (by simp) x) c
      change ((c • p.snd i : L2R n) : _ → ℝ) x = _
      rw [h1, Pi.smul_apply, smul_eq_mul, h2, hd, smul_apply, smul_eq_mul]
  exact map_mem_closure (f := fun p : H1Ambient n => c • p) (continuous_const_smul c) h hsmul

theorem isH10_finset_sum {n : ℕ} {O : Set (EuclideanSpace ℝ (Fin n))} {ι : Type*}
    (s : Finset ι) (c : ι → ℝ) (u : ι → L2R n) (g : ι → Fin n → L2R n)
    (h : ∀ j ∈ s, IsH10Pair O (u j) (g j)) :
    IsH10Pair O (∑ j ∈ s, c j • u j) (fun i => ∑ j ∈ s, c j • g j i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isH10_zero O
  | @insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact isH10_add (isH10_smul (c a) (h a (Finset.mem_insert_self a t)))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- Every `(u, g) ∈ H¹₀(O)` vanishes a.e. on `Oᶜ` (`lem:compact`). -/
theorem isH10_ae_zero_outside {n : ℕ} {O : Set (EuclideanSpace ℝ (Fin n))}
    (hO : IsOpen O) {u : L2R n} {g : Fin n → L2R n} (h : IsH10Pair O u g) :
    (∀ᵐ x ∂(volume.restrict Oᶜ), u x = 0) ∧
    (∀ i : Fin n, ∀ᵐ x ∂(volume.restrict Oᶜ), g i x = 0) := by
  have hcomp_meas : MeasurableSet Oᶜ := hO.isClosed_compl.measurableSet
  let S : Set (H1Ambient n) :=
    {p | (∀ᵐ x ∂(volume.restrict Oᶜ), p.fst x = 0) ∧
         (∀ i : Fin n, ∀ᵐ x ∂(volume.restrict Oᶜ), p.snd i x = 0)}
  have hS_closed : IsClosed S := by
    have hnorm_zero_iff : ∀ f : L2R n,
        (∀ᵐ x ∂(volume.restrict Oᶜ), f x = 0) ↔
        ∫⁻ x in Oᶜ, ‖f x‖ₑ ^ 2 = 0 := fun f => by
      constructor
      · intro hae
        refine (lintegral_eq_zero_iff' (by exact (Lp.aestronglyMeasurable f).restrict.enorm.pow_const 2)).mpr ?_
        filter_upwards [hae] with x hx; simp [hx]
      · intro h0
        have hae := (lintegral_eq_zero_iff' (by exact (Lp.aestronglyMeasurable f).restrict.enorm.pow_const 2)).mp h0
        filter_upwards [hae] with x hx
        have : ‖f x‖ₑ = 0 := by
          by_contra hne; exact pow_ne_zero 2 hne hx
        exact norm_eq_zero.mp (by simpa [eNorm_eq_nnNorm] using this)
    have hcl_comp : ∀ (πf : H1Ambient n →L[ℝ] L2R n),
        IsClosed {p : H1Ambient n | ∀ᵐ x ∂(volume.restrict Oᶜ), πf p x = 0} := fun πf => by
      let restrLin : L2R n →ₗ[ℝ] L2 Oᶜ :=
        { toFun := fun f => ((Lp.memLp f).mono_measure Measure.restrict_le_self).toLp f
          map_add' := fun f g => Lp.ext (by
            filter_upwards [((Lp.memLp (f + g)).mono_measure Measure.restrict_le_self).coeFn_toLp,
              Lp.coeFn_add (((Lp.memLp f).mono_measure Measure.restrict_le_self).toLp f)
                (((Lp.memLp g).mono_measure Measure.restrict_le_self).toLp g),
              ((Lp.memLp f).mono_measure Measure.restrict_le_self).coeFn_toLp,
              ((Lp.memLp g).mono_measure Measure.restrict_le_self).coeFn_toLp,
              ae_restrict_of_ae (Lp.coeFn_add f g)] with x h1 h2 h3 h4 h5
            rw [h1, h5, h2, Pi.add_apply, Pi.add_apply, h3, h4])
          map_smul' := fun c f => Lp.ext (by
            filter_upwards [((Lp.memLp (c • f)).mono_measure Measure.restrict_le_self).coeFn_toLp,
              Lp.coeFn_smul c (((Lp.memLp f).mono_measure Measure.restrict_le_self).toLp f),
              ((Lp.memLp f).mono_measure Measure.restrict_le_self).coeFn_toLp,
              ae_restrict_of_ae (Lp.coeFn_smul c f)] with x h1 h2 h3 h4
            rw [h1, h4, RingHom.id_apply, h2, Pi.smul_apply, Pi.smul_apply, h3]) }
      let restr : L2R n →L[ℝ] L2 Oᶜ :=
        restrLin.mkContinuous 1 (fun f => by
          rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
            ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def]
          have hcongr : ∫ x in Oᶜ, (restrLin f) x * (restrLin f) x = ∫ x in Oᶜ, f x ^ 2 :=
            integral_congr_ae (by
              filter_upwards [((Lp.memLp f).mono_measure Measure.restrict_le_self).coeFn_toLp] with x hx
              change ((Lp.memLp f).mono_measure Measure.restrict_le_self).toLp f x *
                ((Lp.memLp f).mono_measure Measure.restrict_le_self).toLp f x = f x ^ 2
              rw [hx, sq])
          simp only [RCLike.inner_apply, conj_trivial]
          rw [hcongr]
          have hcongr2 : ∫ x : EuclideanSpace ℝ (Fin n), f x * f x = ∫ x, f x ^ 2 :=
            integral_congr_ae (Eventually.of_forall fun x => (sq (f x)).symm)
          rw [hcongr2]
          exact setIntegral_le_integral ((Lp.memLp f).integrable_sq) (Eventually.of_forall fun _ => sq_nonneg _))
      have heq : {p : H1Ambient n | ∀ᵐ x ∂(volume.restrict Oᶜ), πf p x = 0} =
          (restr.comp πf) ⁻¹' {0} := by
        ext p; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff]
        constructor
        · intro hae; refine Lp.ext ?_
          filter_upwards [((Lp.memLp (πf p)).mono_measure Measure.restrict_le_self).coeFn_toLp,
            hae, Lp.coeFn_zero ℝ 2 (volume.restrict Oᶜ)] with x h1 h2 h3
          change ((Lp.memLp (πf p)).mono_measure Measure.restrict_le_self).toLp (πf p) x = _
          rw [h1, h2, h3, Pi.zero_apply]
        · intro h0
          filter_upwards [((Lp.memLp (πf p)).mono_measure Measure.restrict_le_self).coeFn_toLp,
            Lp.coeFn_zero ℝ 2 (volume.restrict Oᶜ)] with x h1 h2
          rw [← h1]
          change ((restr.comp πf) p) x = 0
          rw [h0, h2, Pi.zero_apply]
      rw [heq]; exact isClosed_singleton.preimage (restr.comp πf).continuous
    let π0 : H1Ambient n →L[ℝ] L2R n :=
      LinearMap.mkContinuous
        { toFun := fun p => p.fst
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
        1 (fun p => by
          rw [one_mul]
          have : ‖p‖ ^ 2 = ‖p.fst‖ ^ 2 + ‖p.snd‖ ^ 2 := by
            rw [WithLp.prod_norm_sq_eq_of_L2]
          change ‖p.fst‖ ≤ ‖p‖
          nlinarith [norm_nonneg p.fst, norm_nonneg p, sq_nonneg ‖p.snd‖])
    let πi (i : Fin n) : H1Ambient n →L[ℝ] L2R n :=
      LinearMap.mkContinuous
        { toFun := fun p => p.snd i
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
        1 (fun p => by
          rw [one_mul]
          have h1 : ‖p‖ ^ 2 = ‖p.fst‖ ^ 2 + ‖p.snd‖ ^ 2 := WithLp.prod_norm_sq_eq_of_L2 p
          have h2 : ‖p.snd i‖ ^ 2 ≤ ‖p.snd‖ ^ 2 := by
            rw [PiLp.norm_sq_eq_of_L2]
            exact Finset.single_le_sum (f := fun j : Fin n => ‖p.snd j‖ ^ 2)
              (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
          change ‖p.snd i‖ ≤ ‖p‖
          nlinarith [norm_nonneg (p.snd i), norm_nonneg p, sq_nonneg ‖p.fst‖])
    have heqS : S = {p : H1Ambient n | ∀ᵐ x ∂(volume.restrict Oᶜ), π0 p x = 0} ∩
        ⋂ i : Fin n, {p : H1Ambient n | ∀ᵐ x ∂(volume.restrict Oᶜ), πi i p x = 0} := by
      ext p; simp only [S, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]; rfl
    rw [heqS]
    exact (hcl_comp π0).inter (isClosed_iInter fun i => hcl_comp (πi i))
  have hsub : testPairSet O ⊆ S := by
    rintro p ⟨φ, hφ, hpu, hpg⟩
    refine ⟨?_, fun i => ?_⟩
    · filter_upwards [ae_restrict_of_ae hpu, ae_restrict_mem hcomp_meas] with x hx hxO
      rw [hx]; exact image_eq_zero_of_notMem_tsupport fun hm => hxO (hφ.2.2 hm)
    · filter_upwards [ae_restrict_of_ae (hpg i), ae_restrict_mem hcomp_meas] with x hx hxO
      rw [hx]
      have hf0 : fderiv ℝ φ x = 0 := by
        have hopen_c : IsOpen (tsupport φ)ᶜ := (isClosed_tsupport φ).isOpen_compl
        have hev : φ =ᶠ[𝓝 x] 0 := by
          filter_upwards [hopen_c.mem_nhds (fun hm => hxO (hφ.2.2 hm))] with y hy
          exact image_eq_zero_of_notMem_tsupport hy
        exact (hasFDerivAt_const (0 : ℝ) x |>.congr_of_eventuallyEq hev).fderiv
      simp [hf0]
  exact closure_minimal hsub hS_closed h

/-- Helper: if `(u, g) ∈ H¹₀(O)` and `u|_O = v`, then `⟪u, w⟫_{L²(ℝⁿ)} = ⟪v, w|_O⟫_{L²(O)}`. -/
theorem inner_ext_eq {n : ℕ} {O : Set (EuclideanSpace ℝ (Fin n))} (hO : IsOpen O)
    {u w : L2R n} {g : Fin n → L2R n} (h : IsH10Pair O u g)
    {v : L2 O} (hv : ∀ᵐ x ∂(volume.restrict O), u x = v x)
    {v' : L2 O} (hv' : ∀ᵐ x ∂(volume.restrict O), w x = v' x) :
    ⟪u, w⟫_ℝ = ⟪v, v'⟫_ℝ := by
  have hzero := (isH10_ae_zero_outside hO h).1
  rw [L2.inner_def, L2.inner_def]
  have hsplit : ∫ x : EuclideanSpace ℝ (Fin n), inner ℝ (u x) (w x) =
      (∫ x in O, inner ℝ (u x) (w x)) + ∫ x in Oᶜ, inner ℝ (u x) (w x) :=
    (integral_add_compl hO.measurableSet (L2.integrable_inner u w)).symm
  rw [hsplit]
  have hcompl0 : ∫ x in Oᶜ, inner ℝ (u x) (w x) = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hzero] with x hx; simp [hx]
  rw [hcompl0, add_zero]
  refine integral_congr_ae ?_
  filter_upwards [hv, hv'] with x hx1 hx2; rw [hx1, hx2]

/-! ### Ordered Dirichlet eigenbasis and Courant–Fischer equivalence -/

/-- An ordered real orthonormal Dirichlet eigenbasis on an open set `O ⊂ ℝⁿ`. -/
structure DirichletEigenbasis {n : ℕ} (O : Set (EuclideanSpace ℝ (Fin n))) where
  basis : HilbertBasis ℕ ℝ (L2 O)
  eig : ℕ → ℝ
  eig_pos : ∀ j, 0 < eig j
  eig_mono : Monotone eig
  extU : ℕ → L2R n
  grad : ℕ → Fin n → L2R n
  isH10 : ∀ j, IsH10Pair O (extU j) (grad j)
  ext_eq : ∀ j, ∀ᵐ x ∂(volume.restrict O), extU j x = basis j x
  weak_eq : ∀ j (v : L2R n) (gv : Fin n → L2R n), IsH10Pair O v gv →
    ∑ i : Fin n, ⟪grad j i, gv i⟫_ℝ = eig j * ⟪extU j, v⟫_ℝ
  finite_sublevel : ∀ t : ℝ, {j : ℕ | eig j < t}.Finite

theorem DirichletEigenbasis.finite_sublevel_le {n : ℕ} {O : Set (EuclideanSpace ℝ (Fin n))}
    (B : DirichletEigenbasis O) (L : ℝ) : {j : ℕ | B.eig j ≤ L}.Finite :=
  (B.finite_sublevel (L + 1)).subset fun j hj => by
    change B.eig j < L + 1; linarith [show B.eig j ≤ L from hj]

/-- Finite spectral projection bound: for any `(u, g) ∈ H¹₀(O)` with `u|_O = v` and any
finite `S ⊆ ℕ`, `∑_{j ∈ S} λ_j ⟪e_j, v⟫² ≤ ∑_i ‖g_i‖²`. -/
theorem DirichletEigenbasis.finite_projection_le {n : ℕ} {O : Set (EuclideanSpace ℝ (Fin n))}
    (hO : IsOpen O) (B : DirichletEigenbasis O)
    {u : L2R n} {g : Fin n → L2R n} (hg : IsH10Pair O u g)
    {v : L2 O} (hv : ∀ᵐ x ∂(volume.restrict O), u x = v x) (S : Finset ℕ) :
    ∑ j ∈ S, B.eig j * ⟪B.basis j, v⟫_ℝ ^ 2 ≤ ∑ i : Fin n, ‖g i‖ ^ 2 := by
  let c (j : ℕ) : ℝ := ⟪B.basis j, v⟫_ℝ
  let gS (i : Fin n) : L2R n := ∑ j ∈ S, c j • B.grad j i
  have hc_eq : ∀ j, ⟪B.extU j, u⟫_ℝ = c j := fun j =>
    inner_ext_eq hO (B.isH10 j) (B.ext_eq j) hv
  have hcross : ∑ i : Fin n, ⟪gS i, g i⟫_ℝ = ∑ j ∈ S, B.eig j * c j ^ 2 := by
    simp only [gS, sum_inner, inner_smul_left, RCLike.conj_to_real]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.mul_sum, B.weak_eq j u g hg, hc_eq j]; ring
  have hdiag : ∑ i : Fin n, ‖gS i‖ ^ 2 = ∑ j ∈ S, B.eig j * c j ^ 2 := by
    have hPS : IsH10Pair O (∑ j ∈ S, c j • B.extU j) gS :=
      isH10_finset_sum S c B.extU B.grad fun j _ => B.isH10 j
    have h1 : ∀ i, ‖gS i‖ ^ 2 = ⟪gS i, gS i⟫_ℝ := fun i => (real_inner_self_eq_norm_sq _).symm
    simp_rw [h1]
    simp only [gS, sum_inner, inner_smul_left, RCLike.conj_to_real]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [← Finset.mul_sum, B.weak_eq j _ gS hPS, inner_sum, Finset.sum_eq_single j]
    · simp only [inner_smul_right]
      have hself : ⟪B.extU j, B.extU j⟫_ℝ = 1 := by
        rw [inner_ext_eq hO (B.isH10 j) (B.ext_eq j) (B.ext_eq j),
          real_inner_self_eq_norm_sq, B.basis.orthonormal.1 j, one_pow]
      rw [hself]; ring
    · intro k _ hkj
      simp only [inner_smul_right]
      rw [inner_ext_eq hO (B.isH10 j) (B.ext_eq j) (B.ext_eq k),
        B.basis.orthonormal.2 (Ne.symm hkj), mul_zero]
    · intro hnot; exact absurd hj hnot
  have hnn : 0 ≤ ∑ i : Fin n, ‖g i - gS i‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hexp : ∑ i : Fin n, ‖g i - gS i‖ ^ 2 =
      (∑ i : Fin n, ‖g i‖ ^ 2) - ∑ j ∈ S, B.eig j * c j ^ 2 := by
    have h1 : ∀ i : Fin n, ‖g i - gS i‖ ^ 2 = ‖g i‖ ^ 2 - 2 * ⟪gS i, g i⟫_ℝ + ‖gS i‖ ^ 2 := fun i => by
      have h := norm_sub_sq_real (g i) (gS i)
      rwa [real_inner_comm] at h
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    linarith
  linarith

/-- Lower bound on the Rayleigh quotient on the orthogonal complement of the first `j` basis vectors. -/
theorem DirichletEigenbasis.rayleigh_ge_of_orth {n : ℕ} {O : Set (EuclideanSpace ℝ (Fin n))}
    (hO : IsOpen O) (B : DirichletEigenbasis O)
    {u : L2R n} {g : Fin n → L2R n} (hg : IsH10Pair O u g)
    {v : L2 O} (hv : ∀ᵐ x ∂(volume.restrict O), u x = v x)
    {j : ℕ} (horth : ∀ i < j, ⟪B.basis i, v⟫_ℝ = 0) :
    B.eig j * ‖v‖ ^ 2 ≤ ∑ i : Fin n, ‖g i‖ ^ 2 := by
  have hbound : ∀ N : ℕ, j ≤ N →
      B.eig j * (∑ i ∈ Finset.range N, ⟪B.basis i, v⟫_ℝ ^ 2) ≤ ∑ k : Fin n, ‖g k‖ ^ 2 := by
    intro N _
    calc B.eig j * (∑ i ∈ Finset.range N, ⟪B.basis i, v⟫_ℝ ^ 2)
        = ∑ i ∈ Finset.range N, B.eig j * ⟪B.basis i, v⟫_ℝ ^ 2 := Finset.mul_sum _ _ _
      _ ≤ ∑ i ∈ Finset.range N, B.eig i * ⟪B.basis i, v⟫_ℝ ^ 2 :=
          Finset.sum_le_sum fun i _ => by
            by_cases hij : i < j
            · simp [horth i hij]
            · exact mul_le_mul_of_nonneg_right (B.eig_mono (le_of_not_gt hij)) (sq_nonneg _)
      _ ≤ ∑ k : Fin n, ‖g k‖ ^ 2 := B.finite_projection_le hO hg hv (Finset.range N)
  have hparseval : HasSum (fun i : ℕ => ⟪B.basis i, v⟫_ℝ ^ 2) (‖v‖ ^ 2) := by
    simpa [real_inner_comm v, sq, real_inner_self_eq_norm_sq] using
      B.basis.hasSum_inner_mul_inner v v
  exact le_of_tendsto (hparseval.tendsto_sum_nat.const_mul (B.eig j))
    (eventually_atTop.mpr ⟨j, hbound⟩)

/-- Courant–Fischer min–max equivalence: `dirichletEigenvalue O (j + 1) = ENNReal.ofReal (B.eig j)`. -/
theorem DirichletEigenbasis.dirichletEigenvalue_eq {n : ℕ} {O : Set (EuclideanSpace ℝ (Fin n))}
    (hO : IsOpen O) (B : DirichletEigenbasis O) (j : ℕ) :
    dirichletEigenvalue O (j + 1) = ENNReal.ofReal (B.eig j) := by
  apply le_antisymm
  · let W : Submodule ℝ (L2 O) := Submodule.span ℝ (Set.range fun i : Fin (j + 1) => B.basis i.val)
    have hli : LinearIndependent ℝ (fun i : Fin (j + 1) => B.basis i.val) :=
      B.basis.orthonormal.linearIndependent.comp _ Fin.val_injective
    have hdim : Module.finrank ℝ W = j + 1 := by
      rw [finrank_span_eq_card hli, Fintype.card_fin]
    refine iInf₂_le_of_le W hdim ?_
    refine iSup₂_le fun v hv => iSup_le fun hvne => ?_
    obtain ⟨c, hc⟩ : ∃ c : Fin (j + 1) → ℝ, v = ∑ i : Fin (j + 1), c i • B.basis i.val := by
      obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hv
      exact ⟨fun i => c i, by simp [Finsupp.sum_fintype]⟩
    let u : L2R n := ∑ i : Fin (j + 1), c i • B.extU i.val
    let g : Fin n → L2R n := fun k => ∑ i : Fin (j + 1), c i • B.grad i.val k
    have hg : IsH10Pair O u g :=
      isH10_finset_sum Finset.univ c (fun i => B.extU i.val) (fun i => B.grad i.val)
        fun i _ => B.isH10 i.val
    have hrestr : ∀ᵐ x ∂(volume.restrict O), u x = v x := by
      rw [hc]
      have hsum_ae : ∀ (s : Finset (Fin (j + 1))),
          ∀ᵐ x ∂(volume.restrict O),
            ((∑ i ∈ s, c i • B.extU i.val : L2R n) : _ → ℝ) x =
            ((∑ i ∈ s, c i • B.basis i.val : L2 O) : _ → ℝ) x := by
        intro s; classical
        induction s using Finset.induction_on with
        | empty =>
          filter_upwards [ae_restrict_of_ae (Lp.coeFn_zero ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))),
            Lp.coeFn_zero ℝ 2 (volume.restrict O)] with x h1 h2
          simp only [Finset.sum_empty]; exact h1.trans h2.symm
        | @insert a t ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha]
          filter_upwards [ae_restrict_of_ae (Lp.coeFn_add (c a • B.extU a.val) (∑ i ∈ t, c i • B.extU i.val)),
            Lp.coeFn_add (c a • B.basis a.val) (∑ i ∈ t, c i • B.basis i.val),
            ae_restrict_of_ae (Lp.coeFn_smul (c a) (B.extU a.val)),
            Lp.coeFn_smul (c a) (B.basis a.val),
            B.ext_eq a.val, ih] with x h1 h2 h3 h4 h5 h6
          rw [h1, h2, Pi.add_apply, Pi.add_apply, h3, h4, Pi.smul_apply, Pi.smul_apply, h5, h6]
      exact hsum_ae Finset.univ
    have hnorm_sq : ‖v‖ ^ 2 = ∑ i : Fin (j + 1), c i ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, hc, sum_inner]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [inner_smul_left, RCLike.conj_to_real, inner_sum, Finset.sum_eq_single i]
      · rw [inner_smul_right, real_inner_self_eq_norm_sq, B.basis.orthonormal.1 i.val]; ring
      · intro k _ hki
        rw [inner_smul_right, B.basis.orthonormal.2 (fun h => hki (Fin.ext h.symm)), mul_zero]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have henergy_eq : ∑ k : Fin n, ‖g k‖ ^ 2 = ∑ i : Fin (j + 1), B.eig i.val * c i ^ 2 := by
      have h1 : ∀ k, ‖g k‖ ^ 2 = ⟪g k, g k⟫_ℝ := fun k => (real_inner_self_eq_norm_sq _).symm
      simp_rw [h1]
      simp only [g, sum_inner, inner_smul_left, RCLike.conj_to_real]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.mul_sum, B.weak_eq i.val u g hg, inner_ext_eq hO (B.isH10 i.val) (B.ext_eq i.val) hrestr,
        hc, inner_sum, Finset.sum_eq_single i]
      · rw [inner_smul_right, real_inner_self_eq_norm_sq, B.basis.orthonormal.1 i.val]; ring
      · intro k _ hki
        rw [inner_smul_right, B.basis.orthonormal.2 (fun h => hki (Fin.ext h.symm)), mul_zero]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hle_real : ∑ k : Fin n, ‖g k‖ ^ 2 ≤ B.eig j * ‖v‖ ^ 2 := by
      rw [henergy_eq, hnorm_sq, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_right (B.eig_mono (Nat.lt_succ_iff.mp i.isLt)) (sq_nonneg _)
    unfold rayleigh
    refine ENNReal.div_le_of_le_mul ?_
    refine (iInf₂_le ⟨u, g⟩ hg).trans (iInf_le_of_le hrestr ?_)
    calc ∑ k : Fin n, (‖g k‖₊ : ENNReal) ^ 2
        = ENNReal.ofReal (∑ k : Fin n, ‖g k‖ ^ 2) := by
          rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
          exact Finset.sum_congr rfl fun k _ => (ofReal_norm_sq_eq_nnnorm_sq (g k)).symm
      _ ≤ ENNReal.ofReal (B.eig j * ‖v‖ ^ 2) := ENNReal.ofReal_le_ofReal hle_real
      _ = ENNReal.ofReal (B.eig j) * (‖v‖₊ : ENNReal) ^ 2 := by
          rw [ENNReal.ofReal_mul (B.eig_pos j).le, ofReal_norm_sq_eq_nnnorm_sq v]
  · refine le_iInf₂ fun W hdim => ?_
    let Lmap : W →ₗ[ℝ] (Fin j → ℝ) :=
      { toFun := fun v i => ⟪B.basis i.val, v.1⟫_ℝ
        map_add' := fun u v => by ext i; simp [inner_add_right]
        map_smul' := fun c u => by ext i; simp [inner_smul_right] }
    have hker_nontriv : ∃ v : W, v ≠ 0 ∧ Lmap v = 0 := by
      by_contra htriv; push Not at htriv
      have hinj : Function.Injective Lmap := (injective_iff_map_eq_zero _).mpr fun v hv => by
        by_contra hne; exact htriv v hne hv
      have hle := LinearMap.finrank_le_finrank_of_injective hinj
      simp [hdim] at hle
    obtain ⟨⟨v, hvW⟩, hvne, hker⟩ := hker_nontriv
    have hvne' : v ≠ 0 := fun h => hvne (Subtype.ext h)
    have horth : ∀ i < j, ⟪B.basis i, v⟫_ℝ = 0 := fun i hi => congr_fun hker ⟨i, hi⟩
    refine le_iSup₂_of_le v hvW (le_iSup_of_le hvne' ?_)
    unfold rayleigh dirichletEnergy
    refine (ENNReal.le_div_iff_mul_le (Or.inl (by simp [hvne'])) (Or.inl (by simp))).mpr ?_
    refine le_iInf₂ fun ⟨u, g⟩ hg => le_iInf fun hrestr => ?_
    have hge := B.rayleigh_ge_of_orth hO hg hrestr horth
    calc ENNReal.ofReal (B.eig j) * (‖v‖₊ : ENNReal) ^ 2
        = ENNReal.ofReal (B.eig j * ‖v‖ ^ 2) := by
          rw [ENNReal.ofReal_mul (B.eig_pos j).le, ofReal_norm_sq_eq_nnnorm_sq v]
      _ ≤ ENNReal.ofReal (∑ k : Fin n, ‖g k‖ ^ 2) := ENNReal.ofReal_le_ofReal hge
      _ = ∑ k : Fin n, (‖g k‖₊ : ENNReal) ^ 2 := by
          rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
          exact Finset.sum_congr rfl fun k _ => ofReal_norm_sq_eq_nnnorm_sq (g k)

/-- `dirichletRieszMean O L` expressed using an ordered `DirichletEigenbasis`. -/
theorem DirichletEigenbasis.dirichletRieszMean_eq {n : ℕ} {O : Set (EuclideanSpace ℝ (Fin n))}
    (hO : IsOpen O) (B : DirichletEigenbasis O) (L : ℝ) :
    dirichletRieszMean O L = ∑' j : ℕ, ENNReal.ofReal (Real.sqrt (max (L - B.eig j) 0)) := by
  unfold dirichletRieszMean
  refine tsum_congr fun j => ?_
  rw [B.dirichletEigenvalue_eq hO j, ← ENNReal.ofReal_sub L (B.eig_pos j).le,
    Real.sqrt_eq_rpow]
  by_cases h : L - B.eig j ≤ 0
  · rw [max_eq_right h, ENNReal.ofReal_of_nonpos h, ENNReal.zero_rpow_of_pos (by norm_num),
      Real.zero_rpow (by norm_num), ENNReal.ofReal_zero]
  · push Not at h
    rw [max_eq_left h.le, ENNReal.ofReal_rpow_of_pos h]

/-- `dirichletCount O L` expressed using an ordered `DirichletEigenbasis`. -/
theorem DirichletEigenbasis.dirichletCount_eq {n : ℕ} {O : Set (EuclideanSpace ℝ (Fin n))}
    (hO : IsOpen O) (B : DirichletEigenbasis O) (L : ℝ) :
    dirichletCount O L = {j : ℕ | B.eig j ≤ L}.encard := by
  unfold dirichletCount
  congr 1; ext j
  simp only [Set.mem_ofPred_eq, B.dirichletEigenvalue_eq hO j]
  constructor
  · intro h
    by_cases hL : 0 ≤ L
    · exact (ENNReal.ofReal_le_ofReal_iff hL).mp h
    · have h0 : ENNReal.ofReal L = 0 := ENNReal.ofReal_of_nonpos (le_of_not_ge hL)
      rw [h0] at h
      have := ENNReal.ofReal_pos.mpr (B.eig_pos j)
      exact absurd (lt_of_lt_of_le this h) (lt_irrefl _)
  · exact ENNReal.ofReal_le_ofReal

/-! ### Dilation scaling (`lem:scale`) -/

/-- `L²` norm squared of `x ↦ s^{-n/2} f(s⁻¹ • x)` equals `‖f‖²`, and `s • O` has
`dirichletEigenvalue (s • O) k = s^{-2} dirichletEigenvalue O k` (`lem:scale`). -/
theorem dirichletRieszMean_scale_of_eig {n : ℕ} {O : Set (EuclideanSpace ℝ (Fin n))}
    {L : ℝ} (hL : 0 < L)
    (heig : ∀ k : ℕ, 1 ≤ k →
      dirichletEigenvalue ((fun x => Real.sqrt L • x) '' O) k =
        ENNReal.ofReal (L⁻¹) * dirichletEigenvalue O k) :
    dirichletRieszMean O L =
      ENNReal.ofReal (Real.sqrt L) * dirichletRieszMean ((fun x => Real.sqrt L • x) '' O) 1 := by
  unfold dirichletRieszMean
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun j => ?_
  rw [heig (j + 1) (Nat.succ_pos j)]
  have h1 : ENNReal.ofReal L - dirichletEigenvalue O (j + 1) =
      ENNReal.ofReal L * (ENNReal.ofReal 1 - ENNReal.ofReal L⁻¹ * dirichletEigenvalue O (j + 1)) := by
    rw [ENNReal.mul_sub (fun _ _ => ENNReal.ofReal_ne_top), ENNReal.ofReal_one, mul_one, ← mul_assoc,
      ← ENNReal.ofReal_mul hL.le, mul_inv_cancel₀ hL.ne', ENNReal.ofReal_one, one_mul]
  rw [h1, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2),
    ENNReal.ofReal_rpow_of_pos hL, ← Real.sqrt_eq_rpow]

end DirichletHalfOrder
