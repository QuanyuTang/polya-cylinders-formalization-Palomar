module

public import DirichletHalfOrder.Product
public import DirichletHalfOrder.ProductBasis
public import DirichletHalfOrder.Compact

/-!
# Cylinder counting inequality and open-cube eigenvalue count (`lem:count`, `lem:cube`)

This module wires `ProductBasis.product_dirichletEigenbasis` into `PolyaLift.product_count_le_riesz`
and `Product.{polya_count_optimal_of_cube, riesz_optimal_of_cube}` to prove:
* `dirichletCount_cylinder_le_riesz`: `N_{Ω × (a, a+ℓ)}(L) ≤ (ℓ / π) R_Ω(L)` (`lem:count`).
* `dirichletCount_openCube_eq`: `N_{(0, s)^n}(1) = #(posLatticeBall n (s / π))` (`lem:cube`).
* `strict_dirichlet_half_order_riesz_optimal`, `strict_dirichlet_polya_count_optimal`,
  `strict_dirichlet_polya_eigenvalue_optimal`,
  `dirichlet_polya_equiv_of_open`.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Real BigOperators Topology InnerProductSpace

namespace DirichletHalfOrder

/-- `N_{Ω × (a, a+ℓ)}(L) ≤ (ℓ / π) R_Ω(L)` (`lem:count`). -/
theorem dirichletCount_cylinder_le_riesz {d : ℕ} (hd : 1 ≤ d)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hne : Ω.Nonempty)
    (hopen : IsOpen Ω) (hfin : volume Ω < ⊤) {a ℓ L : ℝ} (hℓ : 0 < ℓ) (hL : 0 < L) :
    (dirichletCount (cylinderWithBase d Ω a ℓ) L : ENNReal) ≤
      ENNReal.ofReal (ℓ / Real.pi) * dirichletRieszMean Ω L := by
  obtain ⟨B⟩ := exists_dirichletEigenbasis hd hne hopen hfin
  obtain ⟨e, P, hP_eig⟩ := product_dirichletEigenbasis hopen hfin B a ℓ hℓ
  have hO_open : IsOpen (cylinderWithBase d Ω a ℓ) := isOpen_cylinderWithBase hopen a ℓ
  rw [P.dirichletCount_eq hO_open L, B.dirichletRieszMean_eq hopen L]
  have hset_eq : {k : ℕ | P.eig k ≤ L} =
      e ⁻¹' {p : ℕ × ℕ | B.eig p.1 + (Real.pi * ((p.2 : ℝ) + 1) / ℓ) ^ 2 ≤ L} := by
    ext k; simp only [Set.mem_ofPred_eq, Set.mem_preimage, hP_eig k, sinEig]
  have henc : (e ⁻¹' {p : ℕ × ℕ | B.eig p.1 + (Real.pi * ((p.2 : ℝ) + 1) / ℓ) ^ 2 ≤ L}).encard =
      {p : ℕ × ℕ | B.eig p.1 + (Real.pi * ((p.2 : ℝ) + 1) / ℓ) ^ 2 ≤ L}.encard := by
    have hinj := e.injective.encard_image (e ⁻¹' {p : ℕ × ℕ | B.eig p.1 + (Real.pi * ((p.2 : ℝ) + 1) / ℓ) ^ 2 ≤ L})
    rw [Set.image_preimage_eq _ e.surjective] at hinj
    exact hinj.symm
  rw [hset_eq, henc]
  have hfin_B : ∀ t : ℝ, {j : ℕ | B.eig j ≤ t}.Finite := fun t =>
    (B.finite_sublevel (t + 1)).subset fun j (hj : B.eig j ≤ t) => by show B.eig j < t + 1; linarith
  exact product_count_le_riesz hfin_B hℓ hL

/-- Equivalence between counting and eigenvalue forms of Theorem `thm:polya`. -/
theorem dirichlet_polya_equiv_of_open {d : ℕ} (_hd : 1 ≤ d)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hne : Ω.Nonempty)
    (hopen : IsOpen Ω) (hfin : volume Ω < ⊤) (a ℓ : ℝ) (hℓ : 0 < ℓ) :
    (∀ L : ℝ, 0 < L →
      (dirichletCount (cylinderWithBase d Ω a ℓ) L : ENNReal) <
        ENNReal.ofReal (weylConstant (d + 1) * (volume (cylinderWithBase d Ω a ℓ)).toReal *
          L ^ (((d : ℝ) + 1) / 2))) ↔
    (∀ k : ℕ, 1 ≤ k →
      ENNReal.ofReal (4 * Real.pi ^ 2 *
        ((k : ℝ) / (unitBallVolume (d + 1) * (volume (cylinderWithBase d Ω a ℓ)).toReal)) ^
          ((2 : ℝ) / ((d : ℝ) + 1))) <
        dirichletEigenvalue (cylinderWithBase d Ω a ℓ) k) := by
  let O := cylinderWithBase d Ω a ℓ
  have hO_open : IsOpen O := isOpen_cylinderWithBase hopen a ℓ
  have hO_ne : O.Nonempty := cylinderWithBase_nonempty hne a hℓ
  have hO_fin : volume O < ⊤ := cylinderWithBase_volume_lt_top hopen.measurableSet hfin a ℓ
  obtain ⟨P⟩ := exists_dirichletEigenbasis (by omega : 1 ≤ d + 1) hO_ne hO_open hO_fin
  have hV_pos : 0 < (volume O).toReal :=
    ENNReal.toReal_pos (hO_open.measure_pos volume hO_ne).ne' hO_fin.ne
  have hfin_P : ∀ t : ℝ, {j : ℕ | P.eig j ≤ t}.Finite := fun t =>
    (P.finite_sublevel (t + 1)).subset fun j (hj : P.eig j ≤ t) => by show P.eig j < t + 1; linarith
  have habs := polya_equiv_abstract (n := d + 1) (by omega) hV_pos P.eig_pos P.eig_mono hfin_P
  have hpow_eq : (((d + 1 : ℕ) : ℝ) / 2) = ((d : ℝ) + 1) / 2 := by push_cast; rfl
  have hpow2_eq : ((2 : ℝ) / ((d + 1 : ℕ) : ℝ)) = (2 : ℝ) / ((d : ℝ) + 1) := by push_cast; rfl
  constructor
  · intro hcount k hk
    have hL : ∀ L : ℝ, 0 < L →
        (({j : ℕ | P.eig j ≤ L}.encard : ℕ∞) : ENNReal) <
          ENNReal.ofReal (weylConstant (d + 1) * (volume O).toReal * L ^ (((d + 1 : ℕ) : ℝ) / 2)) :=
      fun L hL => by
        rw [← P.dirichletCount_eq hO_open L, hpow_eq]
        exact hcount L hL
    have he := habs.mp hL k hk
    have hkeq : k - 1 + 1 = k := by omega
    have heig_eq := P.dirichletEigenvalue_eq hO_open (k - 1)
    rw [hkeq] at heig_eq
    rw [heig_eq, ← hpow2_eq]
    exact (ENNReal.ofReal_lt_ofReal_iff (P.eig_pos (k - 1))).mpr he
  · intro heig L hL
    have hE : ∀ k : ℕ, 1 ≤ k →
        4 * Real.pi ^ 2 * ((k : ℝ) / (unitBallVolume (d + 1) * (volume O).toReal)) ^
          ((2 : ℝ) / ((d + 1 : ℕ) : ℝ)) < P.eig (k - 1) := fun k hk => by
      have h := heig k hk
      have hkeq : k - 1 + 1 = k := by omega
      have heig_eq := P.dirichletEigenvalue_eq hO_open (k - 1)
      rw [hkeq] at heig_eq
      rw [heig_eq, ← hpow2_eq] at h
      exact (ENNReal.ofReal_lt_ofReal_iff (P.eig_pos (k - 1))).mp h
    rw [P.dirichletCount_eq hO_open L, ← hpow_eq]
    exact habs.mpr hE L hL

/-- Explicit Dirichlet eigenbasis on the open cube `(0, s)^n` with eigenvalues
`∑_i ((j_i + 1) π / s)²` (`lem:cube`). -/
theorem openCube_exists_eigenbasis : ∀ (n : ℕ) (_hn : 1 ≤ n) {s : ℝ} (_hs : 0 < s),
    ∃ (e : ℕ ≃ (Fin n → ℕ)) (B : DirichletEigenbasis (openCube n s)),
      ∀ k : ℕ, B.eig k = ∑ i : Fin n, sinEig s (e k i)
  | 0, hn, _, _ => absurd hn (by norm_num)
  | 1, _, s, hs => by
    let e : ℕ ≃ (Fin 1 → ℕ) :=
      { toFun := fun j _ => j
        invFun := fun f => f 0
        left_inv := fun _ => rfl
        right_inv := fun f => funext fun i => by fin_cases i; rfl }
    have hO_eq : openCube 1 s = intervalSet1D 0 s := by
      ext x; simp only [openCube, intervalSet1D, Set.mem_ofPred_eq, zero_add]
      exact ⟨fun h => h 0, fun h i => by fin_cases i; exact h⟩
    choose uP gP hmemP huP hgP using fun j : ℕ => sinFun_isH10Pair_Ioo (a := 0) hs j
    let O := openCube 1 s
    have hO_open : IsOpen O := openCube_isOpen 1 s
    let vP (j : ℕ) : L2 O := ((Lp.memLp (uP j)).mono_measure (Measure.restrict_le_self (s := O))).toLp (uP j)
    have hv_orth : Orthonormal ℝ vP := by
      rw [orthonormal_iff_ite]
      intro i j
      rw [L2.inner_def]
      have hmp1 := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1)).trans
        (volume_preserving_funUnique (Fin 1) ℝ)
      have h1 : ∫ x in O, inner ℝ (vP i x) (vP j x) =
          ∫ t in Set.Ioo 0 s, sinFun s i t * sinFun s j t := by
        have hres : ∫ x in O, inner ℝ (vP i x) (vP j x) =
            ∫ x : EuclideanSpace ℝ (Fin 1), (intervalSet1D 0 s).indicator
              (fun x => sinFun s i (x 0) * sinFun s j (x 0)) x := by
          rw [← integral_indicator hO_open.measurableSet]
          refine integral_congr_ae ?_
          have hvi := (ae_restrict_iff' hO_open.measurableSet).mp
            (((Lp.memLp (uP i)).mono_measure (Measure.restrict_le_self (s := O))).coeFn_toLp)
          have hvj := (ae_restrict_iff' hO_open.measurableSet).mp
            (((Lp.memLp (uP j)).mono_measure (Measure.restrict_le_self (s := O))).coeFn_toLp)
          have hui := huP i
          have huj := huP j
          filter_upwards [hvi, hvj, hui, huj] with x hxi hxj hux huy
          by_cases hx : x ∈ intervalSet1D 0 s
          · have hxO : x ∈ O := by change x ∈ openCube 1 s; rw [hO_eq]; exact hx
            have hx0 : x.ofLp 0 ∈ Set.Ioo 0 (0 + s) := by simpa [intervalSet1D] using hx
            rw [Set.indicator_of_mem hxO, Set.indicator_of_mem hx]
            have hi' : vP i x = sinFun s i (x 0) := by
              rw [hxi hxO, hux, ite_eq_left hx0, sub_zero]
            have hj' : vP j x = sinFun s j (x 0) := by
              rw [hxj hxO, huy, ite_eq_left hx0, sub_zero]
            rw [hi', hj']; simp [mul_comm]
          · have hxO : x ∉ O := fun h => hx (by rw [← hO_eq]; exact h)
            simp [hx, hxO]
        rw [hres]
        have h2 := hmp1.symm.integral_comp'
          (g := fun x : EuclideanSpace ℝ (Fin 1) =>
            (intervalSet1D 0 s).indicator (fun x => sinFun s i (x 0) * sinFun s j (x 0)) x)
        rw [← h2, ← integral_indicator measurableSet_Ioo]
        refine integral_congr_ae (Eventually.of_forall fun t => ?_)
        have ht_iff : ((MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans
            (MeasurableEquiv.funUnique (Fin 1) ℝ)).symm t ∈ intervalSet1D 0 s ↔ t ∈ Set.Ioo 0 s := by
          simp [intervalSet1D]
        have ht0 : (((MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans
            (MeasurableEquiv.funUnique (Fin 1) ℝ)).symm t) 0 = t := rfl
        dsimp only
        by_cases ht : t ∈ Set.Ioo 0 s
        · rw [Set.indicator_of_mem (ht_iff.mpr ht), Set.indicator_of_mem ht, ht0]
        · rw [Set.indicator_of_notMem (mt ht_iff.mp ht), Set.indicator_of_notMem ht]
      rw [h1, integral_sinFun_mul_sinFun hs i j]
    have hv_bot : (Submodule.span ℝ (Set.range vP))ᗮ = ⊥ := by
      rw [eq_bot_iff]; intro h hh
      have hmp1 := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1)).trans
        (volume_preserving_funUnique (Fin 1) ℝ)
      let e1 := ((MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm).trans (MeasurableEquiv.funUnique (Fin 1) ℝ)
      let ht : ℝ → ℝ := fun t => h (e1.symm t)
      have hmem_t : MemLp ht 2 (volume.restrict (Set.Ioo 0 s)) := by
        have hres := hmp1.symm.restrict_preimage_emb e1.symm.measurableEmbedding O
        have hp : e1.symm ⁻¹' O = Set.Ioo 0 s := by ext t; simp [O, hO_eq, intervalSet1D, e1]
        rw [hp] at hres
        exact (Lp.memLp h).comp_measurePreserving hres
      have horth_t : ∀ j : ℕ, ∫ t in Set.Ioo 0 s, ht t * sinFun s j t = 0 := fun j => by
        have h0 : ⟪vP j, h⟫_ℝ = 0 :=
          (Submodule.mem_orthogonal _ _).mp hh (vP j) (Submodule.subset_span ⟨j, rfl⟩)
        rw [L2.inner_def] at h0
        have h1 : ∫ x in O, inner ℝ (vP j x) (h x) = ∫ t in Set.Ioo 0 s, ht t * sinFun s j t := by
          have hres := hmp1.symm.setIntegral_preimage_emb e1.symm.measurableEmbedding
            (fun x => inner ℝ (vP j x) (h x)) O
          have hp : e1.symm ⁻¹' O = Set.Ioo 0 s := by ext t; simp [O, hO_eq, intervalSet1D, e1]
          rw [hp] at hres
          rw [← hres]
          refine integral_congr_ae ?_
          have hvj_ae : ∀ᵐ x ∂(volume.restrict O), vP j x = sinFun s j (x 0) := by
            filter_upwards [((Lp.memLp (uP j)).mono_measure (Measure.restrict_le_self (s := O))).coeFn_toLp,
              ae_restrict_of_ae (huP j), ae_restrict_mem hO_open.measurableSet] with x h1 h2 hx
            rw [h1, h2]
            have hx0 : x.ofLp 0 ∈ Set.Ioo 0 (0 + s) := by simpa [openCube] using hx 0
            rw [ite_eq_left hx0, sub_zero]
          have hres_mp := hmp1.symm.restrict_preimage_emb e1.symm.measurableEmbedding O
          rw [hp] at hres_mp
          filter_upwards [hres_mp.quasiMeasurePreserving.ae hvj_ae] with t hvt
          change inner ℝ (vP j (e1.symm t)) (h (e1.symm t)) = h (e1.symm t) * sinFun s j t
          rw [hvt]; simp [e1]
        linarith
      have h0_t := sinFun_complete_Ioo hs hmem_t horth_t
      have hres_mp := hmp1.restrict_preimage_emb e1.measurableEmbedding (Set.Ioo 0 s)
      have hp : e1 ⁻¹' Set.Ioo 0 s = O := by ext x; simp [O, hO_eq, intervalSet1D, e1]
      rw [hp] at hres_mp
      apply Lp.ext
      filter_upwards [hres_mp.quasiMeasurePreserving.ae h0_t, Lp.coeFn_zero ℝ 2 (volume.restrict O)] with x hx hz
      rw [hz, Pi.zero_apply]
      have hxx : e1.symm (e1 x) = x := e1.symm_apply_apply x
      rw [← hxx]; exact hx
    refine ⟨e, {
      basis := HilbertBasis.mkOfOrthogonalEqBot hv_orth hv_bot
      eig := sinEig s
      eig_pos := sinEig_pos hs
      eig_mono := fun i j hij => by
        unfold sinEig
        have h1 : 0 ≤ Real.pi * ((i : ℝ) + 1) / s := by positivity [Real.pi_pos]
        have h2 : Real.pi * ((i : ℝ) + 1) / s ≤ Real.pi * ((j : ℝ) + 1) / s := by
          gcongr
        nlinarith
      finite_sublevel := fun t => by
        by_cases ht : 0 < t
        · refine (Finset.range (Nat.floor (s * Real.sqrt t / Real.pi) + 1)).finite_toSet.subset ?_
          intro j hj; simp only [Set.mem_ofPred_eq, sinEig] at hj
          have h1 : Real.pi * ((j : ℝ) + 1) / s < Real.sqrt t :=
            (Real.lt_sqrt (by positivity [Real.pi_pos])).mpr hj
          have h2 : (j : ℝ) ≤ s * Real.sqrt t / Real.pi :=
            (le_div_iff₀ Real.pi_pos).mpr (by nlinarith [(div_lt_iff₀ hs).mp h1, Real.pi_pos])
          exact Finset.mem_coe.mpr (Finset.mem_range.mpr
            (Nat.lt_succ_of_le ((Nat.le_floor_iff (by positivity [Real.pi_pos])).mpr h2)))
        · have : {j : ℕ | sinEig s j < t} = ∅ := by
            ext j; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
            linarith [sinEig_pos hs j]
          rw [this]; exact Set.finite_empty
      extU := uP
      grad := fun j _ => gP j
      isH10 := fun j => by simpa [O, hO_eq] using hmemP j
      ext_eq := fun j => by
        simp only [HilbertBasis.coe_mkOfOrthogonalEqBot]
        filter_upwards [((Lp.memLp (uP j)).mono_measure
          (Measure.restrict_le_self (s := O))).coeFn_toLp] with x hx; exact hx.symm
      weak_eq := fun j w gw hw => by
        simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
        have hw' : IsH10Pair (intervalSet1D 0 s) w gw := by rwa [← hO_eq]
        exact sinFun_weak_eq_of_component hs j
          (fun h => by have := h.1; linarith)
          (fun h => by have := h.2; linarith)
          (huP j) (hgP j) hw'
    }, fun k => by simp [e]⟩
  | n + 2, _, s, hs => by
    obtain ⟨e1, B1, hB1⟩ := openCube_exists_eigenbasis (n + 1) (by omega) hs
    have hO_eq : openCube (n + 2) s = cylinderWithBase (n + 1) (openCube (n + 1) s) 0 s :=
      openCube_succ_eq_cylinder (n + 1) s
    obtain ⟨e2, P, hP⟩ := product_dirichletEigenbasis (openCube_isOpen (n + 1) s)
      (openCube_volume_lt_top (n + 1) hs.le) B1 0 s hs
    let equivFin : (Fin (n + 1) → ℕ) × ℕ ≃ (Fin (n + 2) → ℕ) :=
      { toFun := fun p => Fin.snoc p.1 p.2
        invFun := fun f => (fun i => f i.castSucc, f (Fin.last (n + 1)))
        left_inv := fun ⟨f, m⟩ => by ext i <;> simp [Fin.snoc_castSucc, Fin.snoc_last]
        right_inv := fun f => by ext i; exact Fin.lastCases (by simp) (by intro j; simp) i }
    let e : ℕ ≃ (Fin (n + 2) → ℕ) :=
      (e2.trans (Equiv.prodCongr e1 (Equiv.refl ℕ))).trans equivFin
    have hset_eq : openCube (n + 2) s = cylinderWithBase (n + 1) (openCube (n + 1) s) 0 s :=
      openCube_succ_eq_cylinder (n + 1) s
    let B : DirichletEigenbasis (openCube (n + 2) s) := hset_eq.symm ▸ P
    refine ⟨e, B, fun k => ?_⟩
    have hsum : ∑ i : Fin (n + 2), sinEig s (e k i) =
        (∑ i : Fin (n + 1), sinEig s (e1 (e2 k).1 i)) + sinEig s (e2 k).2 := by
      rw [Fin.sum_univ_castSucc]; congr 1
      · refine Finset.sum_congr rfl fun i _ => ?_
        simp [e, equivFin, Fin.snoc_castSucc]
      · simp [e, equivFin, Fin.snoc_last]
    have hBeig : B.eig k = P.eig k := by
      dsimp only [B]
      have hcast : ∀ {S T : Set (EuclideanSpace ℝ (Fin (n + 2)))} (h : S = T)
          (Q : DirichletEigenbasis S), (h ▸ Q).eig k = Q.eig k := by rintro _ _ rfl _; rfl
      exact hcast hset_eq.symm P
    rw [hBeig, hP k, hB1 (e2 k).1, hsum]

/-- Exact Dirichlet eigenvalue count on the open cube `(0, s)^n` at `L = 1` (`lem:cube`). -/
theorem dirichletCount_openCube_eq (n : ℕ) (hn : 1 ≤ n) {s : ℝ} (hs : 0 < s) :
    dirichletCount (openCube n s) 1 = ((posLatticeBall n (s / Real.pi)).ncard : ℕ∞) := by
  obtain ⟨e, B, hB⟩ := openCube_exists_eigenbasis n hn hs
  rw [B.dirichletCount_eq (openCube_isOpen n s) 1]
  have hiff : ∀ f : Fin n → ℕ,
      (∑ i : Fin n, sinEig s (f i) ≤ 1) ↔ f ∈ posLatticeBall n (s / Real.pi) := fun f => by
    unfold sinEig posLatticeBall
    simp only [Set.mem_ofPred_eq]
    have hpos : 0 < (s / Real.pi) ^ 2 := by positivity [Real.pi_pos]
    have hsum : ∑ i : Fin n, (Real.pi * ((f i : ℝ) + 1) / s) ^ 2 =
        (∑ i : Fin n, ((f i : ℝ) + 1) ^ 2) / (s / Real.pi) ^ 2 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      field_simp [hs.ne', Real.pi_pos.ne']
    rw [hsum, div_le_one hpos]
  have hset : e '' {k : ℕ | B.eig k ≤ 1} = posLatticeBall n (s / Real.pi) := by
    ext f; simp only [Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨k, hk, rfl⟩; rw [hB k] at hk; exact (hiff (e k)).mp hk
    · intro hf; refine ⟨e.symm f, ?_, e.apply_symm_apply f⟩
      rw [hB, e.apply_symm_apply]; exact (hiff f).mpr hf
  have hcard1 : {k : ℕ | B.eig k ≤ 1}.encard = (e '' {k : ℕ | B.eig k ≤ 1}).encard :=
    (e.injective.encard_image _).symm
  rw [hcard1, hset]
  have hfin := posLatticeBall_finite n (by positivity [Real.pi_pos] : 0 ≤ s / Real.pi)
  rw [hfin.encard_eq_coe_toFinset_card, Set.ncard_eq_toFinset_card _ hfin]

/-- Optimality of `C_d` in Theorem `thm:riesz`. -/
theorem strict_dirichlet_half_order_riesz_optimal (d : ℕ) (hd : 1 ≤ d)
    (C : ℝ) (hC : C < rieszConstant d) :
    ∃ (Ω : Set (EuclideanSpace ℝ (Fin d))) (_ : Ω.Nonempty) (_ : IsOpen Ω) (_ : volume Ω < ⊤)
      (L : ℝ) (_ : 0 < L),
      ENNReal.ofReal (C * (volume Ω).toReal * L ^ (((d : ℝ) + 1) / 2)) <
        dirichletRieszMean Ω L :=
  riesz_optimal_of_cube d hd C hC
    (fun s hs => dirichletCount_openCube_eq (d + 1) (by omega) hs)
    (fun s hs => by
      rw [openCube_succ_eq_cylinder d s]
      exact dirichletCount_cylinder_le_riesz hd (openCube_nonempty d hs)
        (openCube_isOpen d s) (openCube_volume_lt_top d hs.le) hs zero_lt_one)

/-- Optimality of `W_{d+1}` in Theorem `thm:polya` (counting form). -/
theorem strict_dirichlet_polya_count_optimal (d : ℕ) (hd : 1 ≤ d)
    (W : ℝ) (hW : W < weylConstant (d + 1)) :
    ∃ (Ω : Set (EuclideanSpace ℝ (Fin d))) (_ : Ω.Nonempty) (_ : IsOpen Ω) (_ : volume Ω < ⊤)
      (a ℓ : ℝ) (_ : 0 < ℓ) (L : ℝ) (_ : 0 < L),
      ENNReal.ofReal (W * (volume (cylinderWithBase d Ω a ℓ)).toReal *
        L ^ (((d : ℝ) + 1) / 2)) <
        (dirichletCount (cylinderWithBase d Ω a ℓ) L : ENNReal) :=
  polya_count_optimal_of_cube d hd W hW
    (fun s hs => dirichletCount_openCube_eq (d + 1) (by omega) hs)

/-- Optimality of `4π² / ω_{d+1}^{2/(d+1)}` in Theorem `thm:polya` (eigenvalue form). -/
theorem strict_dirichlet_polya_eigenvalue_optimal (d : ℕ) (hd : 1 ≤ d)
    (K : ℝ) (hK : 4 * Real.pi ^ 2 / unitBallVolume (d + 1) ^ ((2 : ℝ) / ((d : ℝ) + 1)) < K) :
    ∃ (Ω : Set (EuclideanSpace ℝ (Fin d))) (_ : Ω.Nonempty) (_ : IsOpen Ω) (_ : volume Ω < ⊤)
      (a ℓ : ℝ) (_ : 0 < ℓ) (k : ℕ) (_ : 1 ≤ k),
      dirichletEigenvalue (cylinderWithBase d Ω a ℓ) k <
        ENNReal.ofReal (K *
          ((k : ℝ) / (volume (cylinderWithBase d Ω a ℓ)).toReal) ^
            ((2 : ℝ) / ((d : ℝ) + 1))) := by
  have hω : 0 < unitBallVolume (d + 1) := unitBallVolume_pos (d + 1)
  have hK_pos : 0 < K := lt_trans (by positivity [Real.pi_pos]) hK
  set W : ℝ := unitBallVolume (d + 1) * (4 * Real.pi ^ 2 / (unitBallVolume (d + 1) ^ ((2 : ℝ) / ((d : ℝ) + 1)) * K)) ^ (((d : ℝ) + 1) / 2) / (2 * Real.pi) ^ (d + 1)
  have hratio_lt : 4 * Real.pi ^ 2 / (unitBallVolume (d + 1) ^ ((2 : ℝ) / ((d : ℝ) + 1)) * K) < 1 := by
    rw [div_lt_one (by positivity)]
    have h1 := (div_lt_iff₀ (Real.rpow_pos_of_pos hω _)).mp hK
    linarith
  have hratio_pos : 0 < 4 * Real.pi ^ 2 / (unitBallVolume (d + 1) ^ ((2 : ℝ) / ((d : ℝ) + 1)) * K) := by
    positivity [Real.pi_pos]
  have hW_lt : W < weylConstant (d + 1) := by
    unfold weylConstant
    have hpow_lt : (4 * Real.pi ^ 2 / (unitBallVolume (d + 1) ^ ((2 : ℝ) / ((d : ℝ) + 1)) * K)) ^
        (((d : ℝ) + 1) / 2) < 1 :=
      Real.rpow_lt_one hratio_pos.le hratio_lt (by positivity)
    dsimp only [W]
    have hden_pos : 0 < (2 * Real.pi) ^ (d + 1) := by positivity [Real.pi_pos]
    exact div_lt_div_of_pos_right (by nlinarith) hden_pos
  obtain ⟨Ω, hne, hopen, hfin, a, ℓ, hℓ, L, hL, hlt⟩ :=
    strict_dirichlet_polya_count_optimal d hd W hW_lt
  let O := cylinderWithBase d Ω a ℓ
  have hO_open : IsOpen O := isOpen_cylinderWithBase hopen a ℓ
  have hO_ne : O.Nonempty := cylinderWithBase_nonempty hne a hℓ
  have hO_fin : volume O < ⊤ := cylinderWithBase_volume_lt_top hopen.measurableSet hfin a ℓ
  have hV_pos : 0 < (volume O).toReal :=
    ENNReal.toReal_pos (hO_open.measure_pos volume hO_ne).ne' hO_fin.ne
  obtain ⟨P⟩ := exists_dirichletEigenbasis (by omega : 1 ≤ d + 1) hO_ne hO_open hO_fin
  rw [P.dirichletCount_eq hO_open L] at hlt
  have hfin_L : {j : ℕ | P.eig j ≤ L}.Finite :=
    (P.finite_sublevel (L + 1)).subset fun j (hj : P.eig j ≤ L) => by show P.eig j < L + 1; linarith
  rw [hfin_L.encard_eq_coe_toFinset_card] at hlt
  set k := hfin_L.toFinset.card
  have hW_pos : 0 < W := by dsimp only [W]; positivity [Real.pi_pos]
  have hk_gt : W * (volume O).toReal * L ^ (((d : ℝ) + 1) / 2) < (k : ℝ) := by
    have h1 := ENNReal.toReal_strict_mono (by simp) hlt
    rw [ENNReal.toReal_ofReal (by positivity)] at h1
    simpa [k] using h1
  have hk1 : 1 ≤ k := Nat.pos_of_ne_zero fun hz => by
    rw [hz, Nat.cast_zero] at hk_gt; linarith [show 0 < W * (volume O).toReal * L ^ (((d : ℝ) + 1) / 2) by positivity]
  have heig_le : P.eig (k - 1) ≤ L := by
    by_contra hgt; push Not at hgt
    have hsub : hfin_L.toFinset ⊆ Finset.range (k - 1) := fun j hj => by
      have hj_le : P.eig j ≤ L := hfin_L.mem_toFinset.mp hj
      refine Finset.mem_range.mpr ?_
      by_contra hge; push Not at hge
      linarith [P.eig_mono hge]
    have hcard_le := Finset.card_le_card hsub
    rw [Finset.card_range] at hcard_le; omega
  have hL_lt : L < K * ((k : ℝ) / (volume O).toReal) ^ ((2 : ℝ) / ((d : ℝ) + 1)) := by
    have h1 : W * L ^ (((d : ℝ) + 1) / 2) < (k : ℝ) / (volume O).toReal :=
      (lt_div_iff₀ hV_pos).mpr (by linarith)
    have h2 := Real.rpow_lt_rpow (by positivity) h1 (show (0 : ℝ) < 2 / ((d : ℝ) + 1) by positivity)
    rw [Real.mul_rpow hW_pos.le (Real.rpow_nonneg hL.le _),
      ← Real.rpow_mul hL.le,
      show ((d : ℝ) + 1) / 2 * (2 / ((d : ℝ) + 1)) = 1 by field_simp [show (d : ℝ) + 1 ≠ 0 by positivity],
      Real.rpow_one] at h2
    have hW_pow : W ^ ((2 : ℝ) / ((d : ℝ) + 1)) = K⁻¹ := by
      have hW_eq : W = weylConstant (d + 1) *
          (4 * Real.pi ^ 2 / (unitBallVolume (d + 1) ^ ((2 : ℝ) / ((d : ℝ) + 1)) * K)) ^
            (((d : ℝ) + 1) / 2) := by
        unfold weylConstant; dsimp only [W]; ring
      have hweyl_pow : weylConstant (d + 1) ^ ((2 : ℝ) / ((d : ℝ) + 1)) =
          unitBallVolume (d + 1) ^ ((2 : ℝ) / ((d : ℝ) + 1)) / (4 * Real.pi ^ 2) := by
        unfold weylConstant
        rw [Real.div_rpow hω.le (by positivity [Real.pi_pos])]
        congr 1
        rw [← Real.rpow_natCast (2 * Real.pi) (d + 1), ← Real.rpow_mul (by positivity [Real.pi_pos]),
          show ((d + 1 : ℕ) : ℝ) * ((2 : ℝ) / ((d : ℝ) + 1)) = 2 by push_cast; field_simp [show (d : ℝ) + 1 ≠ 0 by positivity],
          Real.rpow_two]
        ring
      rw [hW_eq, Real.mul_rpow (weylConstant_pos (d + 1)).le (Real.rpow_nonneg hratio_pos.le _),
        hweyl_pow, ← Real.rpow_mul hratio_pos.le,
        show ((d : ℝ) + 1) / 2 * (2 / ((d : ℝ) + 1)) = 1 by field_simp [show (d : ℝ) + 1 ≠ 0 by positivity],
        Real.rpow_one]
      have hωp : unitBallVolume (d + 1) ^ ((2 : ℝ) / ((d : ℝ) + 1)) ≠ 0 := (Real.rpow_pos_of_pos hω _).ne'
      field_simp [hωp, Real.pi_pos.ne', hK_pos.ne']
    rw [hW_pow] at h2
    have hmul := mul_lt_mul_of_pos_left h2 hK_pos
    rwa [← mul_assoc, mul_inv_cancel₀ hK_pos.ne', one_mul] at hmul
  refine ⟨Ω, hne, hopen, hfin, a, ℓ, hℓ, k, hk1, ?_⟩
  have hkeq : k - 1 + 1 = k := by omega
  have heig_eq := P.dirichletEigenvalue_eq hO_open (k - 1)
  rw [hkeq] at heig_eq
  rw [heig_eq]
  exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (lt_of_le_of_lt heig_le hL_lt)

end DirichletHalfOrder
