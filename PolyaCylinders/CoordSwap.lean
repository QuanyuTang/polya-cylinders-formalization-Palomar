module

public import Mathlib
public import PolyaCylinders.Defs

/-!
# Coordinate-swap invariance for cylinders `(0, a) × Ω` vs `Ω × (0, a)`

Bridges the paper's convention `leftCylinder n a Ω = (0, a) × Ω` with the coordinate convention
`Ω × (0, a)` used in `DirichletHalfOrder` and `NeumannHalfOrder` via the cyclic permutation
`finRotate (n + 1)` on `Fin (n + 1)`.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal Real BigOperators

namespace PolyaCylinders

/-- Coordinate-reordering permutation `σ : Fin (n + 1) ≃ Fin (n + 1)` sending
`0 ↦ Fin.last n` and `i.succ ↦ i.castSucc`. -/
def shiftLastEquiv (n : ℕ) : Fin (n + 1) ≃ Fin (n + 1) :=
  { toFun := Fin.cases (Fin.last n) (fun i => i.castSucc)
    invFun := Fin.lastCases 0 (fun i => i.succ)
    left_inv := fun k => Fin.cases (by simp) (fun i => by simp) k
    right_inv := fun k => Fin.lastCases (by simp) (fun i => by simp) k }

/-- The linear isometry equivalence on `ℝ^{n+1}` implementing the coordinate shift
`(t, y_1, ..., y_n) ↦ (y_1, ..., y_n, t)`. -/
noncomputable def shiftLastLIE (n : ℕ) :
    EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (shiftLastEquiv n)

lemma shiftLastLIE_apply_castSucc (n : ℕ) (x : EuclideanSpace ℝ (Fin (n + 1))) (i : Fin n) :
    shiftLastLIE n x i.castSucc = x i.succ := by
  change x ((shiftLastEquiv n).symm i.castSucc) = x i.succ
  simp [shiftLastEquiv]

lemma shiftLastLIE_apply_last (n : ℕ) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    shiftLastLIE n x (Fin.last n) = x 0 := by
  change x ((shiftLastEquiv n).symm (Fin.last n)) = x 0
  simp [shiftLastEquiv]

lemma shiftLastLIE_single (n : ℕ) (k : Fin (n + 1)) :
    shiftLastLIE n (EuclideanSpace.single k 1) =
      EuclideanSpace.single (shiftLastEquiv n k) 1 := by
  ext j
  change (EuclideanSpace.single k (1 : ℝ)) ((shiftLastEquiv n).symm j) =
    (EuclideanSpace.single (shiftLastEquiv n k) (1 : ℝ)) j
  simp only [PiLp.single_apply]
  by_cases h : j = shiftLastEquiv n k
  · subst h; simp
  · have h' : (shiftLastEquiv n).symm j ≠ k := fun heq => h (by rw [← heq]; simp)
    simp [h, h']

lemma shiftLastLIE_preimage_cylinder (n : ℕ) (a : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    (shiftLastLIE n) ⁻¹' DirichletHalfOrder.cylinderWithBase n Ω 0 a = leftCylinder n a Ω := by
  ext x
  simp only [Set.mem_preimage, DirichletHalfOrder.cylinderWithBase, leftCylinder,
    Set.mem_ofPred_eq, zero_add, shiftLastLIE_apply_castSucc, shiftLastLIE_apply_last, and_comm]

lemma shiftLastLIE_preimage_neumannCylinder (n : ℕ) (a : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    (shiftLastLIE n) ⁻¹' NeumannHalfOrder.cylinder n Ω a = leftCylinder n a Ω := by
  ext x
  simp only [Set.mem_preimage, NeumannHalfOrder.cylinder, leftCylinder,
    Set.mem_ofPred_eq, shiftLastLIE_apply_castSucc, shiftLastLIE_apply_last, and_comm]

lemma shiftLastLIE_measurePreserving (n : ℕ) :
    MeasurePreserving (shiftLastLIE n) volume volume :=
  (shiftLastLIE n).measurePreserving

lemma volume_leftCylinder (n : ℕ) (a : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    volume (leftCylinder n a Ω) = volume (DirichletHalfOrder.cylinderWithBase n Ω 0 a) := by
  rw [← shiftLastLIE_preimage_cylinder]
  have hmp : MeasurePreserving (shiftLastLIE n).toHomeomorph.toMeasurableEquiv volume volume :=
    shiftLastLIE_measurePreserving n
  exact hmp.measure_preimage_equiv _

lemma volume_leftCylinder_neumann (n : ℕ) (a : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    volume (leftCylinder n a Ω) = volume (NeumannHalfOrder.cylinder n Ω a) := by
  rw [← shiftLastLIE_preimage_neumannCylinder]
  have hmp : MeasurePreserving (shiftLastLIE n).toHomeomorph.toMeasurableEquiv volume volume :=
    shiftLastLIE_measurePreserving n
  exact hmp.measure_preimage_equiv _

private noncomputable def compLIE {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} (𝕜 : Type*) [RCLike 𝕜]
    (e : α ≃ᵐ β) (hmp : MeasurePreserving e μ ν) :
    Lp 𝕜 2 ν ≃ₗᵢ[𝕜] Lp 𝕜 2 μ :=
  let fwd := Lp.compMeasurePreservingₗᵢ 𝕜 e hmp
  let bwd := Lp.compMeasurePreservingₗᵢ 𝕜 e.symm (hmp.symm e)
  { toFun := fwd
    invFun := bwd
    map_add' := fwd.map_add'
    map_smul' := fwd.map_smul'
    left_inv := fun f => by
      apply Lp.ext
      filter_upwards [Lp.coeFn_compMeasurePreserving (fwd f) (hmp.symm e),
        (hmp.symm e).quasiMeasurePreserving.ae (Lp.coeFn_compMeasurePreserving f hmp)] with x h1 h2
      simpa [fwd, bwd, Function.comp_def, e.apply_symm_apply] using h1.trans h2
    right_inv := fun f => by
      apply Lp.ext
      filter_upwards [Lp.coeFn_compMeasurePreserving (bwd f) hmp,
        hmp.quasiMeasurePreserving.ae (Lp.coeFn_compMeasurePreserving f (hmp.symm e))] with x h1 h2
      simpa [fwd, bwd, Function.comp_def, e.symm_apply_apply] using h1.trans h2
    norm_map' := fwd.norm_map' }

private lemma compLIE_coeFn {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} (𝕜 : Type*) [RCLike 𝕜]
    (e : α ≃ᵐ β) (hmp : MeasurePreserving e μ ν) (f : Lp 𝕜 2 ν) :
    (compLIE 𝕜 e hmp f : α → 𝕜) =ᵐ[μ] f ∘ e :=
  Lp.coeFn_compMeasurePreserving f hmp

private lemma compLIE_symm_coeFn {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} (𝕜 : Type*) [RCLike 𝕜]
    (e : α ≃ᵐ β) (hmp : MeasurePreserving e μ ν) (f : Lp 𝕜 2 μ) :
    ((compLIE 𝕜 e hmp).symm f : β → 𝕜) =ᵐ[ν] f ∘ e.symm :=
  Lp.coeFn_compMeasurePreserving f (hmp.symm e)

/-- Pullback of Dirichlet eigenvalues along any linear isometry equivalence permuting coordinates. -/
theorem dirichletEigenvalue_preimage_shiftLast (n : ℕ)
    (O : Set (EuclideanSpace ℝ (Fin (n + 1)))) (k : ℕ) :
    DirichletHalfOrder.dirichletEigenvalue ((shiftLastLIE n) ⁻¹' O) k =
      DirichletHalfOrder.dirichletEigenvalue O k := by
  let L := shiftLastLIE n
  let Le := L.toHomeomorph.toMeasurableEquiv
  let σ := shiftLastEquiv n
  have hmp : MeasurePreserving Le volume volume := L.measurePreserving
  have hmp_res : MeasurePreserving Le (volume.restrict (L ⁻¹' O)) (volume.restrict O) :=
    hmp.restrict_preimage_emb Le.measurableEmbedding O
  -- Pullback `L²(O; ℝ) ≃ₗᵢ[ℝ] L²(L⁻¹' O; ℝ)`
  let U : DirichletHalfOrder.L2 O ≃ₗᵢ[ℝ] DirichletHalfOrder.L2 (L ⁻¹' O) :=
    compLIE ℝ Le hmp_res
  -- Pullback on `L²(ℝ^{n+1}; ℝ)`
  let UR : DirichletHalfOrder.L2R (n + 1) ≃ₗᵢ[ℝ] DirichletHalfOrder.L2R (n + 1) :=
    compLIE ℝ Le hmp
  -- Action on `H¹₀` pairs: `(u, g) ↦ (UR u, fun i => UR (g (σ i)))`
  have hH10_iff : ∀ (u : DirichletHalfOrder.L2R (n + 1))
      (g : Fin (n + 1) → DirichletHalfOrder.L2R (n + 1)),
      DirichletHalfOrder.IsH10Pair (L ⁻¹' O) (UR u) (fun i => UR (g (σ i))) ↔
      DirichletHalfOrder.IsH10Pair O u g := by
    let Φ : DirichletHalfOrder.H1Ambient (n + 1) ≃ₗᵢ[ℝ] DirichletHalfOrder.H1Ambient (n + 1) :=
      { toFun := fun p => WithLp.toLp 2 (UR p.fst, WithLp.toLp 2 fun i => UR (p.snd (σ i)))
        invFun := fun p => WithLp.toLp 2 (UR.symm p.fst, WithLp.toLp 2 fun j => UR.symm (p.snd (σ.symm j)))
        left_inv := fun p => by
          apply WithLp.ofLp_injective 2; refine Prod.ext (UR.symm_apply_apply _) ?_
          apply WithLp.ofLp_injective 2; ext j; simp [UR.symm_apply_apply]
        right_inv := fun p => by
          apply WithLp.ofLp_injective 2; refine Prod.ext (UR.apply_symm_apply _) ?_
          apply WithLp.ofLp_injective 2; ext i; simp [UR.apply_symm_apply]
        map_add' := fun p q => by
          apply WithLp.ofLp_injective 2; refine Prod.ext (map_add _ _ _) ?_
          apply WithLp.ofLp_injective 2; ext i; simp [map_add]
        map_smul' := fun c p => by
          apply WithLp.ofLp_injective 2; refine Prod.ext (map_smul _ _ _) ?_
          apply WithLp.ofLp_injective 2; ext i; simp [map_smul]
        norm_map' := fun p => by
          have h1 : ‖WithLp.toLp 2 (UR p.fst, WithLp.toLp 2 fun i => UR (p.snd (σ i)))‖ ^ 2 = ‖p‖ ^ 2 := by
            rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
            change ‖UR p.fst‖ ^ 2 + ‖(WithLp.toLp 2 fun i => UR (p.snd (σ i)))‖ ^ 2 = _
            rw [UR.norm_map]
            congr 1
            rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
            have hsum : ∑ i : Fin (n + 1), ‖UR (p.snd (σ i))‖ ^ 2 =
                ∑ i : Fin (n + 1), ‖p.snd (σ i)‖ ^ 2 :=
              Finset.sum_congr rfl fun i _ => by rw [UR.norm_map]
            exact hsum.trans (Equiv.sum_comp σ (fun j => ‖p.snd j‖ ^ 2))
          exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h1 }
    have hset : Φ '' {p : DirichletHalfOrder.H1Ambient (n + 1) |
        ∃ φ, DirichletHalfOrder.TestFunction O φ ∧
          (∀ᵐ x ∂volume, p.fst x = φ x) ∧
          (∀ j, ∀ᵐ x ∂volume, p.snd j x = fderiv ℝ φ x (EuclideanSpace.single j 1))} =
        {p : DirichletHalfOrder.H1Ambient (n + 1) |
        ∃ ψ, DirichletHalfOrder.TestFunction (L ⁻¹' O) ψ ∧
          (∀ᵐ x ∂volume, p.fst x = ψ x) ∧
          (∀ i, ∀ᵐ x ∂volume, p.snd i x = fderiv ℝ ψ x (EuclideanSpace.single i 1))} := by
      ext q; constructor
      · rintro ⟨p, ⟨φ, hφ, h1, h2⟩, rfl⟩
        refine ⟨φ ∘ L, ⟨hφ.1.comp L.contDiff,
          hφ.2.1.comp_homeomorph L.toHomeomorph,
          (tsupport_comp_subset_preimage φ L.continuous).trans (Set.preimage_mono hφ.2.2)⟩, ?_, ?_⟩
        · have hae : ∀ᵐ x ∂volume, (UR p.fst) x = p.fst (L x) := compLIE_coeFn ℝ Le hmp p.fst
          filter_upwards [hae, hmp.quasiMeasurePreserving.ae h1] with x hx1 hx2
          exact hx1.trans hx2
        · intro i
          have hae : ∀ᵐ x ∂volume, (UR (p.snd (σ i))) x = p.snd (σ i) (L x) :=
            compLIE_coeFn ℝ Le hmp (p.snd (σ i))
          filter_upwards [hae, hmp.quasiMeasurePreserving.ae (h2 (σ i))] with x hx1 hx2
          change (UR (p.snd (σ i))) x = _
          have hx2' : p.snd (σ i) (L x) = fderiv ℝ φ (L x) (EuclideanSpace.single (σ i) 1) := hx2
          rw [hx1, hx2']
          have hfd : fderiv ℝ (φ ∘ L) x = (fderiv ℝ φ (L x)).comp L.toContinuousLinearMap :=
            ((hφ.1.differentiable (by simp)).differentiableAt.hasFDerivAt.comp x
              L.toContinuousLinearMap.hasFDerivAt).fderiv
          rw [hfd, ContinuousLinearMap.comp_apply]
          change fderiv ℝ φ (L x) (EuclideanSpace.single (σ i) 1) =
            fderiv ℝ φ (L x) (L (EuclideanSpace.single i 1))
          rw [shiftLastLIE_single]
      · rintro ⟨ψ, hψ, h1, h2⟩
        let φ := ψ ∘ L.symm
        have hφ_test : DirichletHalfOrder.TestFunction O φ :=
          ⟨hψ.1.comp L.symm.contDiff, hψ.2.1.comp_homeomorph L.symm.toHomeomorph, fun y hy => by
            have hmem : L.symm y ∈ tsupport ψ := tsupport_comp_subset_preimage ψ L.symm.continuous hy
            simpa [L.apply_symm_apply] using hψ.2.2 hmem⟩
        refine ⟨Φ.symm q, ⟨φ, hφ_test, ?_, ?_⟩, Φ.apply_symm_apply q⟩
        · have hae : ∀ᵐ y ∂volume, (UR.symm q.fst) y = q.fst (L.symm y) :=
            compLIE_symm_coeFn ℝ Le hmp q.fst
          filter_upwards [hae, hmp.symm.quasiMeasurePreserving.ae h1] with y hy1 hy2
          exact hy1.trans hy2
        · intro j
          have hae : ∀ᵐ y ∂volume, (UR.symm (q.snd (σ.symm j))) y = q.snd (σ.symm j) (L.symm y) :=
            compLIE_symm_coeFn ℝ Le hmp (q.snd (σ.symm j))
          filter_upwards [hae, hmp.symm.quasiMeasurePreserving.ae (h2 (σ.symm j))] with y hy1 hy2
          change (UR.symm (q.snd (σ.symm j))) y = _
          have hy2' : q.snd (σ.symm j) (L.symm y) = fderiv ℝ ψ (L.symm y) (EuclideanSpace.single (σ.symm j) 1) := hy2
          rw [hy1, hy2']
          have hfd : fderiv ℝ φ y = (fderiv ℝ ψ (L.symm y)).comp L.symm.toContinuousLinearMap :=
            ((hψ.1.differentiable (by simp)).differentiableAt.hasFDerivAt.comp y
              L.symm.toContinuousLinearMap.hasFDerivAt).fderiv
          rw [hfd, ContinuousLinearMap.comp_apply]
          congr 1
          apply L.injective
          change L (EuclideanSpace.single (σ.symm j) 1) = L (L.symm (EuclideanSpace.single j 1))
          rw [shiftLastLIE_single, σ.apply_symm_apply, L.apply_symm_apply]
    intro u g
    have hcl := Φ.toHomeomorph.image_closure {p : DirichletHalfOrder.H1Ambient (n + 1) |
      ∃ φ, DirichletHalfOrder.TestFunction O φ ∧
        (∀ᵐ x ∂volume, p.fst x = φ x) ∧
        (∀ j, ∀ᵐ x ∂volume, p.snd j x = fderiv ℝ φ x (EuclideanSpace.single j 1))}
    change Φ '' closure _ = closure (Φ '' _) at hcl
    rw [hset] at hcl
    change Φ (WithLp.toLp 2 (u, WithLp.toLp 2 g)) ∈ closure _ ↔ _
    rw [← hcl, Φ.injective.mem_set_image]
    rfl
  have henergy : ∀ u : DirichletHalfOrder.L2 O,
      DirichletHalfOrder.dirichletEnergy (L ⁻¹' O) (U u) =
      DirichletHalfOrder.dirichletEnergy O u := by
    intro u
    unfold DirichletHalfOrder.dirichletEnergy
    let ePair : (DirichletHalfOrder.L2R (n + 1) × (Fin (n + 1) → DirichletHalfOrder.L2R (n + 1))) ≃
        (DirichletHalfOrder.L2R (n + 1) × (Fin (n + 1) → DirichletHalfOrder.L2R (n + 1))) :=
      { toFun := fun p => (UR p.1, fun i => UR (p.2 (σ i)))
        invFun := fun p => (UR.symm p.1, fun j => UR.symm (p.2 (σ.symm j)))
        left_inv := fun p => by ext <;> simp [UR.symm_apply_apply]
        right_inv := fun p => by ext <;> simp [UR.apply_symm_apply] }
    rw [← ePair.iInf_comp]
    refine iInf_congr fun p => ?_
    have hres_iff : (∀ᵐ x ∂(volume.restrict (L ⁻¹' O)), (UR p.1) x = (U u) x) ↔
        (∀ᵐ y ∂(volume.restrict O), p.1 y = u y) := by
      have h1 : ∀ᵐ x ∂(volume.restrict (L ⁻¹' O)), (UR p.1) x = p.1 (L x) :=
        ae_restrict_of_ae (compLIE_coeFn ℝ Le hmp p.1)
      have h2 : ∀ᵐ x ∂(volume.restrict (L ⁻¹' O)), (U u) x = u (L x) :=
        compLIE_coeFn ℝ Le hmp_res u
      constructor
      · intro h
        have hcomp : ∀ᵐ x ∂(volume.restrict (L ⁻¹' O)), p.1 (Le x) = u (Le x) := by
          filter_upwards [h1, h2, h] with x hx1 hx2 hx; exact hx1.symm.trans (hx.trans hx2)
        have hback := (hmp_res.symm Le).quasiMeasurePreserving.ae hcomp
        filter_upwards [hback] with y hy
        simpa only [Le.apply_symm_apply] using hy
      · intro h
        filter_upwards [h1, h2, hmp_res.quasiMeasurePreserving.ae h] with x hx1 hx2 hx
        exact hx1.trans (hx.trans hx2.symm)
    have hsum : ∑ i : Fin (n + 1), (‖UR (p.2 (σ i))‖₊ : ENNReal) ^ 2 =
        ∑ j : Fin (n + 1), (‖p.2 j‖₊ : ENNReal) ^ 2 := by
      calc ∑ i : Fin (n + 1), (‖UR (p.2 (σ i))‖₊ : ENNReal) ^ 2
          = ∑ i : Fin (n + 1), (‖p.2 (σ i)‖₊ : ENNReal) ^ 2 :=
            Finset.sum_congr rfl fun i _ => by rw [show ‖UR (p.2 (σ i))‖₊ = ‖p.2 (σ i)‖₊ from by
              ext; exact UR.norm_map _]
        _ = ∑ j : Fin (n + 1), (‖p.2 j‖₊ : ENNReal) ^ 2 :=
            Equiv.sum_comp σ (fun j => (‖p.2 j‖₊ : ENNReal) ^ 2)
    dsimp only [ePair, Equiv.coe_fn_mk]
    rw [iInf_congr fun _ => iInf_congr fun _ => hsum]
    simp only [hH10_iff, hres_iff]
  have hray : ∀ u : DirichletHalfOrder.L2 O,
      DirichletHalfOrder.rayleigh (L ⁻¹' O) (U u) = DirichletHalfOrder.rayleigh O u := fun u => by
    unfold DirichletHalfOrder.rayleigh
    rw [henergy u, show ‖U u‖₊ = ‖u‖₊ from by ext; exact U.norm_map u]
  unfold DirichletHalfOrder.dirichletEigenvalue
  let eW : Submodule ℝ (DirichletHalfOrder.L2 O) ≃ Submodule ℝ (DirichletHalfOrder.L2 (L ⁻¹' O)) :=
    (Submodule.orderIsoMapComap U.toLinearEquiv).toEquiv
  rw [← eW.iInf_comp]
  refine iInf_congr fun W => ?_
  have hdim : Module.finrank ℝ (W.map U.toLinearEquiv.toLinearMap) = Module.finrank ℝ W :=
    LinearEquiv.finrank_map_eq U.toLinearEquiv W
  change ⨅ (_ : Module.finrank ℝ (W.map U.toLinearEquiv.toLinearMap) = k), _ = _
  rw [hdim]
  refine iInf_congr fun _ => ?_
  rw [← U.toEquiv.iSup_comp]
  refine iSup_congr fun u => ?_
  have hmem : U u ∈ W.map U.toLinearEquiv.toLinearMap ↔ u ∈ W := by
    constructor
    · rintro ⟨v, hv, heq⟩; have : v = u := U.injective heq; rwa [← this]
    · intro hu; exact ⟨u, hu, rfl⟩
  have hne : U u ≠ 0 ↔ u ≠ 0 := not_congr (map_eq_zero_iff U U.injective)
  change ⨆ (_ : U u ∈ W.map U.toLinearEquiv.toLinearMap), ⨆ (_ : U u ≠ 0), _ =
    ⨆ (_ : u ∈ W), ⨆ (_ : u ≠ 0), _
  simp only [hmem, hne]
  exact iSup_congr fun _ => iSup_congr fun _ => hray u

/-- Pullback of Neumann eigenvalues along `shiftLastLIE`. -/
theorem neumannEigenvalue_preimage_shiftLast (n : ℕ)
    (O : Set (EuclideanSpace ℝ (Fin (n + 1)))) (j : ℕ) :
    NeumannHalfOrder.neumannEigenvalue ((shiftLastLIE n) ⁻¹' O) j =
      NeumannHalfOrder.neumannEigenvalue O j := by
  let L := shiftLastLIE n
  let Le := L.toHomeomorph.toMeasurableEquiv
  let σ := shiftLastEquiv n
  have hmp : MeasurePreserving Le volume volume := L.measurePreserving
  have hmp_res : MeasurePreserving Le (volume.restrict (L ⁻¹' O)) (volume.restrict O) :=
    hmp.restrict_preimage_emb Le.measurableEmbedding O
  let U : NeumannHalfOrder.L2 O ≃ₗᵢ[ℂ] NeumannHalfOrder.L2 (L ⁻¹' O) :=
    compLIE ℂ Le hmp_res
  have hwg_iff : ∀ (u : NeumannHalfOrder.L2 O) (g : Fin (n + 1) → NeumannHalfOrder.L2 O),
      NeumannHalfOrder.IsWeakGradient (L ⁻¹' O) (U u) (fun i => U (g (σ i))) ↔
      NeumannHalfOrder.IsWeakGradient O u g := by
    intro u g
    constructor
    · intro h φ hφ r
      let i := σ.symm r
      let ψ := φ ∘ L
      have hψ : NeumannHalfOrder.TestFunction (L ⁻¹' O) ψ :=
        ⟨hφ.1.comp L.contDiff, hφ.2.1.comp_homeomorph L.toHomeomorph,
          (tsupport_comp_subset_preimage φ L.continuous).trans (Set.preimage_mono hφ.2.2)⟩
      have hi := h ψ hψ i
      have hfd : ∀ x, fderiv ℝ ψ x (EuclideanSpace.single i 1) =
          fderiv ℝ φ (L x) (EuclideanSpace.single r 1) := fun x => by
        have h1 : fderiv ℝ (φ ∘ L) x = (fderiv ℝ φ (L x)).comp L.toContinuousLinearMap :=
          ((hφ.1.differentiable (by simp)).differentiableAt.hasFDerivAt.comp x
            L.toContinuousLinearMap.hasFDerivAt).fderiv
        rw [h1, ContinuousLinearMap.comp_apply]
        change fderiv ℝ φ (L x) (L (EuclideanSpace.single i 1)) = _
        rw [shiftLastLIE_single, show σ i = r from σ.apply_symm_apply r]
      have hL : ∫ x in L ⁻¹' O, (U u) x * fderiv ℝ ψ x (EuclideanSpace.single i 1) =
          ∫ y in O, u y * fderiv ℝ φ y (EuclideanSpace.single r 1) := by
        have hae : (fun x => (U u) x * fderiv ℝ ψ x (EuclideanSpace.single i 1)) =ᵐ[volume.restrict (L ⁻¹' O)]
            fun x => u (L x) * fderiv ℝ φ (L x) (EuclideanSpace.single r 1) :=
          (compLIE_coeFn ℂ Le hmp_res u).mono fun x hx => by dsimp only; rw [hx, hfd x]; rfl
        rw [integral_congr_ae hae]
        exact hmp_res.integral_comp L.toHomeomorph.measurableEmbedding
          (fun y => u y * fderiv ℝ φ y (EuclideanSpace.single r 1))
      have hR : ∫ x in L ⁻¹' O, (U (g (σ i))) x * ψ x = ∫ y in O, g r y * φ y := by
        have hae : (fun x => (U (g (σ i))) x * ψ x) =ᵐ[volume.restrict (L ⁻¹' O)]
            fun x => g r (L x) * φ (L x) :=
          (compLIE_coeFn ℂ Le hmp_res (g (σ i))).mono fun x hx => by
            dsimp only; rw [hx, show σ i = r from σ.apply_symm_apply r]; rfl
        rw [integral_congr_ae hae]
        exact hmp_res.integral_comp L.toHomeomorph.measurableEmbedding (fun y => g r y * φ y)
      rw [hL, hR] at hi; exact hi
    · intro h ψ hψ i
      let φ := ψ ∘ L.symm
      have hφ : NeumannHalfOrder.TestFunction O φ :=
        ⟨hψ.1.comp L.symm.contDiff, hψ.2.1.comp_homeomorph L.symm.toHomeomorph, fun y hy => by
          have hmem : L.symm y ∈ tsupport ψ := tsupport_comp_subset_preimage ψ L.symm.continuous hy
          simpa [L.apply_symm_apply] using hψ.2.2 hmem⟩
      have hr := h φ hφ (σ i)
      have hfd : ∀ x, fderiv ℝ φ (L x) (EuclideanSpace.single (σ i) 1) =
          fderiv ℝ ψ x (EuclideanSpace.single i 1) := fun x => by
        have h1 : fderiv ℝ φ (L x) = (fderiv ℝ ψ (L.symm (L x))).comp L.symm.toContinuousLinearMap :=
          ((hψ.1.differentiable (by simp)).differentiableAt.hasFDerivAt.comp (L x)
            L.symm.toContinuousLinearMap.hasFDerivAt).fderiv
        rw [h1, ContinuousLinearMap.comp_apply, L.symm_apply_apply]
        congr 1; apply L.injective
        change L (L.symm (EuclideanSpace.single (σ i) 1)) = L (EuclideanSpace.single i 1)
        rw [L.apply_symm_apply, shiftLastLIE_single]
      have hL : ∫ x in L ⁻¹' O, (U u) x * fderiv ℝ ψ x (EuclideanSpace.single i 1) =
          ∫ y in O, u y * fderiv ℝ φ y (EuclideanSpace.single (σ i) 1) := by
        have hae : (fun x => (U u) x * fderiv ℝ ψ x (EuclideanSpace.single i 1)) =ᵐ[volume.restrict (L ⁻¹' O)]
            fun x => u (L x) * fderiv ℝ φ (L x) (EuclideanSpace.single (σ i) 1) :=
          (compLIE_coeFn ℂ Le hmp_res u).mono fun x hx => by dsimp only; rw [hx, hfd x]; rfl
        rw [integral_congr_ae hae]
        exact hmp_res.integral_comp L.toHomeomorph.measurableEmbedding
          (fun y => u y * fderiv ℝ φ y (EuclideanSpace.single (σ i) 1))
      have hR : ∫ x in L ⁻¹' O, (U (g (σ i))) x * ψ x = ∫ y in O, g (σ i) y * φ y := by
        have hae : (fun x => (U (g (σ i))) x * ψ x) =ᵐ[volume.restrict (L ⁻¹' O)]
            fun x => g (σ i) (L x) * φ (L x) :=
          (compLIE_coeFn ℂ Le hmp_res (g (σ i))).mono fun x hx => by
            dsimp only; rw [hx]; change _ = _ * ψ (L.symm (L x)); rw [L.symm_apply_apply]; rfl
        rw [integral_congr_ae hae]
        exact hmp_res.integral_comp L.toHomeomorph.measurableEmbedding (fun y => g (σ i) y * φ y)
      rw [hL, hR]; exact hr
  have henergy : ∀ u : NeumannHalfOrder.L2 O,
      NeumannHalfOrder.neumannEnergy (L ⁻¹' O) (U u) =
      NeumannHalfOrder.neumannEnergy O u := fun u => by
    unfold NeumannHalfOrder.neumannEnergy
    let eG : (Fin (n + 1) → NeumannHalfOrder.L2 O) ≃ (Fin (n + 1) → NeumannHalfOrder.L2 (L ⁻¹' O)) :=
      { toFun := fun g i => U (g (σ i))
        invFun := fun g r => U.symm (g (σ.symm r))
        left_inv := fun g => by ext r; simp [U.symm_apply_apply]
        right_inv := fun g => by ext i; simp [U.apply_symm_apply] }
    rw [← eG.iInf_comp]
    refine iInf_congr fun g => ?_
    have hsum : ∑ i : Fin (n + 1), (‖U (g (σ i))‖₊ : ENNReal) ^ 2 =
        ∑ r : Fin (n + 1), (‖g r‖₊ : ENNReal) ^ 2 := by
      calc ∑ i : Fin (n + 1), (‖U (g (σ i))‖₊ : ENNReal) ^ 2
          = ∑ i : Fin (n + 1), (‖g (σ i)‖₊ : ENNReal) ^ 2 :=
            Finset.sum_congr rfl fun i _ => by rw [show ‖U (g (σ i))‖₊ = ‖g (σ i)‖₊ from by
              ext; exact U.norm_map _]
        _ = ∑ r : Fin (n + 1), (‖g r‖₊ : ENNReal) ^ 2 :=
            Equiv.sum_comp σ (fun r => (‖g r‖₊ : ENNReal) ^ 2)
    simp only [eG, Equiv.coe_fn_mk, hwg_iff, hsum]
  have hray : ∀ u : NeumannHalfOrder.L2 O,
      NeumannHalfOrder.rayleigh (L ⁻¹' O) (U u) = NeumannHalfOrder.rayleigh O u := fun u => by
    unfold NeumannHalfOrder.rayleigh
    rw [henergy u, show ‖U u‖₊ = ‖u‖₊ from by ext; exact U.norm_map u]
  unfold NeumannHalfOrder.neumannEigenvalue
  let eW : Submodule ℂ (NeumannHalfOrder.L2 O) ≃ Submodule ℂ (NeumannHalfOrder.L2 (L ⁻¹' O)) :=
    (Submodule.orderIsoMapComap U.toLinearEquiv).toEquiv
  rw [← eW.iInf_comp]
  refine iInf_congr fun W => ?_
  have hdim : Module.finrank ℂ (W.map U.toLinearEquiv.toLinearMap) = Module.finrank ℂ W :=
    LinearEquiv.finrank_map_eq U.toLinearEquiv W
  change ⨅ (_ : Module.finrank ℂ (W.map U.toLinearEquiv.toLinearMap) = j + 1), _ = _
  rw [hdim]
  refine iInf_congr fun _ => ?_
  rw [← U.toEquiv.iSup_comp]
  refine iSup_congr fun u => ?_
  have hmem : U u ∈ W.map U.toLinearEquiv.toLinearMap ↔ u ∈ W := by
    constructor
    · rintro ⟨v, hv, heq⟩; have : v = u := U.injective heq; rwa [← this]
    · intro hu; exact ⟨u, hu, rfl⟩
  have hne : U u ≠ 0 ↔ u ≠ 0 := not_congr (map_eq_zero_iff U U.injective)
  change ⨆ (_ : U u ∈ W.map U.toLinearEquiv.toLinearMap), ⨆ (_ : U u ≠ 0), _ =
    ⨆ (_ : u ∈ W), ⨆ (_ : u ≠ 0), _
  simp only [hmem, hne]
  exact iSup_congr fun _ => iSup_congr fun _ => hray u

theorem dirichletEigenvalue_leftCylinder_eq (n : ℕ) (a : ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (k : ℕ) :
    DirichletHalfOrder.dirichletEigenvalue (leftCylinder n a Ω) k =
      DirichletHalfOrder.dirichletEigenvalue (DirichletHalfOrder.cylinderWithBase n Ω 0 a) k := by
  rw [← shiftLastLIE_preimage_cylinder]
  exact dirichletEigenvalue_preimage_shiftLast n _ k

theorem neumannEigenvalue_leftCylinder_eq (n : ℕ) (a : ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (j : ℕ) :
    NeumannHalfOrder.neumannEigenvalue (leftCylinder n a Ω) j =
      NeumannHalfOrder.neumannEigenvalue (NeumannHalfOrder.cylinder n Ω a) j := by
  rw [← shiftLastLIE_preimage_neumannCylinder]
  exact neumannEigenvalue_preimage_shiftLast n _ j

end PolyaCylinders
