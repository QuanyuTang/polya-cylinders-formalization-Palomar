module

public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.UniformSpace.HeineCantor
public import DirichletHalfOrder.EquivParityZero
public import DirichletHalfOrder.PathCost

/-!
# Equivariant zero-existence theorem (`lem:zero`)

Proves `equivariant_zero_exists`:
If `F : Matrix (Fin N) (Fin N) ℝ → Matrix (Fin N) (Fin N) ℝ` (`N ≥ 1`) is continuous on lower
triangular matrices `L_tr`, takes symmetric values, is equivariant under row sign changes
`F(J B) = J F(B) J`, has `F(B)_{ii} > 0` whenever row `i` of `B` vanishes, and has
`tr F(B) < 0` for large `‖B‖_F`, then `F` has a zero `B ∈ L_tr`.

Proof outline:
* `N = 1`: direct 1D intermediate value theorem on `x ↦ F (diagonal ![x]) 0 0`.
* `N ≥ 2`: mod-2 continuation on the `𝒢`-symmetric Freudenthal triangulation `OrthSimplex`
  of `[-R, R]^p × [0, 1]`, connecting a shifted `𝒢`-equivariant Cholesky map `F0` at `t = 0`
  (with a unique `𝒢`-orbit of zeros `{J (D + E)}` lying strictly in the interior of a single
  bottom facet `f_0`) to `F` at `t = 1`.
-/

@[expose] public section

open Set Filter
open scoped Matrix BigOperators Topology

namespace DirichletHalfOrder

/-! ### 1. Exact geometry helpers for `OrthSimplex` -/

/-- Canonical simplex selector: `q` is canonical iff `signOfVert (orthVert q 0) = fun _ => true`. -/
def IsCanonSimplex {N n : ℕ} (q : OrthSimplex (lowDim N) n) : Prop :=
  signOfVert (orthVert q 0) = fun _ => true

noncomputable instance {N n : ℕ} (q : OrthSimplex (lowDim N) n) :
    Decidable (IsCanonSimplex q) := by
  classical infer_instance

/-- Action of `s : Fin N → Bool` on `OrthSimplex (lowDim N) n`. -/
noncomputable def actOrthSimplex {N n : ℕ} (s : Fin N → Bool) (q : OrthSimplex (lowDim N) n) :
    OrthSimplex (lowDim N) n :=
  (reflOrth (signCoord s) q.1, q.2)

theorem actOrthSimplex_mul {N n : ℕ} (s t : Fin N → Bool) (q : OrthSimplex (lowDim N) n) :
    actOrthSimplex s (actOrthSimplex t q) =
      actOrthSimplex (fun i => s i == t i) q := by
  apply Prod.ext
  · ext α; unfold actOrthSimplex reflOrth signCoord
    dsimp only
    change (if s (lowRow α) = true then
        if t (lowRow α) = true then q.1 α else !q.1 α
      else !if t (lowRow α) = true then q.1 α else !q.1 α) =
      if (s (lowRow α) == t (lowRow α)) = true then q.1 α else !q.1 α
    cases s (lowRow α) <;> cases t (lowRow α) <;> cases q.1 α <;> rfl
  · rfl

theorem actOrthSimplex_true {N n : ℕ} (q : OrthSimplex (lowDim N) n) :
    actOrthSimplex (fun _ => true) q = q := by
  apply Prod.ext
  · ext α; simp [actOrthSimplex, reflOrth, signCoord]
  · rfl

theorem actOrthSimplex_self {N n : ℕ} (s : Fin N → Bool) (q : OrthSimplex (lowDim N) n) :
    actOrthSimplex s (actOrthSimplex s q) = q := by
  rw [actOrthSimplex_mul]
  have hid : (fun i => s i == s i) = fun _ => true := funext fun i => by cases s i <;> rfl
  rw [hid, actOrthSimplex_true]

theorem orthVert_actOrthSimplex {N n : ℕ} (s : Fin N → Bool) (q : OrthSimplex (lowDim N) n)
    (k : Fin (lowDim N + 2)) :
    orthVert (actOrthSimplex s q) k = reflectGrid (signCoord s) (orthVert q k) :=
  orthVert_equiv (signCoord s) q k

theorem orthPair_actOrthSimplex {N n : ℕ} (s : Fin N → Bool) (q : OrthSimplex (lowDim N) n)
    (k : Fin (lowDim N + 2)) (_h : ¬IsOrthBdry q k) :
    orthPair (actOrthSimplex s q) k =
      (actOrthSimplex s (orthPair q k).1, (orthPair q k).2) :=
  orthPair_equiv (signCoord s) q k

theorem isOrthBdry_actOrthSimplex {N n : ℕ} (s : Fin N → Bool) (q : OrthSimplex (lowDim N) n)
    (k : Fin (lowDim N + 2)) :
    IsOrthBdry (actOrthSimplex s q) k ↔ IsOrthBdry q k := by
  unfold IsOrthBdry actOrthSimplex; rfl

theorem isCanonSimplex_act_signOfVert {N n : ℕ} (q : OrthSimplex (lowDim N) n)
    (hv : AllRowsNonzero (orthVert q 0)) :
    IsCanonSimplex (actOrthSimplex (signOfVert (orthVert q 0)) q) := by
  unfold IsCanonSimplex
  rw [orthVert_actOrthSimplex, signOfVert_reflectGrid _ hv]
  ext i; cases signOfVert (orthVert q 0) i <;> rfl

theorem eq_true_of_isCanonSimplex_act {N n : ℕ} (s : Fin N → Bool)
    (q : OrthSimplex (lowDim N) n) (hv : AllRowsNonzero (orthVert q 0))
    (h1 : IsCanonSimplex q) (h2 : IsCanonSimplex (actOrthSimplex s q)) :
    s = fun _ => true := by
  unfold IsCanonSimplex at h1 h2
  rw [orthVert_actOrthSimplex, signOfVert_reflectGrid s hv, h1] at h2
  ext i; have hi := congrFun h2 i
  cases hs : s i <;> simp_all

/-! ### 2. Lower-triangular Frobenius norm and `L_D` inverse -/

theorem unpackLow_zero {N : ℕ} : unpackLow (0 : Fin (lowDim N) → ℝ) = 0 := by
  ext i j; unfold unpackLow; simp only [Matrix.of_apply, Matrix.zero_apply]; split_ifs <;> rfl

theorem unpackLow_add {N : ℕ} (x y : Fin (lowDim N) → ℝ) :
    unpackLow (x + y) = unpackLow x + unpackLow y := by
  ext i j; unfold unpackLow; simp only [Matrix.of_apply, Matrix.add_apply]; split_ifs <;> simp

theorem unpackLow_sub {N : ℕ} (x y : Fin (lowDim N) → ℝ) :
    unpackLow (x - y) = unpackLow x - unpackLow y := by
  ext i j; unfold unpackLow; simp only [Matrix.of_apply, Matrix.sub_apply]; split_ifs <;> simp

theorem unpackLow_smul {N : ℕ} (c : ℝ) (x : Fin (lowDim N) → ℝ) :
    unpackLow (c • x) = c • unpackLow x := by
  ext i j; unfold unpackLow; simp only [Matrix.of_apply, Matrix.smul_apply]; split_ifs <;> simp

theorem frobNorm_unpackLow_eq {N : ℕ} (x : Fin (lowDim N) → ℝ) :
    frobNorm (unpackLow x) = euclNorm x :=
  frobNorm_unpackLow x

theorem packSym_actSymLow {N : ℕ} (s : Fin N → Bool) (x : Fin (lowDim N) → ℝ) :
    unpackLow (actSymLow s x) = signDiag s * unpackLow x * signDiag s := by
  ext i j; unfold unpackLow actSymLow signDiag
  simp only [Matrix.of_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases hji : j ≤ i
  · rw [dite_eq_left hji, dite_eq_left hji]
    have hr : lowRow ((lowIdxEquiv N).symm ⟨(i, j), hji⟩) = i := by unfold lowRow; simp
    have hc : lowCol ((lowIdxEquiv N).symm ⟨(i, j), hji⟩) = j := by unfold lowCol; simp
    rw [hr, hc]; unfold boolSign
    cases s i <;> cases s j <;> ring
  · rw [dite_eq_right hji, dite_eq_right hji]; ring

/-- Pack a symmetric matrix `S` into its lower-triangular coordinate vector. -/
noncomputable def packSym {N : ℕ} (S : Matrix (Fin N) (Fin N) ℝ) : Fin (lowDim N) → ℝ :=
  fun α => S (lowRow α) (lowCol α)

theorem packSym_eq_zero_iff {N : ℕ} {S : Matrix (Fin N) (Fin N) ℝ} (hS : S.IsSymm) :
    packSym S = 0 ↔ S = 0 := by
  constructor
  · intro h; ext i j
    by_cases hji : j ≤ i
    · set α := (lowIdxEquiv N).symm ⟨(i, j), hji⟩
      have hα := congrFun h α
      unfold packSym lowRow lowCol at hα; simpa [α] using hα
    · push Not at hji
      rw [show S i j = S j i from (congrFun (congrFun hS.eq i) j).symm]
      set α := (lowIdxEquiv N).symm ⟨(j, i), hji.le⟩
      have hα := congrFun h α
      unfold packSym lowRow lowCol at hα; simpa [α] using hα
  · intro h; subst h; ext α; rfl

theorem packSym_equiv {N : ℕ} (s : Fin N → Bool) (S : Matrix (Fin N) (Fin N) ℝ) :
    packSym (signDiag s * S * signDiag s) = actSymLow s (packSym S) := by
  ext α; unfold packSym actSymLow signDiag
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal]
  unfold boolSign; cases s (lowRow α) <;> cases s (lowCol α) <;> ring

private lemma euclNorm_sub_comm' {p : ℕ} (u v : Fin p → ℝ) :
    euclNorm (u - v) = euclNorm (v - u) := by
  have h : u - v = (-1 : ℝ) • (v - u) := by ext α; simp
  rw [h, euclNorm_smul]; simp

private lemma euclNorm_pos_of_ne {p : ℕ} {x : Fin p → ℝ} (hx : x ≠ 0) : 0 < euclNorm x := by
  unfold euclNorm euclNormSq
  refine Real.sqrt_pos.mpr ?_
  have ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by by_contra h; push Not at h; exact hx (funext h)
  exact lt_of_lt_of_le (sq_pos_of_ne_zero hi)
    (Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ i))

private lemma frobNorm_neg' {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) :
    frobNorm (-A) = frobNorm A := by
  unfold frobNorm; congr 1; rw [frobNormSq_eq_sum, frobNormSq_eq_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by simp

private lemma frobNorm_add_le' {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℝ) :
    frobNorm (A + B) ≤ frobNorm A + frobNorm B := by
  have hsq : frobNormSq (A + B) ≤ (frobNorm A + frobNorm B) ^ 2 := by
    have hAB : ∑ i : Fin N, ∑ j : Fin N, A i j * B i j ≤ frobNorm A * frobNorm B := by
      have hcs : (∑ i : Fin N, ∑ j : Fin N, A i j * B i j) ^ 2 ≤
          (∑ i : Fin N, ∑ j : Fin N, A i j ^ 2) * (∑ i : Fin N, ∑ j : Fin N, B i j ^ 2) := by
        simpa [Fintype.sum_prod_type] using
          Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N × Fin N))
            (fun p => A p.1 p.2) (fun p => B p.1 p.2)
      rw [← frobNormSq_eq_sum, ← frobNormSq_eq_sum] at hcs
      have hle := Real.sqrt_le_sqrt hcs
      rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (frobNormSq_nonneg _)] at hle
      exact (le_abs_self _).trans hle
    have hexp : frobNormSq (A + B) = frobNormSq A + frobNormSq B +
        2 * ∑ i : Fin N, ∑ j : Fin N, A i j * B i j := by
      rw [frobNormSq_eq_sum, frobNormSq_eq_sum, frobNormSq_eq_sum]
      simp_rw [Matrix.add_apply, add_sq, Finset.sum_add_distrib, Finset.mul_sum]
      ring
    rw [hexp, add_sq, frobNorm_sq, frobNorm_sq]; linarith
  calc frobNorm (A + B) = Real.sqrt (frobNormSq (A + B)) := rfl
    _ ≤ Real.sqrt ((frobNorm A + frobNorm B) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = frobNorm A + frobNorm B := Real.sqrt_sq (add_nonneg (frobNorm_nonneg _) (frobNorm_nonneg _))

theorem euclNorm_packSym_le {N : ℕ} (S : Matrix (Fin N) (Fin N) ℝ) :
    euclNorm (packSym S) ≤ frobNorm S := by
  unfold euclNorm frobNorm
  refine Real.sqrt_le_sqrt ?_
  rw [← frobNormSq_unpackLow, frobNormSq_eq_sum, frobNormSq_eq_sum]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  unfold unpackLow packSym; simp only [Matrix.of_apply]
  by_cases hji : j ≤ i
  · rw [dite_eq_left hji]
    have hr : lowRow ((lowIdxEquiv N).symm ⟨(i, j), hji⟩) = i := by unfold lowRow; simp
    have hc : lowCol ((lowIdxEquiv N).symm ⟨(i, j), hji⟩) = j := by unfold lowCol; simp
    rw [hr, hc]
  · rw [dite_eq_right hji]; simp [sq_nonneg]

theorem frobNorm_le_sqrt_two_packSym {N : ℕ} {S : Matrix (Fin N) (Fin N) ℝ} (hS : S.IsSymm) :
    frobNorm S ≤ Real.sqrt 2 * euclNorm (packSym S) := by
  have hsq : frobNormSq S ≤ 2 * euclNormSq (packSym S) := by
    rw [← frobNormSq_unpackLow, frobNormSq_eq_sum, frobNormSq_eq_sum]
    have hsplit : ∀ i j : Fin N,
        S i j ^ 2 ≤ unpackLow (packSym S) i j ^ 2 + unpackLow (packSym S) j i ^ 2 := fun i j => by
      by_cases hji : j ≤ i
      · have h1 : unpackLow (packSym S) i j = S i j := by
          unfold unpackLow packSym; simp only [Matrix.of_apply]; rw [dite_eq_left hji]
          have hr : lowRow ((lowIdxEquiv N).symm ⟨(i, j), hji⟩) = i := by unfold lowRow; simp
          have hc : lowCol ((lowIdxEquiv N).symm ⟨(i, j), hji⟩) = j := by unfold lowCol; simp
          rw [hr, hc]
        rw [h1]; linarith [sq_nonneg (unpackLow (packSym S) j i)]
      · push Not at hji
        have h1 : unpackLow (packSym S) j i = S j i := by
          unfold unpackLow packSym; simp only [Matrix.of_apply]; rw [dite_eq_left hji.le]
          have hr : lowRow ((lowIdxEquiv N).symm ⟨(j, i), hji.le⟩) = j := by unfold lowRow; simp
          have hc : lowCol ((lowIdxEquiv N).symm ⟨(j, i), hji.le⟩) = i := by unfold lowCol; simp
          rw [hr, hc]
        have hs : S i j = S j i := (congrFun (congrFun hS.eq i) j).symm
        rw [h1, hs]; linarith [sq_nonneg (unpackLow (packSym S) i j)]
    calc ∑ i : Fin N, ∑ j : Fin N, S i j ^ 2
        ≤ ∑ i : Fin N, ∑ j : Fin N,
            (unpackLow (packSym S) i j ^ 2 + unpackLow (packSym S) j i ^ 2) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hsplit i j
      _ = (∑ i, ∑ j, unpackLow (packSym S) i j ^ 2) +
          (∑ i, ∑ j, unpackLow (packSym S) j i ^ 2) := by
            simp_rw [Finset.sum_add_distrib]
      _ = 2 * ∑ i, ∑ j, unpackLow (packSym S) i j ^ 2 := by
            rw [Finset.sum_comm (f := fun i j => unpackLow (packSym S) j i ^ 2)]; ring
  unfold frobNorm euclNorm
  rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  exact Real.sqrt_le_sqrt hsq

/-- Diagonal linear map `L_D(X) = -(X D + D Xᵀ)` packed in lower-triangular coordinates. -/
noncomputable def diagLinEquiv {N : ℕ} (d : Fin N → ℝ) (hd : ∀ i, 0 < d i) :
    (Fin (lowDim N) → ℝ) ≃ₗ[ℝ] (Fin (lowDim N) → ℝ) where
  toFun x α := -(if lowRow α = lowCol α then 2 * d (lowRow α) else d (lowCol α)) * x α
  invFun y α := -((if lowRow α = lowCol α then 2 * d (lowRow α) else d (lowCol α))⁻¹) * y α
  map_add' x y := by ext α; simp [mul_add]
  map_smul' c x := by ext α; simp; ring
  left_inv x := by
    ext α
    have hpos : 0 < if lowRow α = lowCol α then 2 * d (lowRow α) else d (lowCol α) := by
      split_ifs <;> linarith [hd (lowRow α), hd (lowCol α)]
    field_simp [hpos.ne']
  right_inv y := by
    ext α
    have hpos : 0 < if lowRow α = lowCol α then 2 * d (lowRow α) else d (lowCol α) := by
      split_ifs <;> linarith [hd (lowRow α), hd (lowCol α)]
    field_simp [hpos.ne']

theorem diagLinEquiv_apply {N : ℕ} (d : Fin N → ℝ) (hd : ∀ i, 0 < d i)
    (x : Fin (lowDim N) → ℝ) :
    diagLinEquiv d hd x =
      packSym (-(unpackLow x * Matrix.diagonal d + Matrix.diagonal d * (unpackLow x)ᵀ)) := by
  ext α
  dsimp only [diagLinEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, packSym]
  simp only [Matrix.neg_apply, Matrix.add_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
    Matrix.transpose_apply]
  have hle : lowCol α ≤ lowRow α := ((lowIdxEquiv N) α).2
  have hx1 : unpackLow x (lowRow α) (lowCol α) = x α := by
    unfold unpackLow; simp only [Matrix.of_apply]; rw [dite_eq_left hle]
    have hidx : (lowIdxEquiv N).symm ⟨(lowRow α, lowCol α), hle⟩ = α :=
      (lowIdxEquiv N).symm_apply_apply α
    rw [hidx]
  rw [hx1]
  by_cases heq : lowRow α = lowCol α
  · rw [ite_eq_left heq]; rw [heq] at hx1 ⊢; rw [hx1]; ring
  · have hlt : lowCol α < lowRow α := lt_of_le_of_ne hle (Ne.symm heq)
    have hx2 : unpackLow x (lowCol α) (lowRow α) = 0 := by
      unfold unpackLow; simp only [Matrix.of_apply]; rw [dite_eq_right (not_le.mpr hlt)]
    rw [ite_eq_right heq, hx2]; ring

theorem euclNorm_diagLinEquiv_symm_le {N : ℕ} (d : Fin N → ℝ) (hd : ∀ i, 1 ≤ d i)
    (y : Fin (lowDim N) → ℝ) :
    euclNorm ((diagLinEquiv d (fun i => by linarith [hd i])).symm y) ≤ euclNorm y := by
  unfold euclNorm euclNormSq
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun α _ => ?_)
  change (-((if lowRow α = lowCol α then 2 * d (lowRow α) else d (lowCol α))⁻¹) * y α) ^ 2 ≤ y α ^ 2
  have hge : 1 ≤ if lowRow α = lowCol α then 2 * d (lowRow α) else d (lowCol α) := by
    split_ifs <;> linarith [hd (lowRow α), hd (lowCol α)]
  have hinv : ((if lowRow α = lowCol α then 2 * d (lowRow α) else d (lowCol α))⁻¹) ^ 2 ≤ 1 := by
    have h1 : (if lowRow α = lowCol α then 2 * d (lowRow α) else d (lowCol α))⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ hge
    have h0 : 0 ≤ (if lowRow α = lowCol α then 2 * d (lowRow α) else d (lowCol α))⁻¹ :=
      inv_nonneg.mpr (by linarith)
    nlinarith
  rw [mul_pow, neg_sq]
  exact mul_le_of_le_one_left (sq_nonneg _) hinv

theorem euclNorm_diagLinEquiv_ge {N : ℕ} (d : Fin N → ℝ) (hd : ∀ i, 1 ≤ d i)
    (x : Fin (lowDim N) → ℝ) :
    euclNorm x ≤ euclNorm (diagLinEquiv d (fun i => by linarith [hd i]) x) := by
  have h := euclNorm_diagLinEquiv_symm_le d hd (diagLinEquiv d (fun i => by linarith [hd i]) x)
  rwa [LinearEquiv.symm_apply_apply] at h

/-- Continuous bump `χ(r) = max(0, min(1, 2 - 4 r))`: `1` on `r ≤ 1/4`, `0` on `r ≥ 1/2`. -/
def bumpChi (r : ℝ) : ℝ := max 0 (min 1 (2 - 4 * r))

theorem bumpChi_eq_one {r : ℝ} (hr : r ≤ 1 / 4) : bumpChi r = 1 := by
  unfold bumpChi; rw [min_eq_left (by linarith), max_eq_right zero_le_one]

theorem bumpChi_eq_zero {r : ℝ} (hr : 1 / 2 ≤ r) : bumpChi r = 0 := by
  unfold bumpChi; rw [min_eq_right (by linarith), max_eq_left (by linarith)]

theorem bumpChi_nonneg (r : ℝ) : 0 ≤ bumpChi r := le_max_left _ _
theorem bumpChi_le_one (r : ℝ) : bumpChi r ≤ 1 := max_le zero_le_one (min_le_left _ _)

theorem bumpChi_continuous : Continuous bumpChi := by
  unfold bumpChi; fun_prop

/-! ### 3. Main theorem: `equivariant_zero_exists` (`lem:zero`) -/

set_option maxHeartbeats 8000000 in
/-- **Equivariant zero-existence theorem (`lem:zero`).**
If `F : L_tr → Sym_N` is continuous, `𝒢`-equivariant, satisfies `F(B)_{ii} > 0` whenever row `i`
of `B` is zero, and has `tr F(B) < 0` for large `‖B‖_F`, then `F` has a zero in `L_tr`. -/
theorem equivariant_zero_exists {N : ℕ} (hN : 1 ≤ N)
    (F : Matrix (Fin N) (Fin N) ℝ → Matrix (Fin N) (Fin N) ℝ)
    (hcont : ContinuousOn F {B | IsLowerTri B})
    (hsym : ∀ B, IsLowerTri B → (F B).IsSymm)
    (hequiv : ∀ (s : Fin N → Bool) (B : Matrix (Fin N) (Fin N) ℝ), IsLowerTri B →
      F (signDiag s * B) = signDiag s * F B * signDiag s)
    (hrow : ∀ B, IsLowerTri B → ∀ i : Fin N, (∀ j, B i j = 0) → 0 < F B i i)
    (hcoerc : ∃ R : ℝ, 0 < R ∧ ∀ B, IsLowerTri B → R ≤ frobNormSq B → (F B).trace < 0) :
    ∃ B, IsLowerTri B ∧ F B = 0 := by
  by_contra hno
  push Not at hno
  -- Case `N = 1`: direct 1D Intermediate Value Theorem.
  by_cases hN1 : N = 1
  · subst hN1
    obtain ⟨R, hR_pos, hR⟩ := hcoerc
    let φ (x : ℝ) : ℝ := F (Matrix.diagonal fun _ => x) 0 0
    have htri : ∀ x : ℝ, IsLowerTri (Matrix.diagonal fun _ : Fin 1 => x) :=
      fun _ i j hij => by fin_cases i; fin_cases j; simp at hij
    have hφ_cont : Continuous φ := by
      have hm : Continuous (fun x : ℝ => (Matrix.diagonal fun _ : Fin 1 => x : Matrix (Fin 1) (Fin 1) ℝ)) :=
        continuous_pi fun i => continuous_pi fun j => by
          by_cases h : i = j
          · subst h; have hdiag : (fun x : ℝ => Matrix.diagonal (fun _ : Fin 1 => x) i i) = fun x => x :=
              funext fun x => Matrix.diagonal_apply_eq _ _
            rw [hdiag]; exact continuous_id
          · simp [Matrix.diagonal_apply_ne _ h, continuous_const]
      exact (continuous_apply (0 : Fin 1)).comp
        ((continuous_apply (0 : Fin 1)).comp (hcont.comp_continuous hm htri))
    have hφ_pos : 0 < φ 0 :=
      hrow _ (htri 0) 0 fun j => by fin_cases j; simp
    have hφ_neg : φ (Real.sqrt R) < 0 := by
      have hsq : R ≤ frobNormSq (Matrix.diagonal fun _ : Fin 1 => Real.sqrt R) := by
        rw [frobNormSq_eq_sum]; simp [Real.sq_sqrt hR_pos.le]
      have ht := hR _ (htri _) hsq
      simpa [Matrix.trace, Matrix.diag, φ] using ht
    have hmem : (0 : ℝ) ∈ Set.Icc (φ (Real.sqrt R)) (φ 0) := ⟨hφ_neg.le, hφ_pos.le⟩
    obtain ⟨x, _, hx0⟩ := intermediate_value_Icc' (Real.sqrt_nonneg R) hφ_cont.continuousOn hmem
    have hzero : F (Matrix.diagonal fun _ => x) = 0 := by
      ext i j; fin_cases i; fin_cases j; exact hx0
    exact hno _ (htri x) hzero
  -- Case `N ≥ 2`: mod-2 continuation on `OrthSimplex (lowDim N) n`.
  have hN2 : 2 ≤ N := by omega
  set p := lowDim N with hp_def
  have hp_pos : 1 ≤ p := lowDim_pos hN
  obtain ⟨R0, hR0_pos, hR0⟩ := hcoerc
  -- Integer outer box radius `Rb` so `Rb² > max R0 (4 * N)`.
  let Rb : ℕ := Nat.ceil (Real.sqrt (max R0 (4 * (N : ℝ)))) + 3
  have hRb_ge3 : 3 ≤ Rb := by omega
  have hRb_sq : max R0 (4 * (N : ℝ)) < (Rb : ℝ) ^ 2 := by
    have h1 : Real.sqrt (max R0 (4 * (N : ℝ))) < (Rb : ℝ) := by
      calc Real.sqrt (max R0 (4 * (N : ℝ)))
          ≤ Nat.ceil (Real.sqrt (max R0 (4 * (N : ℝ)))) := Nat.le_ceil _
        _ < (Rb : ℝ) := by push_cast [Rb]; linarith
    have := pow_lt_pow_left₀ h1 (Real.sqrt_nonneg _) (by norm_num : 2 ≠ 0)
    rwa [Real.sq_sqrt (le_max_left _ _ |>.trans' hR0_pos.le)] at this
  have hRb_gt_R0 : R0 < (Rb : ℝ) ^ 2 := lt_of_le_of_lt (le_max_left _ _) hRb_sq
  have hRb_gt_4N : 4 * (N : ℝ) < (Rb : ℝ) ^ 2 := lt_of_le_of_lt (le_max_right _ _) hRb_sq
  have hRb_pos : (0 : ℝ) < (Rb : ℝ) := by positivity
  -- Packed `F` on `Fin p → ℝ`.
  let fP (x : Fin p → ℝ) : Fin p → ℝ := packSym (F (unpackLow x))
  have hfP_cont : Continuous fP := by
    have h1 : Continuous (fun x : Fin p → ℝ => unpackLow x) :=
      continuous_pi fun i => continuous_pi fun j => by
        unfold unpackLow; simp only [Matrix.of_apply]; by_cases hji : j ≤ i
        · simp only [dite_eq_left hji]; exact continuous_apply _
        · simp only [dite_eq_right hji]; exact continuous_const
    have h2 : Continuous (fun x : Fin p → ℝ => F (unpackLow x)) :=
      hcont.comp_continuous h1 fun x => unpackLow_isLowerTri x
    exact continuous_pi fun α => (continuous_apply (lowCol α)).comp
      ((continuous_apply (lowRow α)).comp h2)
  have hfP_equiv : ∀ (s : Fin N → Bool) (x : Fin p → ℝ),
      fP (actLow s x) = actSymLow s (fP x) := fun s x => by
    unfold fP; rw [unpackLow_actLow, hequiv s _ (unpackLow_isLowerTri x), packSym_equiv]
  have hfP_ne : ∀ x : Fin p → ℝ, fP x ≠ 0 := fun x h0 =>
    hno (unpackLow x) (unpackLow_isLowerTri x)
      ((packSym_eq_zero_iff (hsym _ (unpackLow_isLowerTri x))).mp h0)
  have hfP_row : ∀ (x : Fin p → ℝ) (i : Fin N),
      (∀ α : Fin p, lowRow α = i → x α = 0) →
      0 < (F (unpackLow x)) i i := fun x i hz =>
    hrow _ (unpackLow_isLowerTri x) i fun j => by
      unfold unpackLow; simp only [Matrix.of_apply]; by_cases hji : j ≤ i
      · rw [dite_eq_left hji]; exact hz _ (by unfold lowRow; simp)
      · rw [dite_eq_right hji]
  -- Compact domain `K = {x | ∀ α, |x α| ≤ Rb} × [0, 1]`.
  let box : Set (Fin p → ℝ) := {x | ∀ α, |x α| ≤ (Rb : ℝ)}
  have hbox_comp : IsCompact box := by
    have : box = Set.pi Set.univ fun _ : Fin p => Set.Icc (-(Rb : ℝ)) (Rb : ℝ) := by
      ext x; simp [box, abs_le, Pi.le_def, forall_and]
    rw [this]; exact isCompact_univ_pi fun _ => isCompact_Icc
  let D_std : Matrix (Fin N) (Fin N) ℝ := 1
  -- Unshifted homotopy `H0(x, t) = (1 - t) (I - B Bᵀ) + t F(B)`.
  let H0 (x : Fin p → ℝ) (t : ℝ) : Fin p → ℝ :=
    (1 - t) • packSym (1 - unpackLow x * (unpackLow x)ᵀ) + t • fP x
  have hH0_cont : Continuous (fun z : (Fin p → ℝ) × ℝ => H0 z.1 z.2) := by
    have hu : Continuous (fun x : Fin p → ℝ => unpackLow x) :=
      continuous_pi fun i => continuous_pi fun j => by
        unfold unpackLow; simp only [Matrix.of_apply]; by_cases hji : j ≤ i
        · simp only [dite_eq_left hji]; exact continuous_apply _
        · simp only [dite_eq_right hji]; exact continuous_const
    have hmul : Continuous (fun x : Fin p → ℝ => packSym (1 - unpackLow x * (unpackLow x)ᵀ)) :=
      continuous_pi fun α => by
        unfold packSym; simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply]
        have hsum : Continuous (fun x : Fin p → ℝ =>
            ∑ k : Fin N, unpackLow x (lowRow α) k * unpackLow x (lowCol α) k) := by
          classical
          induction (Finset.univ : Finset (Fin N)) using Finset.induction_on with
          | empty => simpa using continuous_const
          | @insert k u hk ih =>
            have hc : Continuous (fun x : Fin p → ℝ =>
                unpackLow x (lowRow α) k * unpackLow x (lowCol α) k) :=
              ((continuous_apply k).comp ((continuous_apply (lowRow α)).comp hu)).mul
                ((continuous_apply k).comp ((continuous_apply (lowCol α)).comp hu))
            exact (hc.add ih).congr fun x => by
              dsimp only [Pi.add_apply]
              exact (Finset.sum_insert (f := fun l =>
                unpackLow x (lowRow α) l * unpackLow x (lowCol α) l) hk).symm
        exact continuous_const.sub hsum
    exact ((continuous_const.sub continuous_snd).smul (hmul.comp continuous_fst)).add
      (continuous_snd.smul (hfP_cont.comp continuous_fst))
  -- Lower bounds on `H0` on: (1) outer boundary `max |x_α| = Rb`, (2) zero-row sets, (3) top `t = 1`.
  have hH0_bdry_ne : ∀ x ∈ box, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (∃ α, |x α| = (Rb : ℝ)) → H0 x t ≠ 0 := by
    rintro x _ t ht ⟨α, hα⟩ h0
    have hnorm : (Rb : ℝ) ^ 2 ≤ frobNormSq (unpackLow x) := by
      rw [frobNormSq_unpackLow, euclNormSq]
      calc (Rb : ℝ) ^ 2 = x α ^ 2 := by rw [← hα, sq_abs]
        _ ≤ ∑ β : Fin p, x β ^ 2 := Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ α)
    have htr1 : (1 - unpackLow x * (unpackLow x)ᵀ).trace < 0 := by
      rw [Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin,
        show (unpackLow x * (unpackLow x)ᵀ).trace = frobNormSq (unpackLow x) by
          rw [frobNormSq_eq_sum]
          simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, sq]]
      linarith
    have htr2 : (F (unpackLow x)).trace < 0 :=
      hR0 _ (unpackLow_isLowerTri x) (le_trans hRb_gt_R0.le hnorm)
    have htr0 : ((1 - t) • (1 - unpackLow x * (unpackLow x)ᵀ) + t • F (unpackLow x)).trace = 0 := by
      have hsym_m : ((1 - t) • (1 - unpackLow x * (unpackLow x)ᵀ) + t • F (unpackLow x)).IsSymm := by
        ext i j; simp only [Matrix.transpose_apply, Matrix.add_apply, Matrix.smul_apply,
          Matrix.sub_apply, Matrix.mul_apply, Matrix.one_apply, eq_comm]
        have hsF := congrFun (congrFun (hsym _ (unpackLow_isLowerTri x)).eq i) j
        simp only [Matrix.transpose_apply] at hsF
        rw [hsF]; congr 2; congr 1; exact Finset.sum_congr rfl fun k _ => mul_comm _ _
      have hp_eq : packSym ((1 - t) • (1 - unpackLow x * (unpackLow x)ᵀ) + t • F (unpackLow x)) =
          H0 x t := by ext β; rfl
      rw [hp_eq] at *
      have hmat0 := (packSym_eq_zero_iff hsym_m).mp (hp_eq.trans h0)
      rw [hmat0, Matrix.trace_zero]
    rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul] at htr0
    have hlt : (1 - t) * (1 - unpackLow x * (unpackLow x)ᵀ).trace + t * (F (unpackLow x)).trace < 0 := by
      by_cases ht0 : t = 0
      · subst ht0; linarith
      · have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
        linarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht.2) htr1.le,
          mul_neg_of_pos_of_neg ht_pos htr2]
    linarith
  have hH0_row_pos : ∀ (i : Fin N) (x : Fin p → ℝ) (t : ℝ),
      t ∈ Set.Icc (0 : ℝ) 1 → (∀ α : Fin p, lowRow α = i → x α = 0) →
      0 < H0 x t ((lowIdxEquiv N).symm ⟨(i, i), le_rfl⟩) := by
    intro i x t ht hz
    set αi : Fin p := (lowIdxEquiv N).symm ⟨(i, i), le_rfl⟩
    have hr : lowRow αi = i := by unfold lowRow αi; simp
    have hc : lowCol αi = i := by unfold lowCol αi; simp
    have h1 : packSym (1 - unpackLow x * (unpackLow x)ᵀ) αi = 1 := by
      unfold packSym; rw [hr, hc]
      simp only [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.mul_apply, Matrix.transpose_apply]
      have h0 : ∑ k : Fin N, unpackLow x i k * unpackLow x i k = 0 :=
        Finset.sum_eq_zero fun k _ => by
          unfold unpackLow; simp only [Matrix.of_apply]; by_cases hki : k ≤ i
          · rw [dite_eq_left hki, hz _ (by unfold lowRow; simp), zero_mul]
          · rw [dite_eq_right hki, zero_mul]
      linarith
    have h2 : 0 < fP x αi := by
      unfold fP packSym; rw [hr, hc]; exact hfP_row x i hz
    change 0 < (1 - t) * packSym (1 - unpackLow x * (unpackLow x)ᵀ) αi + t * fP x αi
    rw [h1, mul_one]
    by_cases ht0 : t = 0
    · subst ht0; norm_num
    · linarith [mul_pos (lt_of_le_of_ne ht.1 (Ne.symm ht0)) h2, sub_nonneg.mpr ht.2]
  -- Extract a single positive gap `δ > 0` for all three bad sets by compactness!
  let badBdry : Set ((Fin p → ℝ) × ℝ) :=
    {z | z.1 ∈ box ∧ z.2 ∈ Set.Icc (0 : ℝ) 1 ∧ ∃ α, |z.1 α| = (Rb : ℝ)}
  let badTop : Set ((Fin p → ℝ) × ℝ) :=
    {z | z.1 ∈ box ∧ z.2 = 1}
  let badRow : Set ((Fin p → ℝ) × ℝ) :=
    {z | z.1 ∈ box ∧ z.2 ∈ Set.Icc (0 : ℝ) 1 ∧ ∃ i : Fin N, ∀ α : Fin p, lowRow α = i → z.1 α = 0}
  have hcomp_prod : IsCompact (box ×ˢ Set.Icc (0 : ℝ) 1) := hbox_comp.prod isCompact_Icc
  have hbad_comp : IsCompact (badBdry ∪ badTop ∪ badRow) := by
    refine hcomp_prod.of_isClosed_subset ?_ ?_
    · refine (IsClosed.union (IsClosed.union ?_ ?_) ?_)
      · have : badBdry = (box ×ˢ Set.Icc (0 : ℝ) 1) ∩
            ⋃ α : Fin p, {z | |z.1 α| = (Rb : ℝ)} := by ext z; simp [badBdry, and_assoc]
        rw [this]
        exact (hbox_comp.isClosed.prod isClosed_Icc).inter
          (isClosed_iUnion_of_finite fun α =>
            isClosed_eq ((continuous_apply α).comp continuous_fst).abs continuous_const)
      · have : badTop = box ×ˢ {(1 : ℝ)} := by ext z; simp [badTop]
        rw [this]; exact hbox_comp.isClosed.prod isClosed_singleton
      · have : badRow = (box ×ˢ Set.Icc (0 : ℝ) 1) ∩
            ⋃ i : Fin N, ⋂ α : Fin p, {z | lowRow α = i → z.1 α = 0} := by
          ext z; simp [badRow, and_assoc]
        rw [this]
        refine (hbox_comp.isClosed.prod isClosed_Icc).inter
          (isClosed_iUnion_of_finite fun i => isClosed_iInter fun α => ?_)
        by_cases hα : lowRow α = i
        · simp [hα]; exact isClosed_eq ((continuous_apply α).comp continuous_fst) continuous_const
        · simpa [hα] using isClosed_univ
    · rintro z ((⟨hb, ht, _⟩ | ⟨hb, ht⟩) | ⟨hb, ht, _⟩)
      · exact ⟨hb, ht⟩
      · exact ⟨hb, by rw [ht]; exact ⟨zero_le_one, le_rfl⟩⟩
      · exact ⟨hb, ht⟩
  have hne_bad : ∀ z ∈ badBdry ∪ badTop ∪ badRow, 0 < euclNorm (H0 z.1 z.2) := by
    rintro z ((⟨hb, ht, hα⟩ | ⟨hb, ht⟩) | ⟨_, ht, i, hzi⟩)
    · exact euclNorm_pos_of_ne (hH0_bdry_ne z.1 hb z.2 ht hα)
    · exact euclNorm_pos_of_ne (by simpa [H0, ht] using hfP_ne z.1)
    · have hp := hH0_row_pos i z.1 z.2 ht hzi
      exact euclNorm_pos_of_ne fun h0 => by rw [h0] at hp; exact lt_irrefl _ hp
  obtain ⟨δ, hδ_pos, hδ⟩ : ∃ δ : ℝ, 0 < δ ∧
      ∀ z ∈ badBdry ∪ badTop ∪ badRow, δ ≤ euclNorm (H0 z.1 z.2) := by
    by_cases hemp : (badBdry ∪ badTop ∪ badRow).Nonempty
    · obtain ⟨z0, hz0, hmin⟩ := hbad_comp.exists_isMinOn hemp
        (by
          have he : Continuous (euclNorm (p := p)) := by unfold euclNorm euclNormSq; fun_prop
          exact (he.comp hH0_cont).continuousOn)
      exact ⟨euclNorm (H0 z0.1 z0.2), hne_bad z0 hz0, fun z hz => hmin hz⟩
    · exact ⟨1, zero_lt_one, fun z hz => absurd ⟨z, hz⟩ hemp⟩
  -- Uniform continuity of `H0` on `box × [0, 1]` (instantiated below with `δ_all`).
  have huc := hcomp_prod.uniformContinuousOn_of_continuous hH0_cont.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  -- Lower bound on `‖I - B Bᵀ‖` outside `⋃_s B(J_s I, 1/8)`.
  let badBot : Set (Fin p → ℝ) :=
    {x ∈ box | ∀ s : Fin N → Bool, (1 / 8 : ℝ) ≤ euclNorm (x - actLow s (packSym (1 : Matrix (Fin N) (Fin N) ℝ)))}
  have hbot_comp : IsCompact badBot := by
    have heq : badBot = box ∩ ⋂ s : Fin N → Bool,
        {x | (1 / 8 : ℝ) ≤ euclNorm (x - actLow s (packSym (1 : Matrix (Fin N) (Fin N) ℝ)))} := by
      ext x; simp [badBot]
    rw [heq]
    exact hbox_comp.of_isClosed_subset
      (hbox_comp.isClosed.inter (isClosed_iInter fun s =>
        isClosed_le continuous_const
          ((by unfold euclNorm euclNormSq; fun_prop : Continuous (euclNorm (p := p))).comp
            (continuous_id.sub continuous_const))))
      fun _ hx => hx.1
  have hbot_ne : ∀ x ∈ badBot, 0 < euclNorm (packSym (1 - unpackLow x * (unpackLow x)ᵀ)) := by
    intro x hx
    refine euclNorm_pos_of_ne fun h0 => ?_
    have hsym_m : (1 - unpackLow x * (unpackLow x)ᵀ).IsSymm := by
      ext i j; simp only [Matrix.transpose_apply, Matrix.sub_apply, Matrix.mul_apply,
        Matrix.one_apply, eq_comm]
      congr 1; exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    have hm0 := (packSym_eq_zero_iff hsym_m).mp h0
    have heq : unpackLow x * 1 * (unpackLow x)ᵀ = (1 : ℝ) • (1 : Matrix (Fin N) (Fin N) ℝ) := by
      rw [Matrix.mul_one, one_smul]; exact (sub_eq_zero.mp hm0).symm
    obtain ⟨s, hs⟩ := lowerTri_cholesky_orbit zero_lt_one
      (fun i j hij => Matrix.one_apply_ne hij.ne) (fun _ => by simp)
      (by simp) (unpackLow_isLowerTri x) heq
    rw [Matrix.mul_one] at hs
    have hx_eq : x = actLow s (packSym (1 : Matrix (Fin N) (Fin N) ℝ)) := by
      have : unpackLow x = unpackLow (actLow s (packSym (1 : Matrix (Fin N) (Fin N) ℝ))) := by
        rw [unpackLow_actLow, hs]
        refine (Matrix.mul_one (signDiag s)).symm.trans (congrArg (signDiag s * ·) ?_)
        ext i j; unfold unpackLow packSym; simp only [Matrix.of_apply]
        by_cases hji : j ≤ i
        · rw [dite_eq_left hji]
          have hr : lowRow ((lowIdxEquiv N).symm ⟨(i, j), hji⟩) = i := by unfold lowRow; simp
          have hc : lowCol ((lowIdxEquiv N).symm ⟨(i, j), hji⟩) = j := by unfold lowCol; simp
          rw [hr, hc]
        · rw [dite_eq_right hji]; exact (Matrix.one_apply_ne (α := ℝ) (by intro h; exact hji h.symm.le))
      ext α; have h := congrFun (congrFun this (lowRow α)) (lowCol α)
      have hle : lowCol α ≤ lowRow α := ((lowIdxEquiv N) α).2
      have hu1 : unpackLow x (lowRow α) (lowCol α) = x α := by
        unfold unpackLow; simp only [Matrix.of_apply]; rw [dite_eq_left hle]
        exact congrArg x ((lowIdxEquiv N).symm_apply_apply α)
      have hu2 : unpackLow (actLow s (packSym (1 : Matrix (Fin N) (Fin N) ℝ))) (lowRow α) (lowCol α) =
          actLow s (packSym (1 : Matrix (Fin N) (Fin N) ℝ)) α := by
        unfold unpackLow; simp only [Matrix.of_apply]; rw [dite_eq_left hle]
        exact congrArg (actLow s (packSym (1 : Matrix (Fin N) (Fin N) ℝ))) ((lowIdxEquiv N).symm_apply_apply α)
      rw [hu1, hu2] at h; exact h
    have hfar := hx.2 s
    rw [hx_eq, sub_self, show euclNorm (0 : Fin p → ℝ) = 0 by simp [euclNorm, euclNormSq]] at hfar
    linarith
  obtain ⟨δ_bot, hδ_bot_pos, hδ_bot⟩ : ∃ δ_bot : ℝ, 0 < δ_bot ∧
      ∀ x ∈ badBot, δ_bot ≤ euclNorm (packSym (1 - unpackLow x * (unpackLow x)ᵀ)) := by
    by_cases hemp : badBot.Nonempty
    · obtain ⟨x0, hx0, hmin⟩ := hbot_comp.exists_isMinOn hemp
        (by
          have hc : Continuous (fun x => H0 x 0) :=
            hH0_cont.comp (continuous_id.prodMk continuous_const)
          simpa [H0] using ((by unfold euclNorm euclNormSq; fun_prop : Continuous (euclNorm (p := p))).comp hc).continuousOn)
      exact ⟨_, hbot_ne x0 hx0, fun x hx => hmin hx⟩
    · exact ⟨1, zero_lt_one, fun x hx => absurd ⟨x, hx⟩ hemp⟩
  -- Pick `m : ℕ` large enough so `h = 1 / m` beats ALL tolerances simultaneously!
  let δ_all := min δ δ_bot
  have hδ_all_pos : 0 < δ_all := lt_min hδ_pos hδ_bot_pos
  obtain ⟨η_uc, hη_uc_pos, hη_uc⟩ := huc (δ_all / (16 * Real.sqrt p)) (by positivity)
  have huc_m : ∃ m : ℕ, 64 * p ^ 2 ≤ m ∧
      (1 : ℝ) / (m : ℝ) < η_uc / 2 ∧
      (1 : ℝ) / (m : ℝ) < δ_all / (32 * (p : ℝ) ^ 2 + 32) ∧
      (p : ℝ) * ((1 : ℝ) / (m : ℝ)) < δ_all / 16 := by
    obtain ⟨m, hm⟩ := exists_nat_gt (max (64 * (p : ℝ) ^ 2 + 1)
      (max (2 / η_uc) (max ((32 * (p : ℝ) ^ 2 + 32) / δ_all) (16 * (p : ℝ) / δ_all))))
    have hm_pos : (0 : ℝ) < (m : ℝ) := lt_of_lt_of_le (by positivity)
      (le_trans (le_max_left _ _) hm.le)
    refine ⟨m, ?_, ?_, ?_, ?_⟩
    · have : (64 * (p : ℝ) ^ 2) < (m : ℝ) := lt_of_lt_of_le (by linarith only [le_max_left (64 * (p : ℝ) ^ 2 + 1) (max (2 / η_uc) (max ((32 * (p : ℝ) ^ 2 + 32) / δ_all) (16 * (p : ℝ) / δ_all)))]) hm.le
      exact_mod_cast this.le
    · have h1 : 2 / η_uc < (m : ℝ) :=
        lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hm
      rw [div_lt_div_iff₀ hm_pos (by norm_num : (0 : ℝ) < 2)]
      have := (div_lt_iff₀ hη_uc_pos).mp h1; linarith
    · have h1 : (32 * (p : ℝ) ^ 2 + 32) / δ_all < (m : ℝ) :=
        lt_of_le_of_lt ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hm
      rw [div_lt_div_iff₀ hm_pos (by positivity)]
      have := (div_lt_iff₀ hδ_all_pos).mp h1; linarith
    · have h1 : 16 * (p : ℝ) / δ_all < (m : ℝ) :=
        lt_of_le_of_lt ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hm
      rw [mul_one_div, div_lt_div_iff₀ hm_pos (by norm_num : (0 : ℝ) < 16)]
      have := (div_lt_iff₀ hδ_all_pos).mp h1; linarith
  obtain ⟨m, hm_p, hm_uc, hm_δ1, hm_δ2⟩ := huc_m
  have hm_pos : 0 < m := by nlinarith [hp_pos]
  let h : ℝ := 1 / (m : ℝ)
  have hh_pos : 0 < h := by positivity
  let n : ℕ := Rb * m
  have hn_pos : 0 < n := Nat.mul_pos (by omega) hm_pos
  have hnh : (n : ℝ) * h = (Rb : ℝ) := by
    simp only [n, h]; push_cast; field_simp
  -- Construct shifted `D` and `E` so `B0 = D + E` sits at strictly decreasing fractional parts `(p - α) / (2 p)`.
  let frac (α : Fin p) : ℝ := ((p : ℝ) - (α.val : ℝ)) / (2 * (p : ℝ))
  have hfrac_pos : ∀ α, 0 < frac α := fun α => by
    unfold frac; apply div_pos _ (by positivity)
    have : (α.val : ℝ) < (p : ℝ) := by exact_mod_cast α.isLt
    linarith
  have hfrac_lt_half : ∀ α, frac α ≤ 1 / 2 := fun α => by
    unfold frac; rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith [Nat.cast_nonneg (α := ℝ) α.val]
  let d : Fin N → ℝ := fun i => 1 + h * frac ((lowIdxEquiv N).symm ⟨(i, i), le_rfl⟩)
  have hd_ge1 : ∀ i, 1 ≤ d i := fun i => by
    dsimp only [d]; linarith only [mul_nonneg hh_pos.le (hfrac_pos ((lowIdxEquiv N).symm ⟨(i, i), le_rfl⟩)).le]
  have hd_le2 : ∀ i, d i ≤ 1 + h / 2 := fun i => by
    dsimp only [d]; linarith only [mul_le_mul_of_nonneg_left (hfrac_lt_half ((lowIdxEquiv N).symm ⟨(i, i), le_rfl⟩)) hh_pos.le]
  let Dmat : Matrix (Fin N) (Fin N) ℝ := Matrix.diagonal d
  let b0Vec : Fin p → ℝ := fun α =>
    if lowRow α = lowCol α then 1 + h * frac α else h * frac α
  let eVec : Fin p → ℝ := fun α =>
    if lowRow α = lowCol α then 0 else h * frac α
  have hb0_eq : b0Vec = packSym Dmat + eVec := by
    ext α; unfold b0Vec eVec packSym Dmat
    by_cases heq : lowRow α = lowCol α
    · simp only [Pi.add_apply, heq, ↓reduceIte, d, Matrix.diagonal_apply_eq]
      have hidx : (lowIdxEquiv N).symm ⟨(lowCol α, lowCol α), le_rfl⟩ = α := by
        have : (⟨(lowCol α, lowCol α), le_rfl⟩ : {q : Fin N × Fin N // q.2 ≤ q.1}) =
            lowIdxEquiv N α := Subtype.ext (Prod.ext heq.symm rfl)
        rw [this, Equiv.symm_apply_apply]
      rw [hidx]; ring
    · simp only [Pi.add_apply, heq, ↓reduceIte, Matrix.diagonal_apply_ne _ heq, zero_add]
  -- Bound `euclNorm eVec < 1 / 8`.
  have heVec_norm : euclNorm eVec ≤ Real.sqrt p * (h / 2) := by
    have hsq : euclNormSq eVec ≤ (p : ℝ) * (h / 2) ^ 2 := by
      unfold euclNormSq
      calc ∑ α : Fin p, eVec α ^ 2
          ≤ ∑ _α : Fin p, (h / 2) ^ 2 := Finset.sum_le_sum fun α _ => by
            unfold eVec; split_ifs
            · simp [sq_nonneg]
            · have h1 := mul_le_mul_of_nonneg_left (hfrac_lt_half α) hh_pos.le
              have h0 := mul_nonneg hh_pos.le (hfrac_pos α).le
              nlinarith
        _ = (p : ℝ) * (h / 2) ^ 2 := by simp
    unfold euclNorm
    calc Real.sqrt (euclNormSq eVec)
        ≤ Real.sqrt ((p : ℝ) * (h / 2) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = Real.sqrt p * (h / 2) := by
          rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (by linarith)]
  have hph_small : Real.sqrt p * h < 1 / 16 := by
    have h1 : (p : ℝ) * h ≤ 1 / (64 * (p : ℝ)) := by
      simp only [h]; rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have hm_r : (64 * (p : ℝ) ^ 2) ≤ (m : ℝ) := by exact_mod_cast hm_p
      nlinarith only [hm_r]
    have hsqrt_le : Real.sqrt p ≤ (p : ℝ) := by
      have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_pos
      nlinarith [Real.sq_sqrt (Nat.cast_nonneg p), Real.sqrt_nonneg p]
    have h2 : Real.sqrt p * h ≤ (p : ℝ) * h := mul_le_mul_of_nonneg_right hsqrt_le hh_pos.le
    have h3 : 1 / (64 * (p : ℝ)) < 1 / 16 := by
      have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_pos
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  have heVec_lt : euclNorm eVec < 1 / 16 := by linarith
  -- Define shifted `𝒢`-equivariant map `Φ(x) = x - ∑_s χ(‖x - s·d‖) (s·e)`.
  let dVec : Fin p → ℝ := packSym Dmat
  let Emat : Matrix (Fin N) (Fin N) ℝ := unpackLow eVec
  let Phi (x : Fin p → ℝ) : Fin p → ℝ :=
    x - ∑ s : Fin N → Bool, bumpChi (euclNorm (x - actLow s dVec)) • actLow s eVec
  have hdVec_sep : ∀ s t : Fin N → Bool, s ≠ t → 2 ≤ euclNorm (actLow s dVec - actLow t dVec) := by
    intro s t hst
    have ⟨i, hi⟩ : ∃ i : Fin N, s i ≠ t i := by
      by_contra hall; push Not at hall; exact hst (funext hall)
    set αi : Fin p := (lowIdxEquiv N).symm ⟨(i, i), le_rfl⟩
    have hr : lowRow αi = i := by unfold lowRow αi; simp
    have hc : lowCol αi = i := by unfold lowCol αi; simp
    have hval : (actLow s dVec - actLow t dVec) αi =
        (boolSign (s i) - boolSign (t i)) * d i := by
      dsimp only [Pi.sub_apply, actLow, dVec, packSym, Dmat]
      rw [hr, hc, Matrix.diagonal_apply_eq]; ring
    have hdiff : 2 ≤ |boolSign (s i) - boolSign (t i)| := by
      unfold boolSign
      cases hs : s i <;> cases ht : t i
      · exact absurd (hs.trans ht.symm) hi
      · norm_num
      · norm_num
      · exact absurd (hs.trans ht.symm) hi
    have hge : 2 ≤ |(actLow s dVec - actLow t dVec) αi| := by
      have hd1 : 1 ≤ d i := hd_ge1 i
      have hd_pos : 0 < d i := by linarith only [hd1]
      rw [hval, abs_mul, abs_of_pos hd_pos]
      nlinarith only [hdiff, hd1]
    have hle : (actLow s dVec - actLow t dVec) αi ^ 2 ≤ euclNormSq (actLow s dVec - actLow t dVec) :=
      Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ αi)
    unfold euclNorm
    have h2 : (2 : ℝ) ^ 2 ≤ euclNormSq (actLow s dVec - actLow t dVec) := by
      nlinarith only [hge, hle, sq_abs ((actLow s dVec - actLow t dVec) αi)]
    calc (2 : ℝ) = Real.sqrt (2 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt (euclNormSq (actLow s dVec - actLow t dVec)) := Real.sqrt_le_sqrt h2
  have hPhi_eq_near : ∀ s : Fin N → Bool, ∀ x : Fin p → ℝ,
      euclNorm (x - actLow s dVec) ≤ 1 / 4 → Phi x = x - actLow s eVec := by
    intro s x hx
    unfold Phi; congr 1
    rw [Finset.sum_eq_single s]
    · rw [bumpChi_eq_one hx, one_smul]
    · intro t _ hts
      have hfar : 1 / 2 ≤ euclNorm (x - actLow t dVec) := by
        have htri := euclNorm_add_le (actLow s dVec - x) (x - actLow t dVec)
        have hsub : (actLow s dVec - x) + (x - actLow t dVec) = actLow s dVec - actLow t dVec := by abel
        have hneg : euclNorm (actLow s dVec - x) = euclNorm (x - actLow s dVec) := by
          have : actLow s dVec - x = (-1 : ℝ) • (x - actLow s dVec) := by ext α; simp
          rw [this, euclNorm_smul]; simp
        have hsep : 2 ≤ euclNorm (actLow s dVec - actLow t dVec) := hdVec_sep s t hts.symm
        rw [hsub, hneg] at htri
        linarith only [hsep, htri, hx]
      rw [bumpChi_eq_zero hfar, zero_smul]
    · intro hs; exact absurd (Finset.mem_univ s) hs
  have hPhi_eq_far : ∀ x : Fin p → ℝ,
      (∀ s : Fin N → Bool, 1 / 2 ≤ euclNorm (x - actLow s dVec)) → Phi x = x := by
    intro x hx; unfold Phi
    rw [Finset.sum_eq_zero fun s _ => by rw [bumpChi_eq_zero (hx s), zero_smul], sub_zero]
  have hPhi_equiv : ∀ (t : Fin N → Bool) (x : Fin p → ℝ),
      Phi (actLow t x) = actLow t (Phi x) := by
    intro t x
    have hact_add : ∀ u v : Fin p → ℝ, actLow t (u + v) = actLow t u + actLow t v :=
      fun u v => by ext α; simp [actLow, mul_add]
    have hact_sub : ∀ u v : Fin p → ℝ, actLow t (u - v) = actLow t u - actLow t v :=
      fun u v => by ext α; simp [actLow, mul_sub]
    have hact_smul : ∀ (c : ℝ) (u : Fin p → ℝ), actLow t (c • u) = c • actLow t u :=
      fun c u => by ext α; simp [actLow]; ring
    have hact_mul : ∀ s u, actLow t (actLow s u) = actLow (fun i => t i == s i) u :=
      fun s u => by
        ext α; unfold actLow boolSign
        cases ht : t (lowRow α) <;> cases hs : s (lowRow α) <;>
          simp only [ht, hs, beq_iff_eq, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false] <;> ring
    have hact_norm : ∀ u, euclNorm (actLow t u) = euclNorm u := fun u => by
      unfold euclNorm euclNormSq; congr 1
      refine Finset.sum_congr rfl fun α _ => ?_
      dsimp only [actLow, boolSign]; cases t (lowRow α) <;> norm_num
    have hact_sum : ∀ (S : Finset (Fin N → Bool)) (g : (Fin N → Bool) → Fin p → ℝ),
        actLow t (∑ s ∈ S, g s) = ∑ s ∈ S, actLow t (g s) := fun S g => by
      classical
      induction S using Finset.induction_on with
      | empty => ext α; simp [actLow]
      | @insert a u ha ih => rw [Finset.sum_insert ha, hact_add, ih, Finset.sum_insert ha]
    unfold Phi; rw [hact_sub, hact_sum]; congr 1
    let σ : (Fin N → Bool) ≃ (Fin N → Bool) :=
      { toFun := fun s i => t i == s i
        invFun := fun s i => t i == s i
        left_inv := fun s => funext fun i => by dsimp only; cases t i <;> cases s i <;> rfl
        right_inv := fun s => funext fun i => by dsimp only; cases t i <;> cases s i <;> rfl }
    refine (Equiv.sum_comp σ _).symm.trans (Finset.sum_congr rfl fun s _ => ?_)
    change bumpChi (euclNorm (actLow t x - actLow (fun i => t i == s i) dVec)) •
      actLow (fun i => t i == s i) eVec = _
    rw [hact_smul, hact_mul, ← hact_mul s dVec, ← hact_sub, hact_norm]
  -- Define shifted bottom map `F0(x) = D² - Φ(x) Φ(x)ᵀ` and homotopy `H(x, t)`.
  let Dsq : Matrix (Fin N) (Fin N) ℝ := Dmat * Dmat
  let F0 (x : Fin p → ℝ) : Fin p → ℝ :=
    packSym (Dsq - unpackLow (Phi x) * (unpackLow (Phi x))ᵀ)
  let H (x : Fin p → ℝ) (t : ℝ) : Fin p → ℝ := (1 - t) • F0 x + t • fP x
  have hF0_equiv : ∀ (s : Fin N → Bool) (x : Fin p → ℝ),
      F0 (actLow s x) = actSymLow s (F0 x) := by
    intro s x; unfold F0
    rw [hPhi_equiv, unpackLow_actLow, Matrix.transpose_mul, signDiag_transpose]
    have hDsq : Dsq = signDiag s * Dsq * signDiag s := by
      ext i j; unfold Dsq Dmat signDiag
      simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul, Matrix.mul_diagonal]
      by_cases hij : i = j
      · subst hij; simp only [Matrix.diagonal_apply_eq]; split_ifs <;> ring
      · simp [Matrix.diagonal_apply_ne _ hij]
    rw [show Dsq - signDiag s * unpackLow (Phi x) * ((unpackLow (Phi x))ᵀ * signDiag s) =
        signDiag s * (Dsq - unpackLow (Phi x) * (unpackLow (Phi x))ᵀ) * signDiag s by
          rw [Matrix.mul_sub, Matrix.sub_mul, ← hDsq]; simp only [Matrix.mul_assoc],
      packSym_equiv]
  have hH_equiv : ∀ (s : Fin N → Bool) (x : Fin p → ℝ) (t : ℝ),
      H (actLow s x) t = actSymLow s (H x t) := fun s x t => by
    unfold H; rw [hF0_equiv, hfP_equiv]
    ext α; unfold actSymLow; simp; ring
  have hF0_near : ∀ x : Fin p → ℝ, euclNorm (x - dVec) ≤ 1 / 4 →
      F0 x = packSym (Dsq - unpackLow (x - eVec) * (unpackLow (x - eVec))ᵀ) := by
    intro x hx; unfold F0
    rw [hPhi_eq_near (fun _ => true) x (by
      have : actLow (fun _ => true) dVec = dVec := by ext α; simp [actLow, boolSign]
      rwa [this])]
    have : actLow (fun _ => true) eVec = eVec := by ext α; simp [actLow, boolSign]
    rw [this]
  -- Exact bound `‖F0(x) - H0(x, 0)‖ ≤ δ_all / 4` everywhere on `box`!
  have hPhi_diff : ∀ x : Fin p → ℝ, euclNorm (Phi x - x) ≤ euclNorm eVec := fun x => by
    by_cases hnear : ∃ s : Fin N → Bool, euclNorm (x - actLow s dVec) ≤ 1 / 2
    · obtain ⟨s, hs⟩ := hnear
      have heq : Phi x = x - bumpChi (euclNorm (x - actLow s dVec)) • actLow s eVec := by
        unfold Phi; congr 1
        rw [Finset.sum_eq_single s]
        · intro t _ hts
          have hfar : 1 / 2 ≤ euclNorm (x - actLow t dVec) := by
            have htri := euclNorm_add_le (actLow s dVec - x) (x - actLow t dVec)
            have hsub : (actLow s dVec - x) + (x - actLow t dVec) = actLow s dVec - actLow t dVec := by abel
            have hneg : euclNorm (actLow s dVec - x) = euclNorm (x - actLow s dVec) := by
              have : actLow s dVec - x = (-1 : ℝ) • (x - actLow s dVec) := by ext α; simp
              rw [this, euclNorm_smul]; simp
            have hsep : 2 ≤ euclNorm (actLow s dVec - actLow t dVec) := hdVec_sep s t hts.symm
            rw [hsub, hneg] at htri
            linarith only [hsep, htri, hs]
          rw [bumpChi_eq_zero hfar, zero_smul]
        · intro hs'; exact absurd (Finset.mem_univ s) hs'
      rw [heq, show x - bumpChi (euclNorm (x - actLow s dVec)) • actLow s eVec - x =
        (-bumpChi (euclNorm (x - actLow s dVec))) • actLow s eVec by ext α; simp,
        euclNorm_smul, abs_neg, abs_of_nonneg (bumpChi_nonneg _)]
      have hact_n : euclNorm (actLow s eVec) = euclNorm eVec := by
        unfold euclNorm euclNormSq; congr 1
        refine Finset.sum_congr rfl fun α _ => ?_
        dsimp only [actLow, boolSign]; cases s (lowRow α) <;> norm_num
      rw [hact_n]; exact mul_le_of_le_one_left (euclNorm_nonneg _) (bumpChi_le_one _)
    · push Not at hnear
      rw [hPhi_eq_far x (fun s => (hnear s).le), sub_self,
        show euclNorm (0 : Fin p → ℝ) = 0 by simp [euclNorm, euclNormSq]]
      exact euclNorm_nonneg _
  have hF0_close_H0 : ∀ x ∈ box, euclNorm (F0 x - H0 x 0) ≤ δ_all / 8 := by
    intro x hx
    have hH0_0 : H0 x 0 = packSym (1 - unpackLow x * (unpackLow x)ᵀ) := by simp [H0]
    rw [hH0_0]
    have hdiff_eq : F0 x - packSym (1 - unpackLow x * (unpackLow x)ᵀ) =
        packSym ((Dsq - 1) - (unpackLow (Phi x) * (unpackLow (Phi x))ᵀ -
          unpackLow x * (unpackLow x)ᵀ)) := by
      ext α; unfold F0 packSym; simp; ring
    rw [hdiff_eq]
    refine (euclNorm_packSym_le _).trans ?_
    have htri : frobNorm ((Dsq - 1) - (unpackLow (Phi x) * (unpackLow (Phi x))ᵀ -
        unpackLow x * (unpackLow x)ᵀ)) ≤
        frobNorm (Dsq - 1) +
        frobNorm (unpackLow (Phi x) * (unpackLow (Phi x))ᵀ - unpackLow x * (unpackLow x)ᵀ) := by
      have := frobNorm_add_le' (Dsq - 1)
        (-(unpackLow (Phi x) * (unpackLow (Phi x))ᵀ - unpackLow x * (unpackLow x)ᵀ))
      rw [frobNorm_neg'] at this; simpa [sub_eq_add_neg] using this
    have hD_err : frobNorm (Dsq - 1) ≤ Real.sqrt N * (2 * h) := by
      have hh1 : h ≤ 1 / 16 := by
        have hsq1 : (1 : ℝ) ≤ Real.sqrt p := by
          have : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_pos
          simpa using Real.sqrt_le_sqrt this
        nlinarith only [hph_small, hsq1, hh_pos]
      have hsq : frobNormSq (Dsq - 1) ≤ (N : ℝ) * (2 * h) ^ 2 := by
        rw [frobNormSq_eq_sum]
        calc ∑ i : Fin N, ∑ j : Fin N, (Dsq - 1) i j ^ 2
            = ∑ i : Fin N, (d i ^ 2 - 1) ^ 2 := Finset.sum_congr rfl fun i _ => by
              rw [Finset.sum_eq_single i]
              · simp [Dsq, Dmat, Matrix.diagonal_mul_diagonal, sq]
              · intro j _ hji; simp [Dsq, Dmat, Matrix.diagonal_mul_diagonal,
                  Matrix.diagonal_apply_ne _ hji.symm, Matrix.one_apply_ne hji.symm]
              · intro hi; exact absurd (Finset.mem_univ i) hi
          _ ≤ ∑ _i : Fin N, (2 * h) ^ 2 := Finset.sum_le_sum fun i _ => by
              have h1 := hd_ge1 i; have h2 := hd_le2 i
              have hd_err : 0 ≤ d i ^ 2 - 1 := by nlinarith only [h1]
              have hd_ub : d i ^ 2 - 1 ≤ 2 * h := by nlinarith only [h1, h2, hh1, hh_pos]
              nlinarith only [hd_err, hd_ub]
          _ = (N : ℝ) * (2 * h) ^ 2 := by simp
      unfold frobNorm
      calc Real.sqrt (frobNormSq (Dsq - 1))
          ≤ Real.sqrt ((N : ℝ) * (2 * h) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = Real.sqrt N * (2 * h) := by
            rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (by linarith only [hh_pos])]
    have hP_err_le : frobNorm (unpackLow (Phi x) * (unpackLow (Phi x))ᵀ -
        unpackLow x * (unpackLow x)ᵀ) ≤ (4 * Real.sqrt p + 2) * euclNorm eVec := by
      by_cases hnear : ∃ s : Fin N → Bool, euclNorm (x - actLow s dVec) ≤ 1 / 2
      · obtain ⟨s, hs⟩ := hnear
        have hdn : euclNorm (actLow s dVec) ≤ 2 * Real.sqrt N := by
          have hsq : euclNormSq (actLow s dVec) ≤ (N : ℝ) * 4 := by
            unfold euclNormSq
            have : ∑ α : Fin p, (actLow s dVec α) ^ 2 = ∑ i : Fin N, d i ^ 2 := by
              have h1 : ∀ α : Fin p, (actLow s dVec α) ^ 2 = dVec α ^ 2 := fun α => by
                dsimp only [actLow, boolSign]; cases s (lowRow α) <;> norm_num
              simp_rw [h1]; change euclNormSq dVec = _
              rw [← frobNormSq_unpackLow, frobNormSq_eq_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.sum_eq_single i]
              · unfold unpackLow dVec packSym Dmat; simp only [Matrix.of_apply]; rw [dite_eq_left le_rfl]
                have hr : lowRow ((lowIdxEquiv N).symm ⟨(i, i), le_rfl⟩) = i := by unfold lowRow; simp
                have hc : lowCol ((lowIdxEquiv N).symm ⟨(i, i), le_rfl⟩) = i := by unfold lowCol; simp
                rw [hr, hc, Matrix.diagonal_apply_eq]
              · intro j _ hji; unfold unpackLow dVec packSym Dmat; simp only [Matrix.of_apply]
                by_cases hle : j ≤ i
                · rw [dite_eq_left hle]
                  have hr : lowRow ((lowIdxEquiv N).symm ⟨(i, j), hle⟩) = i := by unfold lowRow; simp
                  have hc : lowCol ((lowIdxEquiv N).symm ⟨(i, j), hle⟩) = j := by unfold lowCol; simp
                  rw [hr, hc, Matrix.diagonal_apply_ne _ hji.symm]; simp
                · rw [dite_eq_right hle]; simp
              · intro hi; exact absurd (Finset.mem_univ i) hi
            rw [this]
            calc ∑ i : Fin N, d i ^ 2
                ≤ ∑ _i : Fin N, (4 : ℝ) := Finset.sum_le_sum fun i _ => by
                  have h1 := hd_ge1 i; have h2 := hd_le2 i
                  have hsq1 : (1 : ℝ) ≤ Real.sqrt p := by
                    have : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_pos
                    simpa using Real.sqrt_le_sqrt this
                  have hh1 : h ≤ 1 / 16 := by nlinarith only [hph_small, hsq1, hh_pos]
                  nlinarith only [h1, h2, hh1, hh_pos]
              _ = (N : ℝ) * 4 := by simp
          unfold euclNorm
          calc Real.sqrt (euclNormSq (actLow s dVec))
              ≤ Real.sqrt ((N : ℝ) * 4) := Real.sqrt_le_sqrt hsq
            _ = 2 * Real.sqrt N := by
                rw [Real.sqrt_mul (Nat.cast_nonneg _), show Real.sqrt (4 : ℝ) = 2 by
                  rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]; ring
        have hx_norm : euclNorm x ≤ 2 * Real.sqrt N + 1 / 2 := by
          have htri' := euclNorm_add_le (x - actLow s dVec) (actLow s dVec)
          rw [sub_add_cancel] at htri'; linarith
        set X := unpackLow (Phi x)
        set Y := unpackLow x
        have hsplit : X * Xᵀ - Y * Yᵀ = (X - Y) * Xᵀ + Y * (X - Y)ᵀ := by
          rw [Matrix.sub_mul, Matrix.transpose_sub, Matrix.mul_sub]; abel
        rw [hsplit]
        have hsub_le : frobNorm (X - Y) ≤ euclNorm eVec := by
          rw [← unpackLow_sub, frobNorm_unpackLow_eq]; exact hPhi_diff x
        have hXt : frobNorm Xᵀ = frobNorm X := by
          unfold frobNorm; congr 1; rw [frobNormSq_eq_sum, frobNormSq_eq_sum, Finset.sum_comm]
          rfl
        have hXYt : frobNorm (X - Y)ᵀ = frobNorm (X - Y) := by
          unfold frobNorm; congr 1; rw [frobNormSq_eq_sum, frobNormSq_eq_sum, Finset.sum_comm]
          rfl
        have hmul1 : frobNorm ((X - Y) * Xᵀ) ≤ frobNorm (X - Y) * frobNorm X := by
          have hsq := rectFrobNormSq_mul_le (X - Y) Xᵀ
          rw [rectFrobNormSq_eq_frobNormSq, rectFrobNormSq_eq_frobNormSq,
            rectFrobNormSq_eq_frobNormSq] at hsq
          have := Real.sqrt_le_sqrt hsq
          rw [Real.sqrt_mul (frobNormSq_nonneg _)] at this
          change frobNorm ((X - Y) * Xᵀ) ≤ frobNorm (X - Y) * frobNorm Xᵀ at this
          rwa [hXt] at this
        have hmul2 : frobNorm (Y * (X - Y)ᵀ) ≤ frobNorm Y * frobNorm (X - Y) := by
          have hsq := rectFrobNormSq_mul_le Y (X - Y)ᵀ
          rw [rectFrobNormSq_eq_frobNormSq, rectFrobNormSq_eq_frobNormSq,
            rectFrobNormSq_eq_frobNormSq] at hsq
          have := Real.sqrt_le_sqrt hsq
          rw [Real.sqrt_mul (frobNormSq_nonneg _)] at this
          change frobNorm (Y * (X - Y)ᵀ) ≤ frobNorm Y * frobNorm (X - Y)ᵀ at this
          rwa [hXYt] at this
        have hX_le : frobNorm X ≤ euclNorm x + euclNorm eVec := by
          have htri' := euclNorm_add_le (Phi x - x) x
          rw [sub_add_cancel] at htri'
          rw [show X = unpackLow (Phi x) from rfl, frobNorm_unpackLow_eq]; linarith [hPhi_diff x]
        have hY_le : frobNorm Y ≤ euclNorm x := by
          rw [show Y = unpackLow x from rfl, frobNorm_unpackLow_eq]
        have hN_le_p : (N : ℝ) ≤ (p : ℝ) := by
          let f : Fin N ↪ Fin p :=
            ⟨fun i => (lowIdxEquiv N).symm ⟨(i, i), le_rfl⟩, fun i j h => by
              have := congrArg (fun α => ((lowIdxEquiv N) α).1.1) h
              simpa using this⟩
          exact_mod_cast (by simpa using Fintype.card_le_of_embedding f)
        have hsum_le : frobNorm X + frobNorm Y ≤ 4 * Real.sqrt p + 2 := by
          have hsN : Real.sqrt N ≤ Real.sqrt p := Real.sqrt_le_sqrt hN_le_p
          linarith only [hX_le, hY_le, hx_norm, heVec_lt, hsN]
        calc frobNorm ((X - Y) * Xᵀ + Y * (X - Y)ᵀ)
            ≤ frobNorm ((X - Y) * Xᵀ) + frobNorm (Y * (X - Y)ᵀ) := frobNorm_add_le' _ _
          _ ≤ (frobNorm X + frobNorm Y) * frobNorm (X - Y) := by linarith
          _ ≤ (4 * Real.sqrt p + 2) * euclNorm eVec :=
              mul_le_mul hsum_le hsub_le (frobNorm_nonneg _) (by positivity)
      · push Not at hnear
        rw [hPhi_eq_far x (fun s => (hnear s).le), sub_self,
          show frobNorm (0 : Matrix (Fin N) (Fin N) ℝ) = 0 by
            unfold frobNorm; rw [frobNormSq_eq_sum]; simp]
        exact mul_nonneg (by positivity) (euclNorm_nonneg _)
    have hN_le_p : (N : ℝ) ≤ (p : ℝ) := by
      let f : Fin N ↪ Fin p :=
        ⟨fun i => (lowIdxEquiv N).symm ⟨(i, i), le_rfl⟩, fun i j h => by
          have := congrArg (fun α => ((lowIdxEquiv N) α).1.1) h
          simpa using this⟩
      exact_mod_cast (by simpa using Fintype.card_le_of_embedding f)
    have hsqN_le : Real.sqrt N ≤ (p : ℝ) := by
      have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_pos
      have hs : Real.sqrt N ≤ Real.sqrt p := Real.sqrt_le_sqrt hN_le_p
      nlinarith only [Real.sq_sqrt (Nat.cast_nonneg p), Real.sqrt_nonneg p, hp1, hs]
    have hsqp_le : Real.sqrt p ≤ (p : ℝ) := by
      have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_pos
      nlinarith only [Real.sq_sqrt (Nat.cast_nonneg p), Real.sqrt_nonneg p, hp1]
    have htot : Real.sqrt N * (2 * h) + (4 * Real.sqrt p + 2) * (Real.sqrt p * (h / 2)) ≤
        (4 * (p : ℝ) ^ 2 + 4) * h := by
      have h1 : Real.sqrt N * (2 * h) ≤ 2 * (p : ℝ) * h := by nlinarith only [hsqN_le, hh_pos]
      have h2 : (4 * Real.sqrt p + 2) * (Real.sqrt p * (h / 2)) =
          (2 * (Real.sqrt p) ^ 2 + Real.sqrt p) * h := by ring
      have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_pos
      have h2' : 2 * (Real.sqrt p) ^ 2 * h = 2 * (p : ℝ) * h := by rw [Real.sq_sqrt (Nat.cast_nonneg p)]
      have hsq_p : (p : ℝ) ≤ (p : ℝ) ^ 2 := by nlinarith only [hp1]
      have h3 : (2 * (p : ℝ) + Real.sqrt p) * h ≤ (3 * (p : ℝ) ^ 2) * h :=
        mul_le_mul_of_nonneg_right (by linarith only [hsqp_le, hsq_p]) hh_pos.le
      rw [h2, Real.sq_sqrt (Nat.cast_nonneg p)]
      have h4 : 2 * (p : ℝ) * h ≤ (p : ℝ) ^ 2 * h + h := by
        have hsq : 0 ≤ ((p : ℝ) - 1) ^ 2 := sq_nonneg _
        nlinarith only [hsq, hh_pos]
      linarith only [h1, h3, h4, hh_pos, h2']
    have h4p : (4 * (p : ℝ) ^ 2 + 4) * h ≤ δ_all / 8 := by
      have : (32 * (p : ℝ) ^ 2 + 32) * h < δ_all := by
        have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 32 * (p : ℝ) ^ 2 + 32)).mp hm_δ1
        linarith
      linarith
    have hpe := mul_le_mul_of_nonneg_left heVec_norm (by positivity : (0 : ℝ) ≤ 4 * Real.sqrt p + 2)
    linarith
  -- Transfer lower bounds from `H0` to `H`.
  have hH_close_H0 : ∀ x ∈ box, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      euclNorm (H x t - H0 x t) ≤ δ_all / 8 := fun x hx t ht => by
    have : H x t - H0 x t = (1 - t) • (F0 x - H0 x 0) := by
      ext α; simp [H, H0]; ring
    rw [this, euclNorm_smul, abs_of_nonneg (sub_nonneg.mpr ht.2)]
    exact (mul_le_of_le_one_left (euclNorm_nonneg _) (by linarith [ht.1])).trans (hF0_close_H0 x hx)
  -- Grid coordinate map `gridPt : (Fin (p + 1) → ℤ) → (Fin p → ℝ) × ℝ`.
  let gridPt (v : Fin (p + 1) → ℤ) : (Fin p → ℝ) × ℝ :=
    (fun α => (v ⟨α.val, Nat.lt_succ_of_lt α.isLt⟩ : ℝ) * h,
     (v (Fin.last p) : ℝ) / (n : ℝ))
  have hgridPt_mem : ∀ (q : OrthSimplex p n) (k : Fin (p + 2)),
      (gridPt (orthVert q k)).1 ∈ box ∧ (gridPt (orthVert q k)).2 ∈ Set.Icc (0 : ℝ) 1 := by
    intro q k; constructor
    · intro α; dsimp only [gridPt]; unfold orthVert
      rw [dite_eq_left α.isLt, abs_mul, abs_of_pos hh_pos]
      have hpos_le : (posVert q.2 k ⟨α.val, Nat.lt_succ_of_lt α.isLt⟩).val ≤ n := by
        have hlt := (posVert q.2 k ⟨α.val, Nat.lt_succ_of_lt α.isLt⟩).isLt
        omega
      have habs : |((if q.1 α then ((posVert q.2 k ⟨α.val, Nat.lt_succ_of_lt α.isLt⟩).val : ℤ)
          else -((posVert q.2 k ⟨α.val, Nat.lt_succ_of_lt α.isLt⟩).val : ℤ) : ℤ) : ℝ)| ≤ (n : ℝ) := by
        cases hq : q.1 α
        · simp only [Bool.false_eq_true, ↓reduceIte, Int.cast_neg, Int.cast_natCast, abs_neg,
            abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
          exact_mod_cast hpos_le
        · simp only [↓reduceIte, Int.cast_natCast,
            abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
          exact_mod_cast hpos_le
      calc _ ≤ (n : ℝ) * h := mul_le_mul_of_nonneg_right habs hh_pos.le
        _ = (Rb : ℝ) := hnh
    · dsimp only [gridPt, orthVert, Fin.val_last]
      rw [dite_eq_right (lt_irrefl p)]
      have hpos_le : (posVert q.2 k (Fin.last p)).val ≤ n := by
        have := (posVert q.2 k (Fin.last p)).isLt; omega
      have hn_pos_r : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
      constructor
      · positivity
      · exact (div_le_one hn_pos_r).mpr (by exact_mod_cast hpos_le)
  have hgridPt_equiv : ∀ (s : Fin N → Bool) (v : Fin (p + 1) → ℤ),
      gridPt (reflectGrid (signCoord s) v) = (actLow s (gridPt v).1, (gridPt v).2) := by
    intro s v; apply Prod.ext
    · ext α; dsimp only [gridPt]; unfold reflectGrid signCoord actLow boolSign
      rw [dite_eq_left α.isLt]
      cases s (lowRow α) <;> simp
    · dsimp only [gridPt]; unfold reflectGrid; simp
  -- Oscillation of `H` across vertices of any simplex `q`.
  have hH_osc : ∀ (q : OrthSimplex p n) (k₁ k₂ : Fin (p + 2)),
      euclNorm (H (gridPt (orthVert q k₁)).1 (gridPt (orthVert q k₁)).2 -
        H (gridPt (orthVert q k₂)).1 (gridPt (orthVert q k₂)).2) ≤
      5 * δ_all / 16 := by
    intro q k₁ k₂
    have hm1 := hgridPt_mem q k₁; have hm2 := hgridPt_mem q k₂
    have hdist : dist (gridPt (orthVert q k₁)) (gridPt (orthVert q k₂)) < η_uc := by
      rw [Prod.dist_eq, max_lt_iff]; constructor
      · rw [dist_pi_lt_iff (by linarith only [hh_pos, hm_uc])]
        intro α; dsimp only [gridPt]; unfold orthVert
        rw [dite_eq_left α.isLt, dite_eq_left α.isLt, Real.dist_eq]
        set v1 : ℕ := (posVert q.2 k₁ ⟨α.val, Nat.lt_succ_of_lt α.isLt⟩).val
        set v2 : ℕ := (posVert q.2 k₂ ⟨α.val, Nat.lt_succ_of_lt α.isLt⟩).val
        have hstep : |(v1 : ℝ) - (v2 : ℝ)| ≤ 1 := by
          have hb : ∀ k : Fin (p + 2),
              (q.2.cube ⟨α.val, Nat.lt_succ_of_lt α.isLt⟩).val ≤
                (posVert q.2 k ⟨α.val, Nat.lt_succ_of_lt α.isLt⟩).val ∧
              (posVert q.2 k ⟨α.val, Nat.lt_succ_of_lt α.isLt⟩).val ≤
                (q.2.cube ⟨α.val, Nat.lt_succ_of_lt α.isLt⟩).val + 1 := fun k => by
            unfold posVert; dsimp only; split_ifs <;> omega
          have h1 : (q.2.cube ⟨α.val, Nat.lt_succ_of_lt α.isLt⟩).val ≤ v1 ∧
              v1 ≤ (q.2.cube ⟨α.val, Nat.lt_succ_of_lt α.isLt⟩).val + 1 := hb k₁
          have h2 : (q.2.cube ⟨α.val, Nat.lt_succ_of_lt α.isLt⟩).val ≤ v2 ∧
              v2 ≤ (q.2.cube ⟨α.val, Nat.lt_succ_of_lt α.isLt⟩).val + 1 := hb k₂
          have h1r : ((q.2.cube ⟨α.val, Nat.lt_succ_of_lt α.isLt⟩).val : ℝ) ≤ (v1 : ℝ) ∧
              (v1 : ℝ) ≤ ((q.2.cube ⟨α.val, Nat.lt_succ_of_lt α.isLt⟩).val : ℝ) + 1 :=
            ⟨by exact_mod_cast h1.1, by exact_mod_cast h1.2⟩
          have h2r : ((q.2.cube ⟨α.val, Nat.lt_succ_of_lt α.isLt⟩).val : ℝ) ≤ (v2 : ℝ) ∧
              (v2 : ℝ) ≤ ((q.2.cube ⟨α.val, Nat.lt_succ_of_lt α.isLt⟩).val : ℝ) + 1 :=
            ⟨by exact_mod_cast h2.1, by exact_mod_cast h2.2⟩
          rw [abs_le]; exact ⟨by linarith only [h1r.1, h2r.2], by linarith only [h1r.2, h2r.1]⟩
        have hdiff_eq : ((if q.1 α = true then (v1 : ℤ) else -(v1 : ℤ) : ℤ) : ℝ) * h -
            ((if q.1 α = true then (v2 : ℤ) else -(v2 : ℤ) : ℤ) : ℝ) * h =
            (if q.1 α = true then (1 : ℝ) else -1) * (((v1 : ℝ) - (v2 : ℝ)) * h) := by
          cases q.1 α <;> simp <;> ring
        rw [hdiff_eq, abs_mul, abs_mul, abs_of_pos hh_pos,
          show |(if q.1 α = true then (1 : ℝ) else -1)| = 1 by cases q.1 α <;> norm_num, one_mul]
        calc |(v1 : ℝ) - (v2 : ℝ)| * h ≤ 1 * h := mul_le_mul_of_nonneg_right hstep hh_pos.le
          _ = h := one_mul h
          _ < η_uc := by linarith only [hm_uc, hh_pos]
      · dsimp only [gridPt, orthVert, Fin.val_last]
        rw [dite_eq_right (lt_irrefl p), dite_eq_right (lt_irrefl p), Real.dist_eq]
        have hstep : |((posVert q.2 k₁ (Fin.last p)).val : ℝ) -
            ((posVert q.2 k₂ (Fin.last p)).val : ℝ)| ≤ 1 := by
          have hb : ∀ k : Fin (p + 2),
              (q.2.cube (Fin.last p)).val ≤ (posVert q.2 k (Fin.last p)).val ∧
              (posVert q.2 k (Fin.last p)).val ≤ (q.2.cube (Fin.last p)).val + 1 := fun k => by
            unfold posVert; dsimp only; split_ifs <;> omega
          have h1 := hb k₁; have h2 := hb k₂
          have h1r : ((q.2.cube (Fin.last p)).val : ℝ) ≤ ((posVert q.2 k₁ (Fin.last p)).val : ℝ) ∧
              ((posVert q.2 k₁ (Fin.last p)).val : ℝ) ≤ ((q.2.cube (Fin.last p)).val : ℝ) + 1 :=
            ⟨by exact_mod_cast h1.1, by exact_mod_cast h1.2⟩
          have h2r : ((q.2.cube (Fin.last p)).val : ℝ) ≤ ((posVert q.2 k₂ (Fin.last p)).val : ℝ) ∧
              ((posVert q.2 k₂ (Fin.last p)).val : ℝ) ≤ ((q.2.cube (Fin.last p)).val : ℝ) + 1 :=
            ⟨by exact_mod_cast h2.1, by exact_mod_cast h2.2⟩
          rw [abs_le]; exact ⟨by linarith only [h1r.1, h2r.2], by linarith only [h1r.2, h2r.1]⟩
        rw [← sub_div, abs_div, abs_of_pos (by exact_mod_cast hn_pos : (0 : ℝ) < (n : ℝ))]
        calc _ ≤ 1 / (n : ℝ) := div_le_div_of_nonneg_right hstep (Nat.cast_nonneg _)
          _ ≤ 1 / (m : ℝ) := by
            have hmn : m ≤ n := by
              calc m = 1 * m := (Nat.one_mul m).symm
                _ ≤ Rb * m := Nat.mul_le_mul_right m (by omega)
            exact div_le_div_of_nonneg_left zero_le_one (by exact_mod_cast hm_pos) (by exact_mod_cast hmn)
          _ < η_uc := by linarith only [hm_uc, hh_pos]
    have hH0_d : euclNorm (H0 (gridPt (orthVert q k₁)).1 (gridPt (orthVert q k₁)).2 -
        H0 (gridPt (orthVert q k₂)).1 (gridPt (orthVert q k₂)).2) ≤ δ_all / 16 := by
      have hd := hη_uc _ hm1 _ hm2 hdist
      have hsq : euclNormSq (H0 (gridPt (orthVert q k₁)).1 (gridPt (orthVert q k₁)).2 -
          H0 (gridPt (orthVert q k₂)).1 (gridPt (orthVert q k₂)).2) ≤
          (p : ℝ) * (δ_all / (16 * Real.sqrt p)) ^ 2 := by
        unfold euclNormSq
        calc ∑ α : Fin p, ((H0 (gridPt (orthVert q k₁)).1 (gridPt (orthVert q k₁)).2 -
              H0 (gridPt (orthVert q k₂)).1 (gridPt (orthVert q k₂)).2) α) ^ 2
            ≤ ∑ _α : Fin p, (δ_all / (16 * Real.sqrt p)) ^ 2 := Finset.sum_le_sum fun α _ => by
              have hc : dist (H0 (gridPt (orthVert q k₁)).1 (gridPt (orthVert q k₁)).2 α)
                  (H0 (gridPt (orthVert q k₂)).1 (gridPt (orthVert q k₂)).2 α) <
                  δ_all / (16 * Real.sqrt p) :=
                (dist_le_pi_dist _ _ α).trans_lt hd
              rw [Real.dist_eq] at hc
              have hc' : |H0 (gridPt (orthVert q k₁)).1 (gridPt (orthVert q k₁)).2 α -
                  H0 (gridPt (orthVert q k₂)).1 (gridPt (orthVert q k₂)).2 α| ≤
                  δ_all / (16 * Real.sqrt p) := hc.le
              dsimp only [Pi.sub_apply]
              rw [← sq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _) hc' 2
          _ = (p : ℝ) * (δ_all / (16 * Real.sqrt p)) ^ 2 := by simp
      unfold euclNorm
      calc Real.sqrt (euclNormSq _)
          ≤ Real.sqrt ((p : ℝ) * (δ_all / (16 * Real.sqrt p)) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = Real.sqrt p * (δ_all / (16 * Real.sqrt p)) := by
            rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (by positivity)]
        _ = δ_all / 16 := by
            have hsp : Real.sqrt p ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast hp_pos)).ne'
            field_simp [hsp]
    have h1 := hH_close_H0 _ hm1.1 _ hm1.2
    have h2 := hH_close_H0 _ hm2.1 _ hm2.2
    have hsplit : H (gridPt (orthVert q k₁)).1 (gridPt (orthVert q k₁)).2 -
        H (gridPt (orthVert q k₂)).1 (gridPt (orthVert q k₂)).2 =
        (H (gridPt (orthVert q k₁)).1 (gridPt (orthVert q k₁)).2 -
          H0 (gridPt (orthVert q k₁)).1 (gridPt (orthVert q k₁)).2) +
        (H0 (gridPt (orthVert q k₁)).1 (gridPt (orthVert q k₁)).2 -
          H0 (gridPt (orthVert q k₂)).1 (gridPt (orthVert q k₂)).2) +
        (H0 (gridPt (orthVert q k₂)).1 (gridPt (orthVert q k₂)).2 -
          H (gridPt (orthVert q k₂)).1 (gridPt (orthVert q k₂)).2) := by abel
    have hneg2 : euclNorm (H0 (gridPt (orthVert q k₂)).1 (gridPt (orthVert q k₂)).2 -
        H (gridPt (orthVert q k₂)).1 (gridPt (orthVert q k₂)).2) =
        euclNorm (H (gridPt (orthVert q k₂)).1 (gridPt (orthVert q k₂)).2 -
          H0 (gridPt (orthVert q k₂)).1 (gridPt (orthVert q k₂)).2) :=
      euclNorm_sub_comm' _ _
    rw [hsplit]
    have htri1 := euclNorm_add_le
      ((H (gridPt (orthVert q k₁)).1 (gridPt (orthVert q k₁)).2 -
          H0 (gridPt (orthVert q k₁)).1 (gridPt (orthVert q k₁)).2) +
        (H0 (gridPt (orthVert q k₁)).1 (gridPt (orthVert q k₁)).2 -
          H0 (gridPt (orthVert q k₂)).1 (gridPt (orthVert q k₂)).2))
      (H0 (gridPt (orthVert q k₂)).1 (gridPt (orthVert q k₂)).2 -
        H (gridPt (orthVert q k₂)).1 (gridPt (orthVert q k₂)).2)
    have htri2 := euclNorm_add_le
      (H (gridPt (orthVert q k₁)).1 (gridPt (orthVert q k₁)).2 -
        H0 (gridPt (orthVert q k₁)).1 (gridPt (orthVert q k₁)).2)
      (H0 (gridPt (orthVert q k₁)).1 (gridPt (orthVert q k₁)).2 -
        H0 (gridPt (orthVert q k₂)).1 (gridPt (orthVert q k₂)).2)
    rw [hneg2] at htri1
    have hstep1 : euclNorm (H (gridPt (orthVert q k₁)).1 (gridPt (orthVert q k₁)).2 -
          H0 (gridPt (orthVert q k₁)).1 (gridPt (orthVert q k₁)).2) +
        euclNorm (H0 (gridPt (orthVert q k₁)).1 (gridPt (orthVert q k₁)).2 -
          H0 (gridPt (orthVert q k₂)).1 (gridPt (orthVert q k₂)).2) +
        euclNorm (H (gridPt (orthVert q k₂)).1 (gridPt (orthVert q k₂)).2 -
          H0 (gridPt (orthVert q k₂)).1 (gridPt (orthVert q k₂)).2) ≤
        δ_all / 8 + δ_all / 16 + δ_all / 8 :=
      add_le_add (add_le_add h1 hH0_d) h2
    have hsum1 : euclNorm ((H (gridPt (orthVert q k₁)).1 (gridPt (orthVert q k₁)).2 -
          H0 (gridPt (orthVert q k₁)).1 (gridPt (orthVert q k₁)).2) +
        (H0 (gridPt (orthVert q k₁)).1 (gridPt (orthVert q k₁)).2 -
          H0 (gridPt (orthVert q k₂)).1 (gridPt (orthVert q k₂)).2)) +
        euclNorm (H (gridPt (orthVert q k₂)).1 (gridPt (orthVert q k₂)).2 -
          H0 (gridPt (orthVert q k₂)).1 (gridPt (orthVert q k₂)).2) ≤
        euclNorm (H (gridPt (orthVert q k₁)).1 (gridPt (orthVert q k₁)).2 -
          H0 (gridPt (orthVert q k₁)).1 (gridPt (orthVert q k₁)).2) +
        euclNorm (H0 (gridPt (orthVert q k₁)).1 (gridPt (orthVert q k₁)).2 -
          H0 (gridPt (orthVert q k₂)).1 (gridPt (orthVert q k₂)).2) +
        euclNorm (H (gridPt (orthVert q k₂)).1 (gridPt (orthVert q k₂)).2 -
          H0 (gridPt (orthVert q k₂)).1 (gridPt (orthVert q k₂)).2) :=
      add_le_add htri2 le_rfl
    exact (htri1.trans (hsum1.trans hstep1)).trans_eq (by ring)
  -- Generic `𝒢`-equivariant labeling on canonical free grid vertices in `[-n, n]^p × [0, n]`.
  let FreeVert := {v : Fin (p + 1) → ℤ //
    (∀ α : Fin (p + 1), |v α| ≤ (n : ℤ)) ∧ AllRowsNonzero v ∧ canonVert v = v}
  haveI : Fintype FreeVert :=
    Fintype.ofInjective
      (fun (v : FreeVert) (α : Fin (p + 1)) =>
        (⟨(v.1 α + (n : ℤ)).toNat, by have := abs_le.mp (v.2.1 α); omega⟩ : Fin (2 * n + 1)))
      fun a b h => Subtype.ext <| funext fun α => by
        have hα := congrArg Fin.val (congrFun h α)
        dsimp only at hα
        have ha := abs_le.mp (a.2.1 α); have hb := abs_le.mp (b.2.1 α)
        omega
  let ε : ℝ := min (δ_all / (16 * Real.sqrt p)) (h / (64 * (p : ℝ) ^ 2))
  have hε_pos : 0 < ε := by positivity
  have hsqp_ε_δ : Real.sqrt p * ε ≤ δ_all / 16 := by
    calc Real.sqrt p * ε ≤ Real.sqrt p * (δ_all / (16 * Real.sqrt p)) :=
          mul_le_mul_of_nonneg_left (min_le_left _ _) (Real.sqrt_nonneg _)
      _ = δ_all / 16 := by
          have hsp : Real.sqrt p ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast hp_pos)).ne'
          field_simp [hsp]
  have hsqp_ε_h : Real.sqrt p * ε ≤ h / (64 * (p : ℝ)) := by
    have hsqp_le : Real.sqrt p ≤ (p : ℝ) := by
      have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_pos
      nlinarith only [Real.sq_sqrt (Nat.cast_nonneg p), Real.sqrt_nonneg p, hp1]
    calc Real.sqrt p * ε ≤ (p : ℝ) * (h / (64 * (p : ℝ) ^ 2)) :=
          mul_le_mul hsqp_le (min_le_right _ _) hε_pos.le (Nat.cast_nonneg _)
      _ = h / (64 * (p : ℝ)) := by
          have hp_ne : (p : ℝ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
          field_simp [hp_ne]
  obtain ⟨gRep, hgRep_err, hgRep_det, hgRep_aff⟩ :=
    exists_equiv_generic_labeling
      (fun v : FreeVert => H (gridPt v.1).1 (gridPt v.1).2) hε_pos
  have hmem_boxZ : ∀ (q : OrthSimplex p n) (k : Fin (p + 2)) (α : Fin (p + 1)),
      |orthVert q k α| ≤ (n : ℤ) := fun q k α => by
    unfold orthVert
    have hle : (posVert q.2 k α).val ≤ n := by have := (posVert q.2 k α).isLt; omega
    split_ifs <;> simp only [abs_neg, abs_of_nonneg (Int.natCast_nonneg _)] <;> exact_mod_cast hle
  -- Extend `gRep` `𝒢`-equivariantly to all grid vertices.
  let gFull (v : Fin (p + 1) → ℤ) : Fin p → ℝ :=
    if hv : (∀ α : Fin (p + 1), |v α| ≤ (n : ℤ)) ∧ AllRowsNonzero v then
      have hc_mem : (∀ α : Fin (p + 1), |canonVert v α| ≤ (n : ℤ)) ∧
          AllRowsNonzero (canonVert v) ∧ canonVert (canonVert v) = canonVert v := by
        refine ⟨fun α => ?_, allRowsNonzero_reflectGrid _ hv.2,
          canonVert_reflectGrid _ hv.2⟩
        unfold canonVert reflectGrid signCoord
        split_ifs <;> simp [hv.1 α]
      actSymLow (signOfVert v) (gRep ⟨canonVert v, hc_mem⟩)
    else H (gridPt v).1 (gridPt v).2
  have hgFull_equiv : ∀ (s : Fin N → Bool) (v : Fin (p + 1) → ℤ),
      gFull (reflectGrid (signCoord s) v) = actSymLow s (gFull v) := by
    intro s v
    have hbox_iff : (∀ α, |reflectGrid (signCoord s) v α| ≤ (n : ℤ)) ↔
        (∀ α, |v α| ≤ (n : ℤ)) := by
      constructor <;> intro hv α <;> have hα := hv α <;>
        dsimp only [reflectGrid, signCoord] at hα ⊢
      · by_cases hlt : α.val < p
        · rw [dite_eq_left hlt] at hα
          by_cases hs : s (lowRow ⟨α.val, hlt⟩) = true
          · simpa [hs] using hα
          · simpa [hs] using hα
        · rwa [dite_eq_right hlt] at hα
      · by_cases hlt : α.val < p
        · rw [dite_eq_left hlt]
          by_cases hs : s (lowRow ⟨α.val, hlt⟩) = true
          · simpa [hs] using hα
          · simpa [hs] using hα
        · rwa [dite_eq_right hlt]
    have hfree_iff : AllRowsNonzero (reflectGrid (signCoord s) v) ↔ AllRowsNonzero v := by
      constructor <;> intro hv
      · have h := allRowsNonzero_reflectGrid s hv
        have hid : reflectGrid (signCoord s) (reflectGrid (signCoord s) v) = v := by
          rw [reflectGrid_signCoord_mul]
          ext α; dsimp only [reflectGrid, signCoord]
          by_cases hlt : α.val < p <;> simp
        rwa [hid] at h
      · exact allRowsNonzero_reflectGrid s hv
    by_cases hv : (∀ α : Fin (p + 1), |v α| ≤ (n : ℤ)) ∧ AllRowsNonzero v
    · have hv' : (∀ α : Fin (p + 1), |reflectGrid (signCoord s) v α| ≤ (n : ℤ)) ∧
          AllRowsNonzero (reflectGrid (signCoord s) v) :=
        ⟨hbox_iff.mpr hv.1, hfree_iff.mpr hv.2⟩
      unfold gFull; rw [dite_eq_left hv', dite_eq_left hv]
      have hcan := canonVert_reflectGrid s hv.2
      have hsgn := signOfVert_reflectGrid s hv.2
      have hmk_canon_mem : ∀ (w : Fin (p + 1) → ℤ),
          (∀ α, |w α| ≤ (n : ℤ)) → AllRowsNonzero w →
          (∀ α, |canonVert w α| ≤ (n : ℤ)) ∧ AllRowsNonzero (canonVert w) ∧
          canonVert (canonVert w) = canonVert w := fun w hw1 hw2 =>
        ⟨fun α => by
            dsimp only [canonVert, reflectGrid, signCoord]
            by_cases hlt : α.val < p
            · rw [dite_eq_left hlt]
              by_cases hb : signOfVert w (lowRow ⟨α.val, hlt⟩) = true <;>
                simpa [hb] using hw1 α
            · rw [dite_eq_right hlt]; exact hw1 α,
         allRowsNonzero_reflectGrid _ hw2,
         canonVert_reflectGrid _ hw2⟩
      have h1 : ∀ (a b : Fin N → Bool) (x y : FreeVert), a = b → x.1 = y.1 →
          actSymLow a (gRep x) = actSymLow b (gRep y) :=
        fun _ _ x y ha hx => by subst ha; exact congrArg (actSymLow _) (congrArg gRep (Subtype.ext hx))
      have h2 := h1 (signOfVert (reflectGrid (signCoord s) v))
        (fun i => s i == signOfVert v i)
        ⟨canonVert (reflectGrid (signCoord s) v), hmk_canon_mem _ hv'.1 hv'.2⟩
        ⟨canonVert v, hmk_canon_mem _ hv.1 hv.2⟩
        hsgn hcan
      have h3 : actSymLow (fun i => s i == signOfVert v i)
            (gRep ⟨canonVert v, hmk_canon_mem _ hv.1 hv.2⟩) =
          actSymLow s (actSymLow (signOfVert v)
            (gRep ⟨canonVert v, hmk_canon_mem _ hv.1 hv.2⟩)) := by
        ext α; dsimp only [actSymLow, boolSign]
        cases s (lowRow α) <;> cases s (lowCol α) <;>
          cases signOfVert v (lowRow α) <;> cases signOfVert v (lowCol α) <;> simp
      exact h2.trans h3
    · have hv' : ¬((∀ α : Fin (p + 1), |reflectGrid (signCoord s) v α| ≤ (n : ℤ)) ∧
          AllRowsNonzero (reflectGrid (signCoord s) v)) := fun h => hv ⟨hbox_iff.mp h.1, hfree_iff.mp h.2⟩
      unfold gFull; rw [dite_eq_right hv', dite_eq_right hv, hgridPt_equiv, hH_equiv]
  have hgFull_err : ∀ v : Fin (p + 1) → ℤ,
      euclNorm (gFull v - H (gridPt v).1 (gridPt v).2) ≤ Real.sqrt p * ε := by
    intro v; unfold gFull
    by_cases hv : (∀ α : Fin (p + 1), |v α| ≤ (n : ℤ)) ∧ AllRowsNonzero v
    · rw [dite_eq_left hv]
      have hact_norm : ∀ (s : Fin N → Bool) (u : Fin p → ℝ),
          euclNorm (actSymLow s u) = euclNorm u := fun s u => by
        unfold euclNorm euclNormSq; congr 1
        refine Finset.sum_congr rfl fun α _ => ?_
        dsimp only [actSymLow, boolSign]; cases s (lowRow α) <;> cases s (lowCol α) <;> norm_num
      have hact_sub : ∀ (s : Fin N → Bool) (u w : Fin p → ℝ),
          actSymLow s u - actSymLow s w = actSymLow s (u - w) := fun s u w => by
        ext α; simp [actSymLow, mul_sub]
      have hH_can : H (gridPt v).1 (gridPt v).2 =
          actSymLow (signOfVert v) (H (gridPt (canonVert v)).1 (gridPt (canonVert v)).2) := by
        unfold canonVert; rw [hgridPt_equiv, hH_equiv]
        ext α; dsimp only [actSymLow, boolSign]
        cases signOfVert v (lowRow α) <;> cases signOfVert v (lowCol α) <;> simp
      have hc_mem : (∀ α : Fin (p + 1), |canonVert v α| ≤ (n : ℤ)) ∧ AllRowsNonzero (canonVert v) ∧
          canonVert (canonVert v) = canonVert v :=
        ⟨fun α => by
            dsimp only [canonVert, reflectGrid, signCoord]
            by_cases hlt : α.val < p
            · rw [dite_eq_left hlt]
              by_cases hb : signOfVert v (lowRow ⟨α.val, hlt⟩) = true <;>
                simpa [hb] using hv.1 α
            · rw [dite_eq_right hlt]; exact hv.1 α,
         allRowsNonzero_reflectGrid _ hv.2,
         canonVert_reflectGrid _ hv.2⟩
      let vcan : FreeVert := ⟨canonVert v, hc_mem⟩
      rw [hH_can, hact_sub, hact_norm]
      have hsq : euclNormSq (gRep vcan - H (gridPt (canonVert v)).1 (gridPt (canonVert v)).2) ≤
          (p : ℝ) * ε ^ 2 := by
        unfold euclNormSq
        calc ∑ α : Fin p, (gRep vcan α - H (gridPt (canonVert v)).1 (gridPt (canonVert v)).2 α) ^ 2
            ≤ ∑ _α : Fin p, ε ^ 2 := Finset.sum_le_sum fun α _ => by
              have hc := (hgRep_err vcan α).le
              rw [← sq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _) hc 2
          _ = (p : ℝ) * ε ^ 2 := by simp
      unfold euclNorm
      calc Real.sqrt (euclNormSq _) ≤ Real.sqrt ((p : ℝ) * ε ^ 2) := Real.sqrt_le_sqrt hsq
        _ = Real.sqrt p * ε := by rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hε_pos.le]
    · rw [dite_eq_right hv, sub_self, show euclNorm (0 : Fin p → ℝ) = 0 by simp [euclNorm, euclNormSq]]
      positivity
  -- Helper: convex combination cannot vanish if some vertex has `‖H0‖ ≥ δ_all`.
  have hno_zero_conv : ∀ {m' : ℕ} (q : OrthSimplex p n) (idx : Fin m' → Fin (p + 2))
      (lam : Fin m' → ℝ), (∀ j, 0 ≤ lam j) → ∑ j, lam j = 1 →
      (∃ j0 : Fin m', δ_all ≤ euclNorm (H0 (gridPt (orthVert q (idx j0))).1 (gridPt (orthVert q (idx j0))).2)) →
      ∑ j, lam j • gFull (orthVert q (idx j)) ≠ 0 := by
    rintro m' q idx lam hnn hsum ⟨j0, hj0⟩ h0
    set v0 := orthVert q (idx j0)
    have hH0_lb : 7 * δ_all / 8 ≤ euclNorm (H (gridPt v0).1 (gridPt v0).2) := by
      have hm0 := hgridPt_mem q (idx j0)
      have hc := hH_close_H0 _ hm0.1 _ hm0.2
      have htri := euclNorm_add_le (H0 (gridPt v0).1 (gridPt v0).2 - H (gridPt v0).1 (gridPt v0).2)
        (H (gridPt v0).1 (gridPt v0).2)
      rw [sub_add_cancel] at htri
      have hneg : euclNorm (H0 (gridPt v0).1 (gridPt v0).2 - H (gridPt v0).1 (gridPt v0).2) =
          euclNorm (H (gridPt v0).1 (gridPt v0).2 - H0 (gridPt v0).1 (gridPt v0).2) :=
        euclNorm_sub_comm' _ _
      rw [hneg] at htri; linarith only [hj0, htri, hc]
    have hdiff_le : ∀ j : Fin m',
        euclNorm (gFull (orthVert q (idx j)) - H (gridPt v0).1 (gridPt v0).2) ≤ 3 * δ_all / 8 := by
      intro j
      have hsplit : gFull (orthVert q (idx j)) - H (gridPt v0).1 (gridPt v0).2 =
          (gFull (orthVert q (idx j)) - H (gridPt (orthVert q (idx j))).1 (gridPt (orthVert q (idx j))).2) +
          (H (gridPt (orthVert q (idx j))).1 (gridPt (orthVert q (idx j))).2 - H (gridPt v0).1 (gridPt v0).2) := by abel
      rw [hsplit]
      have h1 := euclNorm_add_le
        (gFull (orthVert q (idx j)) - H (gridPt (orthVert q (idx j))).1 (gridPt (orthVert q (idx j))).2)
        (H (gridPt (orthVert q (idx j))).1 (gridPt (orthVert q (idx j))).2 - H (gridPt v0).1 (gridPt v0).2)
      linarith only [h1, hgFull_err (orthVert q (idx j)), hH_osc q (idx j) (idx j0), hsqp_ε_δ]
    have hsum_norm : ∀ (S : Finset (Fin m')) (f : Fin m' → Fin p → ℝ),
        euclNorm (∑ j ∈ S, f j) ≤ ∑ j ∈ S, euclNorm (f j) := fun S f => by
      classical
      induction S using Finset.induction_on with
      | empty => simp [euclNorm, euclNormSq]
      | @insert a t ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        exact (euclNorm_add_le _ _).trans (add_le_add le_rfl ih)
    have herr : euclNorm (H (gridPt v0).1 (gridPt v0).2) ≤ 3 * δ_all / 8 := by
      have heq : H (gridPt v0).1 (gridPt v0).2 =
          ∑ j : Fin m', lam j • (H (gridPt v0).1 (gridPt v0).2 - gFull (orthVert q (idx j))) := by
        simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hsum, one_smul, h0, sub_zero]
      rw [heq]
      calc euclNorm (∑ j, lam j • (H (gridPt v0).1 (gridPt v0).2 - gFull (orthVert q (idx j))))
          ≤ ∑ j, euclNorm (lam j • (H (gridPt v0).1 (gridPt v0).2 - gFull (orthVert q (idx j)))) :=
            hsum_norm Finset.univ _
        _ = ∑ j, lam j * euclNorm (gFull (orthVert q (idx j)) - H (gridPt v0).1 (gridPt v0).2) :=
            Finset.sum_congr rfl fun j _ => by
              rw [euclNorm_smul, abs_of_nonneg (hnn j)]
              congr 1; have : ∀ u w : Fin p → ℝ, u - w = (-1 : ℝ) • (w - u) := fun u w => by ext α; simp
              rw [this, euclNorm_smul]; simp
        _ ≤ ∑ j, lam j * (3 * δ_all / 8) :=
            Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hdiff_le j) (hnn j)
        _ = 3 * δ_all / 8 := by rw [← Finset.sum_mul, hsum, one_mul]
    linarith
  -- Zero-facet predicate.
  let IsZeroFacet (q : OrthSimplex p n) (k : Fin (p + 2)) : Prop :=
    ∃ lam : Fin (p + 1) → ℝ, (∀ i, 0 ≤ lam i) ∧ ∑ i, lam i = 1 ∧
      ∑ i, lam i • gFull (orthVert q (k.succAbove i)) = 0
  haveI : ∀ q k, Decidable (IsZeroFacet q k) := fun _ _ => by classical infer_instance
  -- Any simplex with a zero-facet has ALL vertices in `AllRowsNonzero` (hence generic!).
  have hfree_of_zero_simplex : ∀ (q : OrthSimplex p n),
      (∃ k : Fin (p + 2), IsZeroFacet q k) →
      ∀ k' : Fin (p + 2), AllRowsNonzero (orthVert q k') := by
    rintro q ⟨k, lam, hnn, hsum, h0⟩ k'
    by_contra hnot
    unfold AllRowsNonzero at hnot; push Not at hnot
    obtain ⟨i, hi⟩ := hnot
    have hbad : (gridPt (orthVert q k')) ∈ badBdry ∪ badTop ∪ badRow := by
      refine Or.inr ⟨(hgridPt_mem q k').1, (hgridPt_mem q k').2, i, fun α hα => ?_⟩
      dsimp only [gridPt]
      have hle : lowCol α ≤ lowRow α := ((lowIdxEquiv N) α).2
      have hval := hi (lowCol α) (hα ▸ hle)
      have hα_eq : (⟨((lowIdxEquiv N).symm ⟨(i, lowCol α), hα ▸ hle⟩).val,
          Nat.lt_succ_of_lt ((lowIdxEquiv N).symm ⟨(i, lowCol α), hα ▸ hle⟩).isLt⟩ : Fin (p + 1)) =
          ⟨α.val, Nat.lt_succ_of_lt α.isLt⟩ := by
        apply Fin.ext; dsimp only
        have hsym_eq : (lowIdxEquiv N).symm ⟨(i, lowCol α), hα ▸ hle⟩ = α := by
          have hpair : (⟨(i, lowCol α), hα ▸ hle⟩ : {r : Fin N × Fin N // r.2 ≤ r.1}) =
              lowIdxEquiv N α := Subtype.ext (Prod.ext hα.symm rfl)
          rw [hpair, Equiv.symm_apply_apply]
        exact congrArg (fun x : Fin (lowDim N) => x.val) hsym_eq
      rw [hα_eq] at hval; simp [hval]
    have hH0_lb : δ ≤ euclNorm (H0 (gridPt (orthVert q k')).1 (gridPt (orthVert q k')).2) := hδ _ hbad
    have hH0_k' : 7 * δ / 8 ≤ euclNorm (H (gridPt (orthVert q k')).1 (gridPt (orthVert q k')).2) := by
      have hm0 := hgridPt_mem q k'
      have hc := hH_close_H0 _ hm0.1 _ hm0.2
      have htri := euclNorm_add_le
        (H0 (gridPt (orthVert q k')).1 (gridPt (orthVert q k')).2 - H (gridPt (orthVert q k')).1 (gridPt (orthVert q k')).2)
        (H (gridPt (orthVert q k')).1 (gridPt (orthVert q k')).2)
      rw [sub_add_cancel] at htri
      have hneg : ∀ u w : Fin p → ℝ, euclNorm (u - w) = euclNorm (w - u) := fun u w => by
        have : u - w = (-1 : ℝ) • (w - u) := by ext α; simp
        rw [this, euclNorm_smul]; simp
      rw [hneg] at htri; linarith [min_le_left δ δ_bot]
    have hdiff_le : ∀ j : Fin (p + 1),
        euclNorm (gFull (orthVert q (k.succAbove j)) - H (gridPt (orthVert q k')).1 (gridPt (orthVert q k')).2) ≤ 3 * δ / 8 := by
      intro j
      have hsplit : gFull (orthVert q (k.succAbove j)) - H (gridPt (orthVert q k')).1 (gridPt (orthVert q k')).2 =
          (gFull (orthVert q (k.succAbove j)) - H (gridPt (orthVert q (k.succAbove j))).1 (gridPt (orthVert q (k.succAbove j))).2) +
          (H (gridPt (orthVert q (k.succAbove j))).1 (gridPt (orthVert q (k.succAbove j))).2 - H (gridPt (orthVert q k')).1 (gridPt (orthVert q k')).2) := by abel
      rw [hsplit]
      exact (euclNorm_add_le _ _).trans (by
        linarith [hgFull_err (orthVert q (k.succAbove j)), hH_osc q (k.succAbove j) k',
          min_le_left δ δ_bot])
    have hsum_norm : ∀ (S : Finset (Fin (p + 1))) (f : Fin (p + 1) → Fin p → ℝ),
        euclNorm (∑ j ∈ S, f j) ≤ ∑ j ∈ S, euclNorm (f j) := fun S f => by
      classical
      induction S using Finset.induction_on with
      | empty => simp [euclNorm, euclNormSq]
      | @insert a t ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        exact (euclNorm_add_le _ _).trans (add_le_add le_rfl ih)
    have herr : euclNorm (H (gridPt (orthVert q k')).1 (gridPt (orthVert q k')).2) ≤ 3 * δ / 8 := by
      have heq : H (gridPt (orthVert q k')).1 (gridPt (orthVert q k')).2 =
          ∑ j : Fin (p + 1), lam j • (H (gridPt (orthVert q k')).1 (gridPt (orthVert q k')).2 -
            gFull (orthVert q (k.succAbove j))) := by
        simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hsum, one_smul, h0, sub_zero]
      rw [heq]
      calc _ ≤ ∑ j, euclNorm (lam j • (H (gridPt (orthVert q k')).1 (gridPt (orthVert q k')).2 -
              gFull (orthVert q (k.succAbove j)))) := hsum_norm Finset.univ _
        _ = ∑ j, lam j * euclNorm (gFull (orthVert q (k.succAbove j)) -
              H (gridPt (orthVert q k')).1 (gridPt (orthVert q k')).2) :=
            Finset.sum_congr rfl fun j _ => by
              rw [euclNorm_smul, abs_of_nonneg (hnn j)]
              congr 1; have : ∀ u w : Fin p → ℝ, u - w = (-1 : ℝ) • (w - u) := fun u w => by ext α; simp
              rw [this, euclNorm_smul]; simp
        _ ≤ ∑ j, lam j * (3 * δ / 8) :=
            Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hdiff_le j) (hnn j)
        _ = 3 * δ / 8 := by rw [← Finset.sum_mul, hsum, one_mul]
    linarith
  -- Every free simplex satisfies `GenericSimplexValues`!
  have hgen_of_free : ∀ q : OrthSimplex p n,
      (∀ k : Fin (p + 2), AllRowsNonzero (orthVert q k)) →
      GenericSimplexValues (fun k => gFull (orthVert q k)) := by
    intro q hfree
    let cVert (k : Fin (p + 2)) : FreeVert :=
      ⟨canonVert (orthVert q k), by
        refine ⟨fun α => ?_, allRowsNonzero_reflectGrid _ (hfree k),
          canonVert_reflectGrid _ (hfree k)⟩
        unfold canonVert reflectGrid signCoord
        split_ifs <;> simp [hmem_boxZ q k α]⟩
    have hcanon_inj : Function.Injective cVert :=
      fun a b h => simplex_verts_distinct_orbits q hfree (congrArg Subtype.val h)
    have hgf : ∀ k : Fin (p + 2),
        gFull (orthVert q k) = actSymLow (signOfVert (orthVert q k)) (gRep (cVert k)) := fun k => by
      unfold gFull; rw [dite_eq_left ⟨hmem_boxZ q k, hfree k⟩]
    refine ⟨fun e => ?_, fun k => ?_⟩
    · simp_rw [hgf]
      exact hgRep_det (cVert ∘ e) (fun i => signOfVert (orthVert q (e i)))
        (hcanon_inj.comp e.injective)
    · unfold FacetAffineIndep; simp_rw [hgf]
      exact hgRep_aff (cVert ∘ k.succAbove) (fun i => signOfVert (orthVert q (k.succAbove i)))
        (hcanon_inj.comp Fin.succAbove_right_injective)
  -- Equivariance of `IsZeroFacet`.
  have hzf_equiv : ∀ (s : Fin N → Bool) (q : OrthSimplex p n) (k : Fin (p + 2)),
      IsZeroFacet (actOrthSimplex s q) k ↔ IsZeroFacet q k := by
    have haux : ∀ (s : Fin N → Bool) (q : OrthSimplex p n) (k : Fin (p + 2)),
        IsZeroFacet q k → IsZeroFacet (actOrthSimplex s q) k := by
      rintro s q k ⟨lam, hnn, hsum, h0⟩
      refine ⟨lam, hnn, hsum, ?_⟩
      ext α
      have hα := congrFun h0 α
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hα ⊢
      have hterm : ∀ i : Fin (p + 1),
          gFull (orthVert (actOrthSimplex s q) (k.succAbove i)) α =
          (boolSign (s (lowRow α)) * boolSign (s (lowCol α))) *
            gFull (orthVert q (k.succAbove i)) α := fun i => by
        rw [orthVert_actOrthSimplex, hgFull_equiv]; rfl
      simp_rw [hterm, show ∀ i, lam i * (boolSign (s (lowRow α)) * boolSign (s (lowCol α)) *
        gFull (orthVert q (k.succAbove i)) α) =
        (boolSign (s (lowRow α)) * boolSign (s (lowCol α))) *
        (lam i * gFull (orthVert q (k.succAbove i)) α) from fun _ => by ring,
        ← Finset.mul_sum, hα, mul_zero]
    intro s q k; constructor
    · intro h; simpa [actOrthSimplex_self] using haux s (actOrthSimplex s q) k h
    · exact haux s q k
  -- No outer-boundary or top-boundary zero-facets!
  have hno_bdry_not_bot : ∀ (q : OrthSimplex p n) (k : Fin (p + 2)),
      IsOrthBdry q k →
      ¬(k.val = p + 1 ∧ q.2.perm (Fin.last p) = Fin.last p ∧ (q.2.cube (Fin.last p)).val = 0) →
      ¬IsZeroFacet q k := by
    rintro q k hbdry hnot ⟨lam, hnn, hsum, h0⟩
    rcases hbdry with ⟨hk0, hcube_n⟩ | hbot
    · -- Outer box boundary `|x_α| = Rb` or top boundary `t = 1` (since `k = 0` omits vertex `0`).
      set i0 := q.2.perm 0
      have hpos_v : (posVert q.2 (k.succAbove 0) i0).val = n := by
        unfold posVert
        have hs0 : q.2.perm.symm i0 = 0 := q.2.perm.symm_apply_apply 0
        have hk_eq : k = 0 := Fin.ext hk0
        have hlt1 : 0 < (k.succAbove 0).val := by subst hk_eq; simp
        simp [hs0, hlt1, hcube_n]
      have hbad : gridPt (orthVert q (k.succAbove 0)) ∈ badBdry ∪ badTop ∪ badRow := by
        by_cases hi : i0.val < p
        · refine Or.inl (Or.inl ⟨(hgridPt_mem q _).1, (hgridPt_mem q _).2, ⟨i0.val, hi⟩, ?_⟩)
          dsimp only [gridPt]; unfold orthVert
          rw [dite_eq_left hi, hpos_v, abs_mul, abs_of_pos hh_pos]
          cases q.1 ⟨i0.val, hi⟩ <;> simp [hnh]
        · have hil : i0 = Fin.last p := Fin.ext (by have := i0.isLt; change i0.val = p; omega)
          refine Or.inl (Or.inr ⟨(hgridPt_mem q _).1, ?_⟩)
          dsimp only [gridPt]; unfold orthVert
          rw [show (Fin.last p).val = p from rfl, dite_eq_right (lt_irrefl p), ← hil, hpos_v,
            Int.cast_natCast, div_self (by exact_mod_cast hn_pos.ne')]
      exact hno_zero_conv q k.succAbove lam hnn hsum ⟨0, (min_le_left δ δ_bot).trans (hδ _ hbad)⟩ h0
    · exact hnot hbot
  -- Helpers for `orthPair`: preserves interiority and exact unordered facet vertex set.
  have hposVert_inj : ∀ (s : PosSimplex p n), Function.Injective (posVert s) := by
    intro s k₁ k₂ h
    by_contra hne
    have haux : ∀ (a b : Fin (p + 2)), posVert s a = posVert s b → a.val < b.val → False := by
      intro a b hab hlt
      set i := s.perm ⟨a.val, by have := b.isLt; omega⟩
      have hi := congrArg Fin.val (congrFun hab i)
      unfold posVert at hi
      dsimp only at hi
      rw [s.perm.symm_apply_apply] at hi
      simp only [lt_irrefl, ↓reduceIte, hlt] at hi
      omega
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact haux k₁ k₂ h hlt
    · exact haux k₂ k₁ h.symm hgt
  have horthVert_inj : ∀ (q : OrthSimplex p n), Function.Injective (orthVert q) := by
    intro q k₁ k₂ h
    refine hposVert_inj q.2 ?_
    ext i; have hi := congrFun h i; unfold orthVert at hi
    by_cases hlt : i.val < p
    · rw [dite_eq_left hlt, dite_eq_left hlt] at hi
      cases hq : q.1 ⟨i.val, hlt⟩ <;> simp [hq] at hi <;> exact hi
    · rw [dite_eq_right hlt, dite_eq_right hlt] at hi
      exact_mod_cast hi
  have horthPair_not_bdry : ∀ (q : OrthSimplex p n) (k : Fin (p + 2)),
      ¬IsOrthBdry q k → ¬IsOrthBdry (orthPair q k).1 (orthPair q k).2 := by
    intro q k hint
    unfold orthPair
    by_cases h : k.val = p + 1 ∧ (q.2.cube (q.2.perm (Fin.last p))).val = 0 ∧
        (q.2.perm (Fin.last p)).val < p
    · rw [dite_eq_left h]; dsimp only
      unfold IsOrthBdry; exact hint
    · rw [dite_eq_right h]; dsimp only
      have hnot_pos : ¬IsPosBdry q.2 k := by
        intro hb; apply hint
        rcases hb with h0 | ⟨hk, hc⟩
        · exact Or.inl h0
        · have hlast : q.2.perm (Fin.last p) = Fin.last p :=
            Fin.ext (by
              have := (q.2.perm (Fin.last p)).isLt
              have hge : ¬(q.2.perm (Fin.last p)).val < p := fun hlt => h ⟨hk, hc, hlt⟩
              change (q.2.perm (Fin.last p)).val = p; omega)
          exact Or.inr ⟨hk, hlast, hlast ▸ hc⟩
      have hnp := posPair_not_bdry q.2 k hnot_pos
      rintro (h0 | ⟨hk, hlast, hc⟩)
      · exact hnp (Or.inl h0)
      · exact hnp (Or.inr ⟨hk, by rw [hlast]; exact hc⟩)
  have horthPair_facetSet : ∀ (q : OrthSimplex p n) (k : Fin (p + 2)),
      ¬IsOrthBdry q k →
      Set.range (fun j : Fin (p + 1) => orthVert (orthPair q k).1 ((orthPair q k).2.succAbove j)) =
      Set.range (fun j : Fin (p + 1) => orthVert q (k.succAbove j)) := by
    intro q k hint
    unfold orthPair
    by_cases h : k.val = p + 1 ∧ (q.2.cube (q.2.perm (Fin.last p))).val = 0 ∧
        (q.2.perm (Fin.last p)).val < p
    · rw [dite_eq_left h]; dsimp only
      have hv : ∀ j : Fin (p + 1),
          orthVert (Function.update q.1 ⟨(q.2.perm (Fin.last p)).val, h.2.2⟩
            (!q.1 ⟨(q.2.perm (Fin.last p)).val, h.2.2⟩), q.2) (k.succAbove j) =
          orthVert q (k.succAbove j) := fun j => by
        ext i; unfold orthVert
        by_cases hlt : i.val < p
        · rw [dite_eq_left hlt, dite_eq_left hlt]; dsimp only
          by_cases hi : (⟨i.val, hlt⟩ : Fin p) = ⟨(q.2.perm (Fin.last p)).val, h.2.2⟩
          · have hieq : i = q.2.perm (Fin.last p) := Fin.ext (by
              have := congrArg (fun x : Fin p => x.val) hi; exact this)
            have h0v : (posVert q.2 (k.succAbove j) i).val = 0 := by
              unfold posVert; dsimp only
              rw [show q.2.perm.symm i = Fin.last p by rw [hieq, q.2.perm.symm_apply_apply]]
              have hlt_j : (k.succAbove j).val < p + 1 := by
                have hne := k.succAbove_ne j
                have := (k.succAbove j).isLt
                have : (k.succAbove j).val ≠ p + 1 := fun hv' => hne (Fin.ext (by omega))
                omega
              rw [hieq, h.2.1]; simp [Fin.last, show ¬(p < (k.succAbove j).val) by omega]
            simp [hi, h0v]
          · simp [hi]
        · rw [dite_eq_right hlt, dite_eq_right hlt]
      simp_rw [hv]
    · rw [dite_eq_right h]; dsimp only
      have hnot_pos : ¬IsPosBdry q.2 k := by
        intro hb; apply hint
        rcases hb with h0 | ⟨hk, hc⟩
        · exact Or.inl h0
        · have hlast : q.2.perm (Fin.last p) = Fin.last p :=
            Fin.ext (by
              have := (q.2.perm (Fin.last p)).isLt
              have hge : ¬(q.2.perm (Fin.last p)).val < p := fun hlt => h ⟨hk, hc, hlt⟩
              change (q.2.perm (Fin.last p)).val = p; omega)
          exact Or.inr ⟨hk, hlast, hlast ▸ hc⟩
      have hfs := posPair_facetSet q.2 k hnot_pos
      let lift (w : Fin (p + 1) → Fin (n + 1)) : Fin (p + 1) → ℤ := fun i =>
        if hlt : i.val < p then if q.1 ⟨i.val, hlt⟩ then (w i).val else -((w i).val : ℤ)
        else (w i).val
      have h1 : Set.range (fun j => lift (posVert (posPair q.2 k).1 ((posPair q.2 k).2.succAbove j))) =
          lift '' posFacetSet (posPair q.2 k).1 (posPair q.2 k).2 :=
        Set.range_comp lift (fun j => posVert (posPair q.2 k).1 ((posPair q.2 k).2.succAbove j))
      have h2 : Set.range (fun j => lift (posVert q.2 (k.succAbove j))) =
          lift '' posFacetSet q.2 k :=
        Set.range_comp lift (fun j => posVert q.2 (k.succAbove j))
      change Set.range (fun j => lift (posVert (posPair q.2 k).1 ((posPair q.2 k).2.succAbove j))) =
        Set.range (fun j => lift (posVert q.2 (k.succAbove j)))
      rw [h1, h2, hfs]
  -- Partition `A` into interior facets `A_int` and boundary facets `A_bdry`.
  letI : ∀ (q : OrthSimplex p n) (k : Fin (p + 2)), Decidable (IsOrthBdry q k) :=
    fun q k => Classical.propDecidable (IsOrthBdry q k)
  let A : Finset (OrthSimplex p n × Fin (p + 2)) :=
    Finset.univ.filter fun p => IsCanonSimplex p.1 ∧ IsZeroFacet p.1 p.2
  let A_int : Finset (OrthSimplex p n × Fin (p + 2)) :=
    A.filter fun p => ¬IsOrthBdry p.1 p.2
  let A_bdry : Finset (OrthSimplex p n × Fin (p + 2)) :=
    A.filter fun p => IsOrthBdry p.1 p.2
  have hA_even : Even A.card := by
    let τ_sim (x : OrthSimplex p n × Fin (p + 2)) : OrthSimplex p n × Fin (p + 2) :=
      if h : ∃ k' : Fin (p + 2), k' ≠ x.2 ∧ IsZeroFacet x.1 k' then
        (x.1, Classical.choose h)
      else x
    have htwo_zf : ∀ (q : OrthSimplex p n) (k : Fin (p + 2)), IsZeroFacet q k →
        ∃ k₁ k₂ : Fin (p + 2), k₁ ≠ k₂ ∧ ∀ k' : Fin (p + 2), IsZeroFacet q k' ↔ k' = k₁ ∨ k' = k₂ := by
      intro q k hzf
      have hgen := hgen_of_free q (hfree_of_zero_simplex q ⟨k, hzf⟩)
      have hiff_ext : ∀ k' : Fin (p + 2), IsZeroFacet q k' ↔
          ∃ lam' : Fin (p + 2) → ℝ, (∀ j, 0 ≤ lam' j) ∧ ∑ j, lam' j = 1 ∧
            ∑ j, lam' j • gFull (orthVert q j) = 0 ∧ lam' k' = 0 := fun k' => by
        constructor
        · rintro ⟨lam, hnn, hsum, h0⟩
          let lam' : Fin (p + 2) → ℝ := fun j =>
            if hlt : j.val < k'.val then lam ⟨j.val, by omega⟩
            else if hgt : k'.val < j.val then lam ⟨j.val - 1, by omega⟩
            else 0
          have hlam'_sa : ∀ i : Fin (p + 1), lam' (k'.succAbove i) = lam i := fun i => by
            dsimp only [lam']
            by_cases hlt : i.castSucc < k'
            · rw [Fin.succAbove_of_castSucc_lt k' i hlt]
              change (if h : i.val < k'.val then lam ⟨i.val, _⟩ else _) = lam i
              rw [dite_eq_left (show i.val < k'.val from hlt)]
            · rw [Fin.succAbove_of_le_castSucc k' i (not_lt.mp hlt)]
              have hk_le : k'.val ≤ i.val := not_lt.mp hlt
              change (if h1 : i.val + 1 < k'.val then _ else if h2 : k'.val < i.val + 1 then lam ⟨i.val + 1 - 1, _⟩ else 0) = lam i
              rw [dite_eq_right (by omega), dite_eq_left (by omega)]
              congr 1
          have hlam'_k : lam' k' = 0 := by simp [lam']
          refine ⟨lam', fun j => ?_, ?_, ?_, hlam'_k⟩
          · dsimp only [lam']; split_ifs <;> [exact hnn _; exact hnn _; exact le_rfl]
          · rw [Fin.sum_univ_succAbove lam' k', hlam'_k, zero_add]
            simp_rw [hlam'_sa]; exact hsum
          · rw [Fin.sum_univ_succAbove (fun j => lam' j • gFull (orthVert q j)) k', hlam'_k, zero_smul, zero_add]
            simp_rw [hlam'_sa]; exact h0
        · rintro ⟨lam', hnn, hsum, h0, hk0⟩
          refine ⟨fun i => lam' (k'.succAbove i), fun i => hnn _, ?_, ?_⟩
          · rwa [Fin.sum_univ_succAbove lam' k', hk0, zero_add] at hsum
          · rwa [Fin.sum_univ_succAbove (fun j => lam' j • gFull (orthVert q j)) k', hk0, zero_smul, zero_add] at h0
      obtain ⟨k₁, k₂, hne12, hiff⟩ := hgen.exact_two_zero_facets (by
        obtain ⟨lam', hnn, hsum, h0, _⟩ := (hiff_ext k).mp hzf
        exact ⟨lam', hnn, hsum, h0⟩)
      exact ⟨k₁, k₂, hne12, fun k' => (hiff_ext k').trans (hiff k')⟩
    refine even_card_of_free_invol A τ_sim ?_ ?_ ?_
    · rintro ⟨q, k⟩ hx
      have ⟨hcan, hzf⟩ := (Finset.mem_filter.mp hx).2
      obtain ⟨k₁, k₂, hne12, hiff⟩ := htwo_zf q k hzf
      have hex : ∃ k' : Fin (p + 2), k' ≠ k ∧ IsZeroFacet q k' := by
        by_cases h1 : k = k₁
        · subst h1; exact ⟨k₂, hne12.symm, (hiff k₂).mpr (Or.inr rfl)⟩
        · have h2 : k = k₂ := ((hiff k).mp hzf).resolve_left h1
          subst h2; exact ⟨k₁, hne12, (hiff k₁).mpr (Or.inl rfl)⟩
      change τ_sim (q, k) ∈ A
      simp only [τ_sim, dif_pos hex]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcan, (Classical.choose_spec hex).2⟩
    · rintro ⟨q, k⟩ hx
      have ⟨_, hzf⟩ := (Finset.mem_filter.mp hx).2
      obtain ⟨k₁, k₂, hne12, hiff⟩ := htwo_zf q k hzf
      have huniq_pair : ∀ a b c : Fin (p + 2), IsZeroFacet q a → IsZeroFacet q b →
          IsZeroFacet q c → b ≠ a → c ≠ a → b = c := fun a b c ha hb hc hba hca => by
        rcases (hiff a).mp ha with rfl | rfl <;>
        rcases (hiff b).mp hb with rfl | rfl <;>
        rcases (hiff c).mp hc with rfl | rfl
        · exact absurd rfl hba
        · exact absurd rfl hba
        · exact absurd rfl hca
        · rfl
        · rfl
        · exact absurd rfl hca
        · exact absurd rfl hba
        · exact absurd rfl hba
      have hex1 : ∃ k' : Fin (p + 2), k' ≠ k ∧ IsZeroFacet q k' := by
        by_cases h1 : k = k₁
        · subst h1; exact ⟨k₂, hne12.symm, (hiff k₂).mpr (Or.inr rfl)⟩
        · have h2 : k = k₂ := ((hiff k).mp hzf).resolve_left h1
          subst h2; exact ⟨k₁, hne12, (hiff k₁).mpr (Or.inl rfl)⟩
      set k' := Classical.choose hex1
      have ⟨hne1, hzf1⟩ := Classical.choose_spec hex1
      have hex2 : ∃ k'' : Fin (p + 2), k'' ≠ k' ∧ IsZeroFacet q k'' := ⟨k, hne1.symm, hzf⟩
      change τ_sim (τ_sim (q, k)) = (q, k)
      simp only [τ_sim, dif_pos hex1]
      rw [dif_pos hex2]
      exact Prod.ext rfl (huniq_pair k' (Classical.choose hex2) k hzf1 (Classical.choose_spec hex2).2
        hzf (Classical.choose_spec hex2).1 hne1.symm)
    · rintro ⟨q, k⟩ hx
      have ⟨_, hzf⟩ := (Finset.mem_filter.mp hx).2
      obtain ⟨k₁, k₂, hne12, hiff⟩ := htwo_zf q k hzf
      have hex1 : ∃ k' : Fin (p + 2), k' ≠ k ∧ IsZeroFacet q k' := by
        by_cases h1 : k = k₁
        · subst h1; exact ⟨k₂, hne12.symm, (hiff k₂).mpr (Or.inr rfl)⟩
        · have h2 : k = k₂ := ((hiff k).mp hzf).resolve_left h1
          subst h2; exact ⟨k₁, hne12, (hiff k₁).mpr (Or.inl rfl)⟩
      simp only [τ_sim, dif_pos hex1]; intro h
      exact (Classical.choose_spec hex1).1 (congrArg Prod.snd h)
  -- Interior pairing `τ_ext` on `A_int`.
  let τ_ext (x : OrthSimplex p n × Fin (p + 2)) : OrthSimplex p n × Fin (p + 2) :=
    let y := orthPair x.1 x.2
    (actOrthSimplex (signOfVert (orthVert y.1 0)) y.1, y.2)
  have hA_int_even : Even A_int.card := by
    refine even_card_of_free_invol A_int τ_ext ?_ ?_ ?_
    · rintro ⟨q, k⟩ hx
      have hxA := (Finset.mem_filter.mp hx).1
      have hint := (Finset.mem_filter.mp hx).2
      have hzf := (Finset.mem_filter.mp hxA).2.2
      set y := orthPair q k
      have hy_zf : IsZeroFacet y.1 y.2 := by
        obtain ⟨lam, hnn, hsum, h0⟩ := hzf
        have hfs := horthPair_facetSet q k hint
        have hex : ∀ j : Fin (p + 1), ∃ i : Fin (p + 1),
            orthVert q (k.succAbove j) = orthVert y.1 (y.2.succAbove i) := fun j => by
          have hm : orthVert q (k.succAbove j) ∈
              Set.range (fun i : Fin (p + 1) => orthVert y.1 (y.2.succAbove i)) := by
            rw [hfs]; exact ⟨j, rfl⟩
          rcases hm with ⟨i, hi⟩; exact ⟨i, hi.symm⟩
        let φ (j : Fin (p + 1)) : Fin (p + 1) := Classical.choose (hex j)
        have hφ_eq : ∀ j, orthVert y.1 (y.2.succAbove (φ j)) = orthVert q (k.succAbove j) :=
          fun j => (Classical.choose_spec (hex j)).symm
        have hφ_inj : Function.Injective φ := fun j₁ j₂ h =>
          Fin.succAbove_right_injective (horthVert_inj q (by rw [← hφ_eq j₁, ← hφ_eq j₂, h]))
        let σ : Equiv.Perm (Fin (p + 1)) := Equiv.ofBijective φ (Finite.injective_iff_bijective.mp hφ_inj)
        refine ⟨fun i => lam (σ.symm i), fun i => hnn _, ?_, ?_⟩
        · simpa using Equiv.sum_comp σ.symm lam |>.trans hsum
        · have heq := Equiv.sum_comp σ (fun i => lam (σ.symm i) • gFull (orthVert y.1 (y.2.succAbove i)))
          rw [← heq]
          simp_rw [Equiv.symm_apply_apply]
          change ∑ j, lam j • gFull (orthVert y.1 (y.2.succAbove (φ j))) = 0
          simp_rw [hφ_eq]; exact h0
      have hy_free : AllRowsNonzero (orthVert y.1 0) :=
        hfree_of_zero_simplex y.1 ⟨y.2, hy_zf⟩ 0
      have hy_can := isCanonSimplex_act_signOfVert y.1 hy_free
      have hy_int : ¬IsOrthBdry y.1 y.2 := horthPair_not_bdry q k hint
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy_can,
        (hzf_equiv _ _ _).mpr hy_zf⟩, ?_⟩
      rwa [isOrthBdry_actOrthSimplex]
    · rintro ⟨q, k⟩ hx
      have hxA := (Finset.mem_filter.mp hx).1
      have hint := (Finset.mem_filter.mp hx).2
      have hcan := (Finset.mem_filter.mp hxA).2.1
      have hzf := (Finset.mem_filter.mp hxA).2.2
      set y := orthPair q k
      set s := signOfVert (orthVert y.1 0)
      have hy_int : ¬IsOrthBdry y.1 y.2 := horthPair_not_bdry q k hint
      dsimp only [τ_ext]
      rw [orthPair_actOrthSimplex s y.1 y.2 hy_int, orthPair_invol q k hint,
        orthVert_actOrthSimplex, signOfVert_reflectGrid s (hfree_of_zero_simplex q ⟨k, hzf⟩ 0),
        hcan]
      have hbeq : (fun i => s i == true) = s := by ext i; cases s i <;> rfl
      rw [hbeq, actOrthSimplex_self]
    · rintro ⟨q, k⟩ hx heq
      have hxA := (Finset.mem_filter.mp hx).1
      have hint := (Finset.mem_filter.mp hx).2
      have hzf := (Finset.mem_filter.mp hxA).2.2
      set y := orthPair q k
      set s := signOfVert (orthVert y.1 0)
      have hpair : orthPair q k = (actOrthSimplex s q, k) := by
        have h1 : actOrthSimplex s y.1 = q := congrArg Prod.fst heq
        have h2 : y.2 = k := congrArg Prod.snd heq
        exact Prod.ext (by show y.1 = actOrthSimplex s q; rw [← h1, actOrthSimplex_self]) h2
      exact orthPair_not_same_orbit q k hint (hfree_of_zero_simplex q ⟨k, hzf⟩) s hpair
  -- Finally, `A_bdry.card = 1` (unique canonical bottom zero-facet `f_0`)!
  have hA_bdry_card : A_bdry.card = 1 := by
    let c0 : Fin (p + 1) → Fin n := fun α =>
      if hlt : α.val < p then
        if lowRow ⟨α.val, hlt⟩ = lowCol ⟨α.val, hlt⟩ then ⟨m, by show m < Rb * m; nlinarith [hRb_ge3, hm_pos]⟩
        else ⟨0, hn_pos⟩
      else ⟨0, hn_pos⟩
    let q0 : OrthSimplex p n := (fun _ => true, ⟨c0, Equiv.refl _⟩)
    let x0 : OrthSimplex p n × Fin (p + 2) := (q0, Fin.last (p + 1))
    -- Basic bounds for `m ≥ 64 p²`:
    have hp1_r : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_pos
    have hsqp_le : Real.sqrt p ≤ (p : ℝ) := by
      have hp_sq : (p : ℝ) ≤ (p : ℝ) ^ 2 := by nlinarith [hp1_r]
      calc Real.sqrt (p : ℝ) ≤ Real.sqrt ((p : ℝ) ^ 2) := Real.sqrt_le_sqrt hp_sq
        _ = (p : ℝ) := Real.sqrt_sq (by linarith)
    have hph_64 : (p : ℝ) * h ≤ 1 / (64 * (p : ℝ)) := by
      simp only [h]; rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have : (64 * (p : ℝ) ^ 2) ≤ (m : ℝ) := by exact_mod_cast hm_p
      nlinarith
    have hsqph_64 : Real.sqrt p * h ≤ 1 / 64 := by
      have h1 : Real.sqrt p * h ≤ (p : ℝ) * h := mul_le_mul_of_nonneg_right hsqp_le hh_pos.le
      have h2 : 1 / (64 * (p : ℝ)) ≤ 1 / 64 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      linarith
    have heVec_128 : euclNorm eVec ≤ 1 / 128 := by linarith [heVec_norm, hsqph_64]
    have hdVec_diff : euclNorm (dVec - packSym (1 : Matrix (Fin N) (Fin N) ℝ)) ≤ 1 / 128 := by
      have hsq : euclNormSq (dVec - packSym (1 : Matrix (Fin N) (Fin N) ℝ)) ≤
          (p : ℝ) * (h / 2) ^ 2 := by
        unfold euclNormSq
        calc ∑ α : Fin p, (dVec α - packSym (1 : Matrix (Fin N) (Fin N) ℝ) α) ^ 2
            ≤ ∑ _α : Fin p, (h / 2) ^ 2 := Finset.sum_le_sum fun α _ => by
              unfold dVec packSym Dmat
              by_cases heq : lowRow α = lowCol α
              · simp only [heq, Matrix.diagonal_apply_eq]
                rw [show (1 : Matrix (Fin N) (Fin N) ℝ) (lowRow α) (lowCol α) = 1 by rw [heq]; exact Matrix.one_apply_eq _]
                have h0 := hfrac_pos ((lowIdxEquiv N).symm ⟨(lowCol α, lowCol α), le_rfl⟩)
                have h1 := hfrac_lt_half ((lowIdxEquiv N).symm ⟨(lowCol α, lowCol α), le_rfl⟩)
                change (d (lowCol α) - 1) ^ 2 ≤ (h / 2) ^ 2
                have hd_sub : d (lowCol α) - 1 =
                    h * frac ((lowIdxEquiv N).symm ⟨(lowCol α, lowCol α), le_rfl⟩) := by
                  dsimp only [d]; ring
                rw [hd_sub, mul_pow]
                have hf2 : frac ((lowIdxEquiv N).symm ⟨(lowCol α, lowCol α), le_rfl⟩) ^ 2 ≤ (1 / 2) ^ 2 := by
                  nlinarith [h0, h1]
                nlinarith [sq_nonneg h]
              · simp [Matrix.diagonal_apply_ne _ heq, Matrix.one_apply_ne (α := ℝ) heq, sq_nonneg]
          _ = (p : ℝ) * (h / 2) ^ 2 := by simp
      unfold euclNorm
      calc Real.sqrt (euclNormSq _)
          ≤ Real.sqrt ((p : ℝ) * (h / 2) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = Real.sqrt p * (h / 2) := by
            rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (by linarith)]
        _ ≤ 1 / 128 := by linarith [hsqph_64]
    -- Helper: `actLow` preserves `euclNorm` and `b0Vec = dVec + eVec`.
    have hact_norm : ∀ (s : Fin N → Bool) (u : Fin p → ℝ), euclNorm (actLow s u) = euclNorm u :=
      fun s u => by
        unfold euclNorm euclNormSq; congr 1
        refine Finset.sum_congr rfl fun α _ => ?_
        dsimp only [actLow, boolSign]; cases s (lowRow α) <;> norm_num
    have hact_sub : ∀ (s : Fin N → Bool) (u w : Fin p → ℝ),
        actLow s (u - w) = actLow s u - actLow s w := fun s u w => by
      ext α; simp [actLow, mul_sub]
    have hact_self : ∀ (s : Fin N → Bool) (u : Fin p → ℝ), actLow s (actLow s u) = u :=
      fun s u => by ext α; unfold actLow boolSign; cases s (lowRow α) <;> simp
    have hneg_norm : ∀ (u w : Fin p → ℝ), euclNorm (u - w) = euclNorm (w - u) := fun u w => by
      have : u - w = (-1 : ℝ) • (w - u) := by ext α; simp
      rw [this, euclNorm_smul]; simp
    have hsum_norm : ∀ {m' : ℕ} (S : Finset (Fin m')) (f : Fin m' → Fin p → ℝ),
        euclNorm (∑ j ∈ S, f j) ≤ ∑ j ∈ S, euclNorm (f j) := fun S f => by
      classical
      induction S using Finset.induction_on with
      | empty => simp [euclNorm, euclNormSq]
      | @insert a t ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        exact (euclNorm_add_le _ _).trans (add_le_add le_rfl ih)
    have hcoord_le : ∀ (u : Fin p → ℝ) (α : Fin p), |u α| ≤ euclNorm u := fun u α => by
      have := Finset.single_le_sum (f := fun β : Fin p => u β ^ 2) (fun _ _ => sq_nonneg _)
        (Finset.mem_univ α)
      have hsq := Real.sqrt_le_sqrt this
      rwa [Real.sqrt_sq_eq_abs] at hsq
    -- Helper: diameter bound on any simplex facet `‖v_j - v_k‖ ≤ √p * h`.
    have hfacet_diam : ∀ (q : OrthSimplex p n) (j₁ j₂ : Fin (p + 2)),
        (gridPt (orthVert q j₁)).2 = 0 → (gridPt (orthVert q j₂)).2 = 0 →
        euclNorm ((gridPt (orthVert q j₁)).1 - (gridPt (orthVert q j₂)).1) ≤ Real.sqrt p * h := by
      intro q j₁ j₂ _ _
      have hsq : euclNormSq ((gridPt (orthVert q j₁)).1 - (gridPt (orthVert q j₂)).1) ≤
          (p : ℝ) * h ^ 2 := by
        unfold euclNormSq
        calc ∑ α : Fin p, ((gridPt (orthVert q j₁)).1 α - (gridPt (orthVert q j₂)).1 α) ^ 2
            ≤ ∑ _α : Fin p, h ^ 2 := Finset.sum_le_sum fun α _ => by
              dsimp only [gridPt]; unfold orthVert
              rw [dite_eq_left α.isLt, dite_eq_left α.isLt]
              have hstep : |((posVert q.2 j₁ ⟨α.val, Nat.lt_succ_of_lt α.isLt⟩).val : ℝ) -
                  ((posVert q.2 j₂ ⟨α.val, Nat.lt_succ_of_lt α.isLt⟩).val : ℝ)| ≤ 1 := by
                unfold posVert; dsimp only
                set i1 : ℝ := if (q.2.perm.symm ⟨α.val, Nat.lt_succ_of_lt α.isLt⟩).val < j₁.val then 1 else 0
                set i2 : ℝ := if (q.2.perm.symm ⟨α.val, Nat.lt_succ_of_lt α.isLt⟩).val < j₂.val then 1 else 0
                have h1l : 0 ≤ i1 := by dsimp only [i1]; split_ifs <;> norm_num
                have h1u : i1 ≤ 1 := by dsimp only [i1]; split_ifs <;> norm_num
                have h2l : 0 ≤ i2 := by dsimp only [i2]; split_ifs <;> norm_num
                have h2u : i2 ≤ 1 := by dsimp only [i2]; split_ifs <;> norm_num
                push_cast; rw [abs_le]; constructor <;> linarith
              set a1 : ℝ := ((posVert q.2 j₁ ⟨α.val, Nat.lt_succ_of_lt α.isLt⟩).val : ℝ)
              set a2 : ℝ := ((posVert q.2 j₂ ⟨α.val, Nat.lt_succ_of_lt α.isLt⟩).val : ℝ)
              have hdiff : |(if q.1 α = true then (a1 : ℝ) else -a1) * h -
                  (if q.1 α = true then (a2 : ℝ) else -a2) * h| ≤ h := by
                rw [show (if q.1 α = true then a1 else -a1) * h - (if q.1 α = true then a2 else -a2) * h =
                  (if q.1 α = true then (1 : ℝ) else -1) * (a1 - a2) * h by cases q.1 α <;> simp <;> ring]
                rw [abs_mul, abs_mul, abs_of_pos hh_pos,
                  show |(if q.1 α = true then (1 : ℝ) else -1)| = 1 by cases q.1 α <;> norm_num, one_mul]
                exact mul_le_of_le_one_left hh_pos.le hstep
              have hsq' : ((if q.1 α = true then a1 else -a1) * h -
                  (if q.1 α = true then a2 else -a2) * h) ^ 2 ≤ h ^ 2 := by
                rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hdiff 2
              simpa [a1, a2] using hsq'
          _ = (p : ℝ) * h ^ 2 := by simp
      unfold euclNorm
      calc Real.sqrt (euclNormSq _) ≤ Real.sqrt ((p : ℝ) * h ^ 2) := Real.sqrt_le_sqrt hsq
        _ = Real.sqrt p * h := by rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hh_pos.le]
    -- Helper: `F0(x) = L_D(x - b0Vec) - packSym((x - b0Vec)(x - b0Vec)ᵀ)` for `‖x - dVec‖ ≤ 1/4`.
    have hd_pos : ∀ i, 0 < d i := fun i => by linarith [hd_ge1 i]
    have hF0_expand : ∀ x : Fin p → ℝ, euclNorm (x - dVec) ≤ 1 / 4 →
        F0 x = diagLinEquiv d hd_pos (x - b0Vec) -
          packSym (unpackLow (x - b0Vec) * (unpackLow (x - b0Vec))ᵀ) := by
      intro x hx
      rw [hF0_near x hx, diagLinEquiv_apply]
      have hxe : x - eVec = dVec + (x - b0Vec) := by rw [hb0_eq]; abel
      rw [hxe, show unpackLow (dVec + (x - b0Vec)) = Dmat + unpackLow (x - b0Vec) by
        rw [unpackLow_add]; congr 1; ext i j; unfold unpackLow dVec packSym Dmat; dsimp only [Matrix.of_apply]
        by_cases hji : j ≤ i
        · rw [dite_eq_left hji]
          have hr : lowRow ((lowIdxEquiv N).symm ⟨(i, j), hji⟩) = i := by unfold lowRow; simp
          have hc : lowCol ((lowIdxEquiv N).symm ⟨(i, j), hji⟩) = j := by unfold lowCol; simp
          rw [hr, hc]
        · rw [dite_eq_right hji]; exact (Matrix.diagonal_apply_ne d (by intro h; exact hji h.symm.le)).symm]
      have hDt : Dmatᵀ = Dmat := Matrix.diagonal_transpose d
      have hmul : Dsq - (Dmat + unpackLow (x - b0Vec)) * (Dmat + unpackLow (x - b0Vec))ᵀ =
          -(unpackLow (x - b0Vec) * Dmat + Dmat * (unpackLow (x - b0Vec))ᵀ) -
            unpackLow (x - b0Vec) * (unpackLow (x - b0Vec))ᵀ := by
        unfold Dsq
        rw [Matrix.transpose_add, hDt, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
        abel
      rw [hmul]; ext α; unfold packSym; simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.add_apply, Pi.sub_apply]; ring
    have hquad_norm : ∀ y : Fin p → ℝ,
        euclNorm (packSym (unpackLow y * (unpackLow y)ᵀ)) ≤ euclNorm y ^ 2 := fun y => by
      refine (euclNorm_packSym_le _).trans ?_
      have hsq := rectFrobNormSq_mul_le (unpackLow y) (unpackLow y)ᵀ
      rw [rectFrobNormSq_eq_frobNormSq, rectFrobNormSq_eq_frobNormSq,
        rectFrobNormSq_eq_frobNormSq] at hsq
      have hYt : frobNormSq (unpackLow y)ᵀ = frobNormSq (unpackLow y) := by
        rw [frobNormSq_eq_sum, frobNormSq_eq_sum]; simp_rw [Matrix.transpose_apply]; exact Finset.sum_comm
      rw [hYt, frobNormSq_unpackLow] at hsq
      unfold frobNorm euclNorm
      calc Real.sqrt (frobNormSq (unpackLow y * (unpackLow y)ᵀ))
          ≤ Real.sqrt (euclNormSq y * euclNormSq y) := Real.sqrt_le_sqrt hsq
        _ = euclNormSq y := by rw [← sq, Real.sqrt_sq (euclNormSq_nonneg _)]
        _ = Real.sqrt (euclNormSq y) ^ 2 := (Real.sq_sqrt (euclNormSq_nonneg _)).symm
    -- Helper: `q0` bottom facet vertex coordinates `v0 j α = h * (c0 α + [α < j])`.
    have hv0_eq : ∀ (j : Fin (p + 1)) (α : Fin p),
        (gridPt (orthVert q0 ((Fin.last (p + 1)).succAbove j))).1 α =
          h * ((c0 ⟨α.val, Nat.lt_succ_of_lt α.isLt⟩).val + if α.val < j.val then 1 else 0) := by
      intro j α; dsimp only [gridPt]; unfold orthVert
      rw [dite_eq_left α.isLt]; simp only [q0, ↓reduceIte]
      unfold posVert; simp [Fin.succAbove_last]; ring
    have hv0_t0 : ∀ j : Fin (p + 1),
        (gridPt (orthVert q0 ((Fin.last (p + 1)).succAbove j))).2 = 0 := by
      intro j; dsimp only [gridPt]; unfold orthVert; dsimp only [Fin.val_last]
      rw [dite_eq_right (lt_irrefl p)]; unfold posVert
      simp [q0, c0, Fin.succAbove_last, show ¬(p < j.val) by omega]
    have hb0_coord : ∀ α : Fin p,
        b0Vec α = h * ((c0 ⟨α.val, Nat.lt_succ_of_lt α.isLt⟩).val + frac α) := by
      intro α; unfold b0Vec c0; rw [dite_eq_left α.isLt]
      by_cases heq : lowRow α = lowCol α
      · rw [if_pos heq, if_pos heq]; dsimp only
        have hmh : (m : ℝ) * h = 1 := by simp only [h, one_div]; exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hm_pos.ne')
        ring_nf; linarith [hmh]
      · rw [if_neg heq, if_neg heq]; dsimp only; ring
    have hfrac_mono : ∀ α β : Fin p, α.val < β.val → frac β + 1 / (2 * (p : ℝ)) ≤ frac α := by
      intro α β hlt; unfold frac
      have h1 : (α.val : ℝ) + 1 ≤ (β.val : ℝ) := by exact_mod_cast hlt
      rw [← add_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hcard_eq : A_bdry = {x0} := by
      ext ⟨q, k⟩; simp only [Finset.mem_singleton]
      constructor
      · intro hmem
        have ⟨hxA, hbdry⟩ := Finset.mem_filter.mp hmem
        have ⟨_, hcan, hzf⟩ := Finset.mem_filter.mp hxA
        have hbot : k.val = p + 1 ∧ q.2.perm (Fin.last p) = Fin.last p ∧ (q.2.cube (Fin.last p)).val = 0 := by
          by_contra hnot; exact hno_bdry_not_bot q k hbdry hnot hzf
        have hfree_q := hfree_of_zero_simplex q ⟨k, hzf⟩
        have hkl : k = Fin.last (p + 1) := Fin.ext hbot.1
        subst hkl
        obtain ⟨lam, hnn, hsum, h0⟩ := hzf
        have hvt0 : ∀ j : Fin (p + 1),
            (gridPt (orthVert q ((Fin.last (p + 1)).succAbove j))).2 = 0 := by
          intro j; dsimp only [gridPt]; unfold orthVert; dsimp only [Fin.val_last]
          rw [dite_eq_right (lt_irrefl p)]; unfold posVert
          have hsymm : q.2.perm.symm (Fin.last p) = Fin.last p := by
            rw [← hbot.2.1, q.2.perm.symm_apply_apply]; exact hbot.2.1.symm
          simp [hsymm, hbot.2.2, Fin.succAbove_last, show ¬(p < j.val) by omega]
        -- Step 1: Some `s ∈ 𝒢` brings vertex `0` within `1/8` of `actLow s (packSym 1)`.
        have hs_near : ∃ s : Fin N → Bool,
            euclNorm ((gridPt (orthVert q ((Fin.last (p + 1)).succAbove 0))).1 -
              actLow s (packSym (1 : Matrix (Fin N) (Fin N) ℝ))) < 1 / 8 := by
          by_contra hfar; push Not at hfar
          have hmem_bb : (gridPt (orthVert q ((Fin.last (p + 1)).succAbove 0))).1 ∈ badBot :=
            ⟨(hgridPt_mem q _).1, hfar⟩
          have hlb := hδ_bot _ hmem_bb
          exact hno_zero_conv q (Fin.last (p + 1)).succAbove lam hnn hsum
            ⟨0, by
              have : H0 (gridPt (orthVert q ((Fin.last (p + 1)).succAbove 0))).1
                  (gridPt (orthVert q ((Fin.last (p + 1)).succAbove 0))).2 =
                  packSym (1 - unpackLow (gridPt (orthVert q ((Fin.last (p + 1)).succAbove 0))).1 *
                    (unpackLow (gridPt (orthVert q ((Fin.last (p + 1)).succAbove 0))).1)ᵀ) := by
                rw [hvt0 0]; simp [H0]
              rw [this]; exact (min_le_right δ δ_bot).trans hlb⟩ h0
        obtain ⟨s, hs⟩ := hs_near
        -- Step 2: Shift by `s` so every vertex of `q' = s • q` lies within `1/4` of `dVec`.
        set q' : OrthSimplex p n := actOrthSimplex s q
        let v (j : Fin (p + 1)) : Fin p → ℝ :=
          (gridPt (orthVert q' ((Fin.last (p + 1)).succAbove j))).1
        let xs : Fin p → ℝ := ∑ j : Fin (p + 1), lam j • v j
        have hvt0' : ∀ j : Fin (p + 1),
            (gridPt (orthVert q' ((Fin.last (p + 1)).succAbove j))).2 = 0 := fun j => by
          rw [orthVert_actOrthSimplex, hgridPt_equiv]; exact hvt0 j
        have hv_near : ∀ j : Fin (p + 1), euclNorm (v j - dVec) ≤ 1 / 4 := fun j => by
          have hv0_d : euclNorm (v 0 - dVec) ≤ 1 / 8 + 1 / 128 := by
            have h1 : v 0 - packSym (1 : Matrix (Fin N) (Fin N) ℝ) =
                actLow s ((gridPt (orthVert q ((Fin.last (p + 1)).succAbove 0))).1 -
                  actLow s (packSym (1 : Matrix (Fin N) (Fin N) ℝ))) := by
              change (gridPt (orthVert (actOrthSimplex s q) _)).1 - _ = _
              rw [orthVert_actOrthSimplex, hgridPt_equiv]; dsimp only
              rw [hact_sub, hact_self]
            have h2 := euclNorm_add_le (v 0 - packSym (1 : Matrix (Fin N) (Fin N) ℝ))
              (packSym (1 : Matrix (Fin N) (Fin N) ℝ) - dVec)
            rw [sub_add_sub_cancel, h1, hact_norm, hneg_norm (packSym 1) dVec] at h2
            linarith
          have hdj := hfacet_diam q' ((Fin.last (p + 1)).succAbove j) ((Fin.last (p + 1)).succAbove 0)
            (hvt0' j) (hvt0' 0)
          have htri := euclNorm_add_le (v j - v 0) (v 0 - dVec)
          rw [sub_add_sub_cancel] at htri
          linarith [hsqph_64]
        have hxs_d : euclNorm (xs - dVec) ≤ 1 / 4 := by
          have heq : xs - dVec = ∑ j, lam j • (v j - dVec) := by
            dsimp only [xs]
            simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hsum, one_smul]
          rw [heq]
          calc euclNorm (∑ j, lam j • (v j - dVec))
              ≤ ∑ j, euclNorm (lam j • (v j - dVec)) := hsum_norm Finset.univ _
            _ = ∑ j, lam j * euclNorm (v j - dVec) :=
                Finset.sum_congr rfl fun j _ => by rw [euclNorm_smul, abs_of_nonneg (hnn j)]
            _ ≤ ∑ j, lam j * (1 / 4) :=
                Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hv_near j) (hnn j)
            _ = 1 / 4 := by rw [← Finset.sum_mul, hsum, one_mul]
        -- Step 3: 5-line a priori bound `‖xs - b0Vec‖ < h / (8 p)`.
        have hxs_b0_rough : euclNorm (xs - b0Vec) ≤ 1 / 4 - 1 / 64 := by
          have h1 : euclNorm (v 0 - dVec) ≤ 1 / 8 + 1 / 128 := by
            have h1' : v 0 - packSym (1 : Matrix (Fin N) (Fin N) ℝ) =
                actLow s ((gridPt (orthVert q ((Fin.last (p + 1)).succAbove 0))).1 -
                  actLow s (packSym (1 : Matrix (Fin N) (Fin N) ℝ))) := by
              change (gridPt (orthVert (actOrthSimplex s q) _)).1 - _ = _
              rw [orthVert_actOrthSimplex, hgridPt_equiv]; dsimp only
              rw [hact_sub, hact_self]
            have h2 := euclNorm_add_le (v 0 - packSym (1 : Matrix (Fin N) (Fin N) ℝ))
              (packSym (1 : Matrix (Fin N) (Fin N) ℝ) - dVec)
            rw [sub_add_sub_cancel, h1', hact_norm, hneg_norm (packSym 1) dVec] at h2
            linarith
          have hxs_v0 : euclNorm (xs - v 0) ≤ Real.sqrt p * h := by
            have heq : xs - v 0 = ∑ j, lam j • (v j - v 0) := by
              dsimp only [xs]
              simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hsum, one_smul]
            rw [heq]
            calc euclNorm (∑ j, lam j • (v j - v 0))
                ≤ ∑ j, euclNorm (lam j • (v j - v 0)) := hsum_norm Finset.univ _
              _ = ∑ j, lam j * euclNorm (v j - v 0) :=
                  Finset.sum_congr rfl fun j _ => by rw [euclNorm_smul, abs_of_nonneg (hnn j)]
              _ ≤ ∑ j, lam j * (Real.sqrt p * h) := Finset.sum_le_sum fun j _ =>
                  mul_le_mul_of_nonneg_left (hfacet_diam q' _ _ (hvt0' j) (hvt0' 0)) (hnn j)
              _ = Real.sqrt p * h := by rw [← Finset.sum_mul, hsum, one_mul]
          have ht1 := euclNorm_add_le (xs - v 0) (v 0 - dVec)
          rw [sub_add_sub_cancel] at ht1
          have ht2 := euclNorm_add_le (xs - dVec) (-eVec)
          have hsub : xs - dVec + -eVec = xs - b0Vec := by rw [hb0_eq]; abel
          rw [hsub, show -eVec = (-1 : ℝ) • eVec by ext α; simp, euclNorm_smul] at ht2
          simp only [abs_neg, abs_one, one_mul] at ht2
          linarith [hsqph_64, heVec_128]
        have hg0_s : ∑ j : Fin (p + 1), lam j • gFull (orthVert q' ((Fin.last (p + 1)).succAbove j)) = 0 := by
          ext α
          have hα := congrFun h0 α
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hα ⊢
          have ht : ∀ j, gFull (orthVert q' ((Fin.last (p + 1)).succAbove j)) α =
              (boolSign (s (lowRow α)) * boolSign (s (lowCol α))) *
                gFull (orthVert q ((Fin.last (p + 1)).succAbove j)) α := fun j => by
            rw [orthVert_actOrthSimplex, hgFull_equiv]; rfl
          simp_rw [ht, show ∀ j, lam j * (boolSign (s (lowRow α)) * boolSign (s (lowCol α)) *
              gFull (orthVert q ((Fin.last (p + 1)).succAbove j)) α) =
              (boolSign (s (lowRow α)) * boolSign (s (lowCol α))) *
              (lam j * gFull (orthVert q ((Fin.last (p + 1)).succAbove j)) α) from fun _ => by ring,
            ← Finset.mul_sum, hα, mul_zero]
        have hLD_eq : diagLinEquiv d hd_pos (xs - b0Vec) =
            ∑ j : Fin (p + 1), lam j •
              (packSym (unpackLow (v j - b0Vec) * (unpackLow (v j - b0Vec))ᵀ) -
               (gFull (orthVert q' ((Fin.last (p + 1)).succAbove j)) - F0 (v j))) := by
          have hlin : diagLinEquiv d hd_pos (xs - b0Vec) =
              ∑ j, lam j • diagLinEquiv d hd_pos (v j - b0Vec) := by
            have hsb : xs - b0Vec = ∑ j, lam j • (v j - b0Vec) := by
              dsimp only [xs]
              simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hsum, one_smul]
            rw [hsb, map_sum]; refine Finset.sum_congr rfl fun j _ => map_smul _ _ _
          rw [hlin]
          have hdiff : ∑ j : Fin (p + 1), lam j • diagLinEquiv d hd_pos (v j - b0Vec) -
              ∑ j, lam j • gFull (orthVert q' ((Fin.last (p + 1)).succAbove j)) =
              ∑ j, lam j • (packSym (unpackLow (v j - b0Vec) * (unpackLow (v j - b0Vec))ᵀ) -
                (gFull (orthVert q' ((Fin.last (p + 1)).succAbove j)) - F0 (v j))) := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [← smul_sub]; congr 1
            rw [hF0_expand (v j) (hv_near j)]; abel
          rwa [hg0_s, sub_zero] at hdiff
        have hxs_b0_lt : euclNorm (xs - b0Vec) < h / (8 * (p : ℝ)) := by
          have h1 : euclNorm (xs - b0Vec) ≤
              ∑ j, lam j * (euclNorm (v j - b0Vec) ^ 2 + Real.sqrt p * ε) := by
            calc euclNorm (xs - b0Vec)
                ≤ euclNorm (diagLinEquiv d hd_pos (xs - b0Vec)) := euclNorm_diagLinEquiv_ge d hd_ge1 _
              _ = euclNorm (∑ j, lam j •
                    (packSym (unpackLow (v j - b0Vec) * (unpackLow (v j - b0Vec))ᵀ) -
                     (gFull (orthVert q' ((Fin.last (p + 1)).succAbove j)) - F0 (v j)))) := by
                  rw [hLD_eq]
              _ ≤ ∑ j, euclNorm (lam j • _) := hsum_norm Finset.univ _
              _ = ∑ j, lam j * euclNorm (packSym (unpackLow (v j - b0Vec) * (unpackLow (v j - b0Vec))ᵀ) -
                    (gFull (orthVert q' ((Fin.last (p + 1)).succAbove j)) - F0 (v j))) :=
                  Finset.sum_congr rfl fun j _ => by rw [euclNorm_smul, abs_of_nonneg (hnn j)]
              _ ≤ ∑ j, lam j * (euclNorm (v j - b0Vec) ^ 2 + Real.sqrt p * ε) := by
                  refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (hnn j)
                  have ht := euclNorm_add_le
                    (packSym (unpackLow (v j - b0Vec) * (unpackLow (v j - b0Vec))ᵀ))
                    (-(gFull (orthVert q' ((Fin.last (p + 1)).succAbove j)) - F0 (v j)))
                  rw [show ∀ u w : Fin p → ℝ, u + -w = u - w from fun _ _ => sub_eq_add_neg _ _,
                    show ∀ w : Fin p → ℝ, euclNorm (-w) = euclNorm w from fun w => by
                      have : -w = (-1 : ℝ) • w := by ext α; simp
                      rw [this, euclNorm_smul]; simp] at ht
                  have herr := hgFull_err (orthVert q' ((Fin.last (p + 1)).succAbove j))
                  have hF0_eq : H (gridPt (orthVert q' ((Fin.last (p + 1)).succAbove j))).1
                      (gridPt (orthVert q' ((Fin.last (p + 1)).succAbove j))).2 = F0 (v j) := by
                    rw [hvt0' j]; simp [H, v]
                  rw [hF0_eq] at herr
                  linarith [hquad_norm (v j - b0Vec)]
          have h2 : ∑ j, lam j * (euclNorm (v j - b0Vec) ^ 2 + Real.sqrt p * ε) ≤
              2 * euclNorm (xs - b0Vec) ^ 2 + 2 * (p : ℝ) * h ^ 2 + Real.sqrt p * ε := by
            have hvj_sq : ∀ j, euclNorm (v j - b0Vec) ^ 2 ≤
                2 * euclNorm (xs - b0Vec) ^ 2 + 2 * (p : ℝ) * h ^ 2 := fun j => by
              have hv_xs : euclNorm (v j - xs) ≤ Real.sqrt p * h := by
                have heq : v j - xs = ∑ i, lam i • (v j - v i) := by
                  dsimp only [xs]
                  simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hsum, one_smul]
                rw [heq]
                calc euclNorm (∑ i, lam i • (v j - v i))
                    ≤ ∑ i, euclNorm (lam i • (v j - v i)) := hsum_norm Finset.univ _
                  _ = ∑ i, lam i * euclNorm (v j - v i) :=
                      Finset.sum_congr rfl fun i _ => by rw [euclNorm_smul, abs_of_nonneg (hnn i)]
                  _ ≤ ∑ i, lam i * (Real.sqrt p * h) := Finset.sum_le_sum fun i _ =>
                      mul_le_mul_of_nonneg_left (hfacet_diam q' _ _ (hvt0' j) (hvt0' i)) (hnn i)
                  _ = Real.sqrt p * h := by rw [← Finset.sum_mul, hsum, one_mul]
              have ht := euclNorm_add_le (v j - xs) (xs - b0Vec)
              rw [sub_add_sub_cancel] at ht
              have hsq_p : (Real.sqrt p * h) ^ 2 = (p : ℝ) * h ^ 2 := by
                rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
              have hsq1 : euclNorm (v j - b0Vec) ^ 2 ≤ (euclNorm (v j - xs) + euclNorm (xs - b0Vec)) ^ 2 :=
                pow_le_pow_left₀ (euclNorm_nonneg _) ht 2
              have hsq2 : (euclNorm (v j - xs) + euclNorm (xs - b0Vec)) ^ 2 ≤
                  2 * euclNorm (v j - xs) ^ 2 + 2 * euclNorm (xs - b0Vec) ^ 2 := by
                nlinarith [sq_nonneg (euclNorm (v j - xs) - euclNorm (xs - b0Vec))]
              have hsq3 : euclNorm (v j - xs) ^ 2 ≤ (p : ℝ) * h ^ 2 := by
                rw [← hsq_p]; exact pow_le_pow_left₀ (euclNorm_nonneg _) hv_xs 2
              linarith
            calc _ ≤ ∑ j, lam j * (2 * euclNorm (xs - b0Vec) ^ 2 + 2 * (p : ℝ) * h ^ 2 +
                    Real.sqrt p * ε) := Finset.sum_le_sum fun j _ =>
                  mul_le_mul_of_nonneg_left (by linarith [hvj_sq j]) (hnn j)
              _ = _ := by rw [← Finset.sum_mul, hsum, one_mul]
          have hlin : euclNorm (xs - b0Vec) ≤ 4 * (p : ℝ) * h ^ 2 + 2 * (Real.sqrt p * ε) := by
            have : 2 * euclNorm (xs - b0Vec) ^ 2 ≤ (1 / 2) * euclNorm (xs - b0Vec) := by
              nlinarith [euclNorm_nonneg (xs - b0Vec), hxs_b0_rough]
            linarith
          have hph2 : 4 * (p : ℝ) * h ^ 2 ≤ h / (16 * (p : ℝ)) := by
            have hm1 : 4 * ((p : ℝ) * h) * h ≤ 4 * (1 / (64 * (p : ℝ))) * h :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hph_64 (by norm_num)) hh_pos.le
            have hL : 4 * (p : ℝ) * h ^ 2 = 4 * ((p : ℝ) * h) * h := by ring
            have hR : 4 * (1 / (64 * (p : ℝ))) * h = h / (16 * (p : ℝ)) := by
              have hp0 : (p : ℝ) ≠ 0 := by linarith [hp1_r]
              field_simp [hp0]; ring
            linarith
          have hpe : 2 * (Real.sqrt p * ε) ≤ h / (32 * (p : ℝ)) := by
            have hm1 : 2 * (Real.sqrt p * ε) ≤ 2 * (h / (64 * (p : ℝ))) :=
              mul_le_mul_of_nonneg_left hsqp_ε_h (by norm_num)
            have hR : 2 * (h / (64 * (p : ℝ))) = h / (32 * (p : ℝ)) := by
              have hp0 : (p : ℝ) ≠ 0 := by linarith [hp1_r]
              field_simp [hp0]; ring
            linarith
          have hsum_h : h / (16 * (p : ℝ)) + h / (32 * (p : ℝ)) < h / (8 * (p : ℝ)) := by
            have hp0 : (p : ℝ) ≠ 0 := by linarith [hp1_r]
            have hpos_h : 0 < h / (32 * (p : ℝ)) := by positivity
            have h1 : h / (16 * (p : ℝ)) + h / (32 * (p : ℝ)) = 3 * (h / (32 * (p : ℝ))) := by field_simp [hp0]; ring
            have h2 : h / (8 * (p : ℝ)) = 4 * (h / (32 * (p : ℝ))) := by field_simp [hp0]; ring
            linarith
          linarith
        -- Step 4: `‖xs - b0Vec‖ < h / (8 p)` forces `q' = q0` and hence `s = true`, `q = q0`!
        have hxs_frac : ∀ α : Fin p,
            frac α - 1 / (8 * (p : ℝ)) < xs α / h - (c0 ⟨α.val, Nat.lt_succ_of_lt α.isLt⟩).val ∧
            xs α / h - (c0 ⟨α.val, Nat.lt_succ_of_lt α.isLt⟩).val < frac α + 1 / (8 * (p : ℝ)) := by
          intro α
          have hc := (hcoord_le (xs - b0Vec) α).trans_lt hxs_b0_lt
          rw [Pi.sub_apply, abs_lt, hb0_coord α] at hc
          constructor <;> [have := hc.1; have := hc.2] <;>
          · rw [show h * ((c0 ⟨α.val, Nat.lt_succ_of_lt α.isLt⟩).val + frac α) =
              h * (c0 ⟨α.val, Nat.lt_succ_of_lt α.isLt⟩).val + h * frac α by ring] at this
            have hd := (div_lt_div_iff_of_pos_right hh_pos).mpr this
            field_simp [hh_pos.ne'] at hd ⊢; linarith
        have hxs_in_unit : ∀ α : Fin p,
            (c0 ⟨α.val, Nat.lt_succ_of_lt α.isLt⟩).val < xs α / h ∧
            xs α / h < (c0 ⟨α.val, Nat.lt_succ_of_lt α.isLt⟩).val + 1 := by
          intro α
          have hfp : 1 / (2 * (p : ℝ)) ≤ frac α := by
            unfold frac; apply div_le_div_of_nonneg_right _ (by positivity)
            have : (α.val : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast α.isLt
            linarith
          have hfu := hfrac_lt_half α
          have hpos_p : 0 < 1 / (8 * (p : ℝ)) := by positivity
          have h1 : 0 < frac α - 1 / (8 * (p : ℝ)) := by
            have : 1 / (8 * (p : ℝ)) < 1 / (2 * (p : ℝ)) := by
              rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith
            linarith
          have h2 : frac α + 1 / (8 * (p : ℝ)) < 1 := by
            have : 1 / (8 * (p : ℝ)) ≤ 1 / 8 := by
              rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
            linarith
          exact ⟨by linarith [(hxs_frac α).1], by linarith [(hxs_frac α).2]⟩
        have hxs_coord : ∀ α : Fin p, xs α = ∑ j : Fin (p + 1), lam j * v j α := fun α => by
          simp [xs]
        have hv_coord : ∀ (j : Fin (p + 1)) (α : Fin p),
            v j α = (if q'.1 α = true then (1 : ℝ) else -1) * h *
              ((posVert q'.2 ((Fin.last (p + 1)).succAbove j) ⟨α.val, Nat.lt_succ_of_lt α.isLt⟩).val : ℝ) := by
          intro j α; dsimp only [v, gridPt]; unfold orthVert
          rw [dite_eq_left α.isLt]; cases q'.1 α <;> simp <;> ring
        have hq'_sign : q'.1 = fun _ => true := by
          ext α; by_contra hne
          have hfalse : q'.1 α = false := by
            cases hq : q'.1 α with
            | false => rfl
            | true => exact absurd hq hne
          have hle0 : xs α / h ≤ 0 := by
            have hsum_le : xs α ≤ 0 := by
              rw [hxs_coord α]
              refine Finset.sum_nonpos fun j _ =>
                mul_nonpos_of_nonneg_of_nonpos (hnn j) ?_
              rw [hv_coord j α, hfalse]; simp only [Bool.false_eq_true, ↓reduceIte]
              have hnn_v : (0 : ℝ) ≤ (posVert q'.2 ((Fin.last (p + 1)).succAbove j) ⟨α.val, Nat.lt_succ_of_lt α.isLt⟩).val :=
                Nat.cast_nonneg _
              nlinarith [hh_pos]
            exact div_nonpos_of_nonpos_of_nonneg hsum_le hh_pos.le
          have hgt0 : 0 < xs α / h := lt_of_le_of_lt (Nat.cast_nonneg _) (hxs_in_unit α).1
          linarith
        have hq'_cube : q'.2.cube = c0 := by
          ext α
          by_cases hlt : α.val < p
          · let α' : Fin p := ⟨α.val, hlt⟩
            have hv_pos : ∀ j : Fin (p + 1), v j α' = h * ((q'.2.cube α).val +
                if (q'.2.perm.symm α).val < j.val then (1 : ℝ) else 0) := fun j => by
              rw [hv_coord j α', hq'_sign]; simp only [↓reduceIte, one_mul]
              unfold posVert; simp only [Fin.succAbove_last]
              change h * (((q'.2.cube α).val + if (q'.2.perm.symm α).val < j.val then 1 else 0 : ℕ) : ℝ) = _
              split_ifs <;> push_cast <;> ring
            have hlb : (q'.2.cube α).val ≤ xs α' / h := by
              have hsum_ge : h * (q'.2.cube α).val ≤ xs α' := by
                rw [hxs_coord α']
                calc h * (q'.2.cube α).val = ∑ j : Fin (p + 1), lam j * (h * (q'.2.cube α).val) := by
                      rw [← Finset.sum_mul, hsum, one_mul]
                  _ ≤ ∑ j : Fin (p + 1), lam j * v j α' := Finset.sum_le_sum fun j _ =>
                      mul_le_mul_of_nonneg_left (by
                        rw [hv_pos j]
                        have h0 : (0 : ℝ) ≤ if (q'.2.perm.symm α).val < j.val then (1 : ℝ) else 0 := by
                          split_ifs <;> norm_num
                        nlinarith [hh_pos]) (hnn j)
              exact (le_div_iff₀ hh_pos).mpr (by linarith)
            have hub : xs α' / h ≤ (q'.2.cube α).val + 1 := by
              have hsum_le : xs α' ≤ h * ((q'.2.cube α).val + 1) := by
                rw [hxs_coord α']
                calc ∑ j : Fin (p + 1), lam j * v j α'
                    ≤ ∑ j : Fin (p + 1), lam j * (h * ((q'.2.cube α).val + 1)) := Finset.sum_le_sum fun j _ =>
                      mul_le_mul_of_nonneg_left (by
                        rw [hv_pos j]
                        have h1 : (if (q'.2.perm.symm α).val < j.val then (1 : ℝ) else 0) ≤ 1 := by
                          split_ifs <;> norm_num
                        nlinarith [hh_pos]) (hnn j)
                  _ = h * ((q'.2.cube α).val + 1) := by rw [← Finset.sum_mul, hsum, one_mul]
              exact (div_le_iff₀ hh_pos).mpr (by linarith)
            have h1 := (hxs_in_unit α').1
            have h2 := (hxs_in_unit α').2
            have hn1 : (q'.2.cube α).val < (c0 α).val + 1 := by exact_mod_cast (lt_of_le_of_lt hlb h2)
            have hn2 : (c0 α).val < (q'.2.cube α).val + 1 := by exact_mod_cast (lt_of_lt_of_le h1 hub)
            omega
          · have hal : α = Fin.last p := Fin.ext (by have := α.isLt; change α.val = p; omega)
            rw [hal]
            have hc0_l : c0 (Fin.last p) = ⟨0, hn_pos⟩ := by unfold c0; simp
            rw [hc0_l]; exact hbot.2.2
        have hq'_perm : q'.2.perm = Equiv.refl _ := by
          have hmono : ∀ r₁ r₂ : Fin (p + 1), r₁ < r₂ → r₂.val < p →
              (q'.2.perm r₁).val < (q'.2.perm r₂).val := by
            intro r₁ r₂ hr₁₂ hr₂p
            have h1p : (q'.2.perm r₁).val < p := by
              by_contra hge; have := (q'.2.perm r₁).isLt
              have : q'.2.perm r₁ = Fin.last p := Fin.ext (by change (q'.2.perm r₁).val = p; omega)
              have : r₁ = Fin.last p := q'.2.perm.injective (this.trans hbot.2.1.symm)
              have : r₁.val = p := congrArg Fin.val this; omega
            have h2p : (q'.2.perm r₂).val < p := by
              by_contra hge; have := (q'.2.perm r₂).isLt
              have : q'.2.perm r₂ = Fin.last p := Fin.ext (by change (q'.2.perm r₂).val = p; omega)
              have : r₂ = Fin.last p := q'.2.perm.injective (this.trans hbot.2.1.symm)
              have : r₂.val = p := congrArg Fin.val this; omega
            let α₁ : Fin p := ⟨(q'.2.perm r₁).val, h1p⟩
            let α₂ : Fin p := ⟨(q'.2.perm r₂).val, h2p⟩
            have hge_xs : xs α₂ / h - (c0 (q'.2.perm r₂)).val ≤
                xs α₁ / h - (c0 (q'.2.perm r₁)).val := by
              have hstep : ∀ j : Fin (p + 1),
                  v j α₂ - h * (c0 (q'.2.perm r₂)).val ≤ v j α₁ - h * (c0 (q'.2.perm r₁)).val := fun j => by
                have hv_r : ∀ (r : Fin (p + 1)) (hr : (q'.2.perm r).val < p),
                    v j ⟨(q'.2.perm r).val, hr⟩ - h * (c0 (q'.2.perm r)).val =
                      h * (if r.val < j.val then (1 : ℝ) else 0) := fun r hr => by
                  rw [hv_coord j ⟨(q'.2.perm r).val, hr⟩, hq'_sign]
                  simp only [↓reduceIte, one_mul]
                  unfold posVert; simp only [Fin.succAbove_last]
                  have hsr : q'.2.perm.symm ⟨(q'.2.perm r).val, Nat.lt_succ_of_lt hr⟩ = r :=
                    q'.2.perm.symm_apply_apply r
                  have hcb : q'.2.cube ⟨(q'.2.perm r).val, Nat.lt_succ_of_lt hr⟩ = c0 (q'.2.perm r) :=
                    congrFun hq'_cube (q'.2.perm r)
                  rw [hsr, hcb]
                  change h * (((c0 (q'.2.perm r)).val + if r.val < j.val then 1 else 0 : ℕ) : ℝ) -
                    h * ((c0 (q'.2.perm r)).val : ℝ) = _
                  split_ifs <;> push_cast <;> ring
                rw [hv_r r₂ h2p, hv_r r₁ h1p]
                have hiff : (r₂.val < j.val) → (r₁.val < j.val) := fun h' => lt_trans hr₁₂ h'
                split_ifs with h2 h1 <;> [linarith; exact absurd (hiff h2) h1; linarith [hh_pos]; linarith]
              have hsum_ge : ∑ j, lam j * (v j α₂ - h * (c0 (q'.2.perm r₂)).val) ≤
                  ∑ j, lam j * (v j α₁ - h * (c0 (q'.2.perm r₁)).val) :=
                Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hstep j) (hnn j)
              have hsimp : ∀ α : Fin p,
                  ∑ j, lam j * (v j α - h * (c0 ⟨α.val, Nat.lt_succ_of_lt α.isLt⟩).val) =
                  xs α - h * (c0 ⟨α.val, Nat.lt_succ_of_lt α.isLt⟩).val := fun α => by
                simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, one_mul]; rw [hxs_coord α]
              rw [hsimp α₁, hsimp α₂] at hsum_ge
              have hd := (div_le_div_iff_of_pos_right hh_pos).mpr hsum_ge
              field_simp [hh_pos.ne'] at hd ⊢; linarith
            by_contra hnot_lt
            have hne : α₁.val ≠ α₂.val := fun he =>
              (ne_of_lt hr₁₂) (q'.2.perm.injective (Fin.ext he))
            have hlt21 : α₂.val < α₁.val := by
              change (q'.2.perm r₂).val < (q'.2.perm r₁).val
              have hne' : (q'.2.perm r₁).val ≠ (q'.2.perm r₂).val := hne
              omega
            have hgap := hfrac_mono α₂ α₁ hlt21
            have h1l := (hxs_frac α₁).2
            have h2l := (hxs_frac α₂).1
            have hpos_gap : 1 / (8 * (p : ℝ)) + 1 / (8 * (p : ℝ)) < 1 / (2 * (p : ℝ)) := by
              rw [← add_div, div_lt_div_iff₀ (by positivity) (by positivity)]; linarith
            linarith
          have hstrict : StrictMono (q'.2.perm : Fin (p + 1) → Fin (p + 1)) := by
            intro r₁ r₂ hr₁₂
            by_cases h2p : r₂.val < p
            · exact hmono r₁ r₂ hr₁₂ h2p
            · have hr2 : r₂ = Fin.last p := Fin.ext (by have := r₂.isLt; change r₂.val = p; omega)
              have hq'p : q'.2.perm (Fin.last p) = Fin.last p := hbot.2.1
              rw [hr2, hq'p]
              have hne : q'.2.perm r₁ ≠ Fin.last p := fun he =>
                (ne_of_lt hr₁₂) (q'.2.perm.injective (he.trans (by rw [hr2, hq'p])))
              exact lt_of_le_of_ne (Fin.le_last _) hne
          exact Equiv.ext fun r => by
            have := StrictMono.id_le hstrict r
            have hinv : StrictMono (q'.2.perm.symm : Fin (p + 1) → Fin (p + 1)) :=
              fun a b hab => by
                by_contra hle; push Not at hle
                exact not_lt_of_ge (hstrict.monotone hle) (by simpa using hab)
            have h2 := StrictMono.id_le hinv (q'.2.perm r)
            rw [Equiv.symm_apply_apply] at h2
            exact le_antisymm h2 this
        have hq'_eq : q' = q0 := by
          apply Prod.ext hq'_sign
          cases hq2 : q'.2 with | mk c π =>
          simp only [hq2] at hq'_cube hq'_perm
          subst hq'_cube; subst hq'_perm; rfl
        have hq0_can : IsCanonSimplex q0 := by
          unfold IsCanonSimplex; ext i
          have hcols : (Finset.univ.filter fun j : Fin N =>
              ∃ h : j ≤ i, orthVert q0 0
                ⟨((lowIdxEquiv N).symm ⟨(i, j), h⟩).val,
                  Nat.lt_succ_of_lt ((lowIdxEquiv N).symm ⟨(i, j), h⟩).isLt⟩ ≠ 0) = {i} := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            constructor
            · rintro ⟨hji, hne⟩
              unfold orthVert at hne
              rw [dite_eq_left ((lowIdxEquiv N).symm ⟨(i, j), hji⟩).isLt] at hne
              simp only [q0, ↓reduceIte, posVert, Fin.val_zero, Nat.not_lt_zero,
                add_zero] at hne
              unfold c0 at hne
              rw [dite_eq_left ((lowIdxEquiv N).symm ⟨(i, j), hji⟩).isLt] at hne
              have hr : lowRow ((lowIdxEquiv N).symm ⟨(i, j), hji⟩) = i := by unfold lowRow; simp
              have hc : lowCol ((lowIdxEquiv N).symm ⟨(i, j), hji⟩) = j := by unfold lowCol; simp
              by_cases hij : i = j
              · exact hij.symm
              · rw [hr, hc, if_neg hij] at hne; exact absurd rfl hne
            · intro hji; subst j
              refine ⟨le_rfl, ?_⟩
              unfold orthVert
              rw [dite_eq_left ((lowIdxEquiv N).symm ⟨(i, i), le_rfl⟩).isLt]
              simp only [q0, ↓reduceIte, posVert, Fin.val_zero, Nat.not_lt_zero, add_zero]
              unfold c0
              rw [dite_eq_left ((lowIdxEquiv N).symm ⟨(i, i), le_rfl⟩).isLt]
              have hr : lowRow ((lowIdxEquiv N).symm ⟨(i, i), le_rfl⟩) = i := by unfold lowRow; simp
              have hc : lowCol ((lowIdxEquiv N).symm ⟨(i, i), le_rfl⟩) = i := by unfold lowCol; simp
              rw [hr, hc, if_pos rfl]; exact_mod_cast hm_pos.ne'
          unfold signOfVert
          have hne : (Finset.univ.filter fun j : Fin N =>
              ∃ h : j ≤ i, orthVert q0 0
                ⟨((lowIdxEquiv N).symm ⟨(i, j), h⟩).val,
                  Nat.lt_succ_of_lt ((lowIdxEquiv N).symm ⟨(i, j), h⟩).isLt⟩ ≠ 0).Nonempty := by
            rw [hcols]; exact Finset.singleton_nonempty i
          rw [dif_pos hne]
          have hmin : (Finset.univ.filter fun j : Fin N =>
              ∃ h : j ≤ i, orthVert q0 0
                ⟨((lowIdxEquiv N).symm ⟨(i, j), h⟩).val,
                  Nat.lt_succ_of_lt ((lowIdxEquiv N).symm ⟨(i, j), h⟩).isLt⟩ ≠ 0).min' hne = i := by
            simp [hcols]
          simp only [hmin]
          unfold orthVert
          rw [dite_eq_left ((lowIdxEquiv N).symm ⟨(i, i), le_rfl⟩).isLt]
          simp only [q0, ↓reduceIte, posVert, Fin.val_zero, Nat.not_lt_zero, add_zero]
          unfold c0
          rw [dite_eq_left ((lowIdxEquiv N).symm ⟨(i, i), le_rfl⟩).isLt]
          have hr : lowRow ((lowIdxEquiv N).symm ⟨(i, i), le_rfl⟩) = i := by unfold lowRow; simp
          have hc : lowCol ((lowIdxEquiv N).symm ⟨(i, i), le_rfl⟩) = i := by unfold lowCol; simp
          rw [hr, hc, if_pos rfl]; exact decide_eq_true (by exact_mod_cast hm_pos)
        have hs_true : s = fun _ => true :=
          eq_true_of_isCanonSimplex_act s q (hfree_q 0) hcan (by change IsCanonSimplex q'; rw [hq'_eq]; exact hq0_can)
        change actOrthSimplex s q = q0 at hq'_eq
        rw [hs_true, actOrthSimplex_true] at hq'_eq
        exact Prod.ext hq'_eq rfl
      · intro hx; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hx
        -- Show `x0 = (q0, Fin.last (p + 1))` lies in `A_bdry` via `exists_unique_zero_of_contraction`.
        have hq0_bdry : IsOrthBdry q0 (Fin.last (p + 1)) := Or.inr ⟨rfl, rfl, by simp [q0, c0]⟩
        have hq0_can : IsCanonSimplex q0 := by
          unfold IsCanonSimplex; ext i
          have hcols : (Finset.univ.filter fun j : Fin N =>
              ∃ h : j ≤ i, orthVert q0 0
                ⟨((lowIdxEquiv N).symm ⟨(i, j), h⟩).val,
                  Nat.lt_succ_of_lt ((lowIdxEquiv N).symm ⟨(i, j), h⟩).isLt⟩ ≠ 0) = {i} := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            constructor
            · rintro ⟨hji, hne⟩
              unfold orthVert at hne
              rw [dite_eq_left ((lowIdxEquiv N).symm ⟨(i, j), hji⟩).isLt] at hne
              simp only [q0, ↓reduceIte, posVert, Fin.val_zero, Nat.not_lt_zero, add_zero] at hne
              unfold c0 at hne
              rw [dite_eq_left ((lowIdxEquiv N).symm ⟨(i, j), hji⟩).isLt] at hne
              have hr : lowRow ((lowIdxEquiv N).symm ⟨(i, j), hji⟩) = i := by unfold lowRow; simp
              have hc : lowCol ((lowIdxEquiv N).symm ⟨(i, j), hji⟩) = j := by unfold lowCol; simp
              by_cases hij : i = j
              · exact hij.symm
              · rw [hr, hc, if_neg hij] at hne; exact absurd rfl hne
            · intro hji; subst j
              refine ⟨le_rfl, ?_⟩
              unfold orthVert
              rw [dite_eq_left ((lowIdxEquiv N).symm ⟨(i, i), le_rfl⟩).isLt]
              simp only [q0, ↓reduceIte, posVert, Fin.val_zero, Nat.not_lt_zero, add_zero]
              unfold c0
              rw [dite_eq_left ((lowIdxEquiv N).symm ⟨(i, i), le_rfl⟩).isLt]
              have hr : lowRow ((lowIdxEquiv N).symm ⟨(i, i), le_rfl⟩) = i := by unfold lowRow; simp
              have hc : lowCol ((lowIdxEquiv N).symm ⟨(i, i), le_rfl⟩) = i := by unfold lowCol; simp
              rw [hr, hc, if_pos rfl]; exact_mod_cast hm_pos.ne'
          unfold signOfVert
          have hne : (Finset.univ.filter fun j : Fin N =>
              ∃ h : j ≤ i, orthVert q0 0
                ⟨((lowIdxEquiv N).symm ⟨(i, j), h⟩).val,
                  Nat.lt_succ_of_lt ((lowIdxEquiv N).symm ⟨(i, j), h⟩).isLt⟩ ≠ 0).Nonempty := by
            rw [hcols]; exact Finset.singleton_nonempty i
          rw [dif_pos hne]
          have hmin : (Finset.univ.filter fun j : Fin N =>
              ∃ h : j ≤ i, orthVert q0 0
                ⟨((lowIdxEquiv N).symm ⟨(i, j), h⟩).val,
                  Nat.lt_succ_of_lt ((lowIdxEquiv N).symm ⟨(i, j), h⟩).isLt⟩ ≠ 0).min' hne = i := by
            simp [hcols]
          simp only [hmin]
          unfold orthVert
          rw [dite_eq_left ((lowIdxEquiv N).symm ⟨(i, i), le_rfl⟩).isLt]
          simp only [q0, ↓reduceIte, posVert, Fin.val_zero, Nat.not_lt_zero, add_zero]
          unfold c0
          rw [dite_eq_left ((lowIdxEquiv N).symm ⟨(i, i), le_rfl⟩).isLt]
          have hr : lowRow ((lowIdxEquiv N).symm ⟨(i, i), le_rfl⟩) = i := by unfold lowRow; simp
          have hc : lowCol ((lowIdxEquiv N).symm ⟨(i, i), le_rfl⟩) = i := by unfold lowCol; simp
          rw [hr, hc, if_pos rfl]; exact decide_eq_true (by exact_mod_cast hm_pos)
        -- Barycentric coordinates on `q0`'s bottom facet as an affine map of `y = x - b0Vec`.
        let lamY (y : Fin p → ℝ) (j : Fin (p + 1)) : ℝ :=
          let u (α : Fin p) : ℝ := frac α + y α / h
          if hj0 : j.val = 0 then 1 - u ⟨0, hp_pos⟩
          else if hjp : j.val < p then u ⟨j.val - 1, by omega⟩ - u ⟨j.val, hjp⟩
          else u ⟨p - 1, by omega⟩
        have hlamY_sum : ∀ y : Fin p → ℝ, ∑ j : Fin (p + 1), lamY y j = 1 := by
          intro y
          let u (α : Fin p) : ℝ := frac α + y α / h
          have htele : ∀ r : ℕ, (hr : r ≤ p) →
              ∑ j ∈ Finset.univ.filter (fun j : Fin (p + 1) => j.val ≤ r), lamY y j =
                if hrp : r < p then 1 - u ⟨r, hrp⟩ else 1 := by
            intro r hr
            induction r with
            | zero =>
              have hf : Finset.univ.filter (fun j : Fin (p + 1) => j.val ≤ 0) = {0} := by
                ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
                  Finset.mem_singleton, Fin.ext_iff, Fin.val_zero]; omega
              rw [hf, Finset.sum_singleton, dite_eq_left (show 0 < p from hp_pos)]; simp [lamY, u]
            | succ r ih =>
              have hsplit : Finset.univ.filter (fun j : Fin (p + 1) => j.val ≤ r + 1) =
                  insert ⟨r + 1, Nat.lt_succ_of_le hr⟩
                    (Finset.univ.filter (fun j : Fin (p + 1) => j.val ≤ r)) := by
                ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
                  Finset.mem_insert, Fin.ext_iff]; omega
              have hnm : (⟨r + 1, Nat.lt_succ_of_le hr⟩ : Fin (p + 1)) ∉
                  Finset.univ.filter (fun j : Fin (p + 1) => j.val ≤ r) := by simp
              rw [hsplit, Finset.sum_insert hnm, ih (by omega), dite_eq_left (by omega)]
              by_cases hrp : r + 1 < p
              · rw [dite_eq_left hrp]; simp [lamY, u, hrp]
              · rw [dite_eq_right hrp]
                have hreq : r = p - 1 := by omega
                have hfin : (⟨r, by omega⟩ : Fin p) = ⟨p - 1, by omega⟩ := Fin.ext hreq
                simp [lamY, u, hrp, hfin]
          have htp := htele p le_rfl
          rw [dite_eq_right (lt_irrefl p)] at htp
          have hall : Finset.univ.filter (fun j : Fin (p + 1) => j.val ≤ p) = Finset.univ := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
            have := j.isLt; omega
          rwa [hall] at htp
        have hlamY_lin : ∀ (y : Fin p → ℝ) (α : Fin p),
            ∑ j : Fin (p + 1), lamY y j *
              ((gridPt (orthVert q0 ((Fin.last (p + 1)).succAbove j))).1 α - b0Vec α) = y α := by
          intro y α
          let u (β : Fin p) : ℝ := frac β + y β / h
          have htail : ∀ r : ℕ, (hr : r < p) →
              ∑ j ∈ Finset.univ.filter (fun j : Fin (p + 1) => r < j.val), lamY y j =
                u ⟨r, hr⟩ := by
            intro r hr
            have htot := hlamY_sum y
            have hpart : ∑ j : Fin (p + 1), lamY y j =
                (∑ j ∈ Finset.univ.filter (fun j : Fin (p + 1) => j.val ≤ r), lamY y j) +
                (∑ j ∈ Finset.univ.filter (fun j : Fin (p + 1) => r < j.val), lamY y j) := by
              rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin (p + 1) => j.val ≤ r)]
              congr 1; congr 1; ext j; simp
            have hpref : ∑ j ∈ Finset.univ.filter (fun j : Fin (p + 1) => j.val ≤ r), lamY y j =
                1 - u ⟨r, hr⟩ := by
              clear htot hpart
              induction r with
              | zero =>
                have hf : Finset.univ.filter (fun j : Fin (p + 1) => j.val ≤ 0) = {0} := by
                  ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
                    Finset.mem_singleton, Fin.ext_iff, Fin.val_zero]; omega
                rw [hf, Finset.sum_singleton]; simp [lamY, u]
              | succ r ih =>
                have hsplit : Finset.univ.filter (fun j : Fin (p + 1) => j.val ≤ r + 1) =
                    insert ⟨r + 1, by omega⟩
                      (Finset.univ.filter (fun j : Fin (p + 1) => j.val ≤ r)) := by
                  ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
                    Finset.mem_insert, Fin.ext_iff]; omega
                have hnm : (⟨r + 1, by omega⟩ : Fin (p + 1)) ∉
                    Finset.univ.filter (fun j : Fin (p + 1) => j.val ≤ r) := by simp
                rw [hsplit, Finset.sum_insert hnm, ih (by omega)]
                simp [lamY, u, hr]
            linarith
          have hterm : ∀ j : Fin (p + 1),
              (gridPt (orthVert q0 ((Fin.last (p + 1)).succAbove j))).1 α - b0Vec α =
              h * ((if α.val < j.val then (1 : ℝ) else 0) - frac α) := fun j => by
            rw [hv0_eq j α, hb0_coord α]; ring
          simp_rw [hterm, show ∀ j, lamY y j * (h * ((if α.val < j.val then (1 : ℝ) else 0) - frac α)) =
              h * (lamY y j * (if α.val < j.val then (1 : ℝ) else 0) - frac α * lamY y j) from
              fun _ => by ring,
            ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, hlamY_sum y, mul_one]
          have hsum_ite : ∑ j : Fin (p + 1), lamY y j * (if α.val < j.val then (1 : ℝ) else 0) =
              u α := by
            rw [← htail α.val α.isLt, Finset.sum_filter]
            refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
          rw [hsum_ite]; dsimp only [u]; field_simp [hh_pos.ne']; ring
        have hlamY_nn : ∀ y : Fin p → ℝ, euclNorm y ≤ h / (8 * (p : ℝ)) →
            ∀ j : Fin (p + 1), 0 ≤ lamY y j := by
          intro y hy j
          have hcoord : ∀ α : Fin p, |y α / h| ≤ 1 / (8 * (p : ℝ)) := fun α => by
            have hc := (hcoord_le y α).trans hy
            rw [abs_div, abs_of_pos hh_pos]
            have := (div_le_div_iff_of_pos_right hh_pos).mpr hc
            field_simp [hh_pos.ne'] at this ⊢; linarith
          dsimp only [lamY]
          by_cases hj0 : j.val = 0
          · rw [dite_eq_left hj0]
            have h1 := (abs_le.mp (hcoord ⟨0, hp_pos⟩)).2
            have h2 := hfrac_lt_half ⟨0, hp_pos⟩
            have h3 : 1 / (8 * (p : ℝ)) ≤ 1 / 8 := by
              rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
            linarith
          · rw [dif_neg hj0]
            by_cases hjp : j.val < p
            · rw [dif_pos hjp]
              have hgap := hfrac_mono ⟨j.val - 1, by omega⟩ ⟨j.val, hjp⟩ (by change j.val - 1 < j.val; omega)
              have h1 := (abs_le.mp (hcoord ⟨j.val - 1, by omega⟩)).1
              have h2 := (abs_le.mp (hcoord ⟨j.val, hjp⟩)).2
              have h3 : 1 / (8 * (p : ℝ)) + 1 / (8 * (p : ℝ)) ≤ 1 / (2 * (p : ℝ)) := by
                rw [← add_div, div_le_div_iff₀ (by positivity) (by positivity)]; linarith
              linarith
            · rw [dif_neg hjp]
              have h1 := (abs_le.mp (hcoord ⟨p - 1, by omega⟩)).1
              have hfp : 1 / (2 * (p : ℝ)) ≤ frac ⟨p - 1, by omega⟩ := by
                unfold frac; apply div_le_div_of_nonneg_right _ (by positivity)
                have : (p - 1 : ℕ) + 1 = p := by omega
                have : ((p - 1 : ℕ) : ℝ) + 1 = (p : ℝ) := by exact_mod_cast this
                linarith
              have h3 : 1 / (8 * (p : ℝ)) ≤ 1 / (2 * (p : ℝ)) := by
                rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
              linarith
        -- Contraction `T(y) = y - L_D⁻¹ gAff(b0Vec + y)` on `B(0, h / (8 p))`.
        let remJ (j : Fin (p + 1)) : Fin p → ℝ :=
          let vj := (gridPt (orthVert q0 ((Fin.last (p + 1)).succAbove j))).1
          packSym (unpackLow (vj - b0Vec) * (unpackLow (vj - b0Vec))ᵀ) -
            (gFull (orthVert q0 ((Fin.last (p + 1)).succAbove j)) - F0 vj)
        have hremJ_le : ∀ j : Fin (p + 1), euclNorm (remJ j) ≤ (p : ℝ) * h ^ 2 + Real.sqrt p * ε := by
          intro j
          set vj := (gridPt (orthVert q0 ((Fin.last (p + 1)).succAbove j))).1
          have hvj_b0 : euclNorm (vj - b0Vec) ≤ Real.sqrt p * h := by
            have hsq : euclNormSq (vj - b0Vec) ≤ (p : ℝ) * h ^ 2 := by
              unfold euclNormSq
              calc ∑ α : Fin p, (vj α - b0Vec α) ^ 2
                  ≤ ∑ _α : Fin p, h ^ 2 := Finset.sum_le_sum fun α _ => by
                    rw [show vj α = _ from hv0_eq j α, hb0_coord α]
                    have hfp := hfrac_pos α
                    have hfu := hfrac_lt_half α
                    have hdiff_eq : h * ((c0 ⟨α.val, Nat.lt_succ_of_lt α.isLt⟩).val + if α.val < j.val then (1 : ℝ) else 0) -
                        h * ((c0 ⟨α.val, Nat.lt_succ_of_lt α.isLt⟩).val + frac α) =
                        h * ((if α.val < j.val then (1 : ℝ) else 0) - frac α) := by ring
                    rw [hdiff_eq, mul_pow]
                    have ha : |(if α.val < j.val then (1 : ℝ) else 0) - frac α| ≤ 1 := by
                      split_ifs <;> rw [abs_le] <;> constructor <;> linarith
                    have ha2 : ((if α.val < j.val then (1 : ℝ) else 0) - frac α) ^ 2 ≤ 1 := by
                      rw [← sq_abs]; nlinarith [abs_nonneg ((if α.val < j.val then (1 : ℝ) else 0) - frac α)]
                    nlinarith [sq_nonneg h]
                _ = (p : ℝ) * h ^ 2 := by simp
            unfold euclNorm
            calc Real.sqrt (euclNormSq _) ≤ Real.sqrt ((p : ℝ) * h ^ 2) := Real.sqrt_le_sqrt hsq
              _ = Real.sqrt p * h := by rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hh_pos.le]
          have hq := hquad_norm (vj - b0Vec)
          have hsq_b : euclNorm (vj - b0Vec) ^ 2 ≤ (p : ℝ) * h ^ 2 := by
            have := pow_le_pow_left₀ (euclNorm_nonneg _) hvj_b0 2
            rwa [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)] at this
          have herr := hgFull_err (orthVert q0 ((Fin.last (p + 1)).succAbove j))
          have hF0_eq : H vj (gridPt (orthVert q0 ((Fin.last (p + 1)).succAbove j))).2 = F0 vj := by
            rw [hv0_t0 j]; simp [H]
          rw [show (gridPt (orthVert q0 ((Fin.last (p + 1)).succAbove j))).1 = vj from rfl,
            hF0_eq] at herr
          have ht := euclNorm_add_le
            (packSym (unpackLow (vj - b0Vec) * (unpackLow (vj - b0Vec))ᵀ))
            (-(gFull (orthVert q0 ((Fin.last (p + 1)).succAbove j)) - F0 vj))
          rw [show ∀ u w : Fin p → ℝ, u + -w = u - w from fun _ _ => sub_eq_add_neg _ _,
            show ∀ w : Fin p → ℝ, euclNorm (-w) = euclNorm w from fun w => by
              have : -w = (-1 : ℝ) • w := by ext α; simp
              rw [this, euclNorm_smul]; simp] at ht
          linarith
        let T (y : Fin p → ℝ) : Fin p → ℝ :=
          (diagLinEquiv d hd_pos).symm (∑ j : Fin (p + 1), lamY y j • remJ j)
        have hT_lip : ∀ y₁ y₂ : Fin p → ℝ,
            euclNorm (T y₁ - T y₂) ≤ (1 / 2 : ℝ) * euclNorm (y₁ - y₂) := by
          intro y₁ y₂
          have hsub : T y₁ - T y₂ =
              (diagLinEquiv d hd_pos).symm (∑ j, (lamY y₁ j - lamY y₂ j) • remJ j) := by
            unfold T; rw [← map_sub, ← Finset.sum_sub_distrib]
            congr 1; exact Finset.sum_congr rfl fun j _ => (sub_smul _ _ _).symm
          rw [hsub]
          have hsum_lam : ∑ j : Fin (p + 1), |lamY y₁ j - lamY y₂ j| ≤
              4 * (p : ℝ) / h * euclNorm (y₁ - y₂) := by
            calc ∑ j : Fin (p + 1), |lamY y₁ j - lamY y₂ j|
                ≤ ∑ _j : Fin (p + 1), (2 / h) * euclNorm (y₁ - y₂) := Finset.sum_le_sum fun j _ => by
                  dsimp only [lamY]
                  have hhc : ∀ α : Fin p, |(y₁ α - y₂ α) / h| ≤ (1 / h) * euclNorm (y₁ - y₂) := fun α => by
                    rw [abs_div, abs_of_pos hh_pos, one_div_mul_eq_div]
                    exact div_le_div_of_nonneg_right (hcoord_le (y₁ - y₂) α) hh_pos.le
                  have h1_le_2 : (1 / h) * euclNorm (y₁ - y₂) ≤ (2 / h) * euclNorm (y₁ - y₂) :=
                    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num) hh_pos.le) (euclNorm_nonneg _)
                  have hadd_2 : (1 / h) * euclNorm (y₁ - y₂) + (1 / h) * euclNorm (y₁ - y₂) =
                      (2 / h) * euclNorm (y₁ - y₂) := by ring
                  by_cases hj0 : j.val = 0
                  · rw [dite_eq_left hj0, dite_eq_left hj0]
                    have := hhc ⟨0, hp_pos⟩
                    have heq : (1 - (frac ⟨0, hp_pos⟩ + y₁ ⟨0, hp_pos⟩ / h)) -
                        (1 - (frac ⟨0, hp_pos⟩ + y₂ ⟨0, hp_pos⟩ / h)) =
                        -((y₁ ⟨0, hp_pos⟩ - y₂ ⟨0, hp_pos⟩) / h) := by ring
                    rw [heq, abs_neg]; exact this.trans h1_le_2
                  · rw [dite_eq_right hj0, dite_eq_right hj0]
                    by_cases hjp : j.val < p
                    · rw [dite_eq_left hjp, dite_eq_left hjp]
                      have heq : ((frac ⟨j.val - 1, by omega⟩ + y₁ ⟨j.val - 1, by omega⟩ / h) -
                          (frac ⟨j.val, hjp⟩ + y₁ ⟨j.val, hjp⟩ / h)) -
                        ((frac ⟨j.val - 1, by omega⟩ + y₂ ⟨j.val - 1, by omega⟩ / h) -
                          (frac ⟨j.val, hjp⟩ + y₂ ⟨j.val, hjp⟩ / h)) =
                        ((y₁ ⟨j.val - 1, by omega⟩ - y₂ ⟨j.val - 1, by omega⟩) / h) -
                        ((y₁ ⟨j.val, hjp⟩ - y₂ ⟨j.val, hjp⟩) / h) := by ring
                      rw [heq]
                      exact (abs_sub _ _).trans (by linarith [hhc ⟨j.val - 1, by omega⟩, hhc ⟨j.val, hjp⟩, hadd_2])
                    · rw [dite_eq_right hjp, dite_eq_right hjp]
                      have heq : (frac ⟨p - 1, by omega⟩ + y₁ ⟨p - 1, by omega⟩ / h) -
                          (frac ⟨p - 1, by omega⟩ + y₂ ⟨p - 1, by omega⟩ / h) =
                          (y₁ ⟨p - 1, by omega⟩ - y₂ ⟨p - 1, by omega⟩) / h := by ring
                      rw [heq]; exact (hhc ⟨p - 1, by omega⟩).trans h1_le_2
              _ = ((p : ℝ) + 1) * ((2 / h) * euclNorm (y₁ - y₂)) := by simp
              _ ≤ 4 * (p : ℝ) / h * euclNorm (y₁ - y₂) := by
                  have : (p : ℝ) + 1 ≤ 2 * (p : ℝ) := by linarith
                  have hnn' : 0 ≤ (2 / h) * euclNorm (y₁ - y₂) :=
                    mul_nonneg (div_nonneg (by norm_num) hh_pos.le) (euclNorm_nonneg _)
                  calc _ ≤ (2 * (p : ℝ)) * ((2 / h) * euclNorm (y₁ - y₂)) :=
                        mul_le_mul_of_nonneg_right this hnn'
                    _ = 4 * (p : ℝ) / h * euclNorm (y₁ - y₂) := by ring
          have hrem_bd : (p : ℝ) * h ^ 2 + Real.sqrt p * ε ≤ h / (32 * (p : ℝ)) := by
            have hp_ne : (p : ℝ) ≠ 0 := by linarith [hp1_r]
            have h1 : (p : ℝ) * h ^ 2 ≤ h / (64 * (p : ℝ)) := by
              have hm := mul_le_mul_of_nonneg_right hph_64 hh_pos.le
              have hL : (p : ℝ) * h ^ 2 = (p : ℝ) * h * h := by ring
              have hR : 1 / (64 * (p : ℝ)) * h = h / (64 * (p : ℝ)) := by field_simp [hp_ne]
              linarith
            have h2 : h / (64 * (p : ℝ)) + h / (64 * (p : ℝ)) = h / (32 * (p : ℝ)) := by
              field_simp [hp_ne]; ring
            linarith [hsqp_ε_h]
          calc euclNorm ((diagLinEquiv d hd_pos).symm (∑ j, (lamY y₁ j - lamY y₂ j) • remJ j))
              ≤ euclNorm (∑ j, (lamY y₁ j - lamY y₂ j) • remJ j) :=
                euclNorm_diagLinEquiv_symm_le d hd_ge1 _
            _ ≤ ∑ j, euclNorm ((lamY y₁ j - lamY y₂ j) • remJ j) := hsum_norm Finset.univ _
            _ = ∑ j, |lamY y₁ j - lamY y₂ j| * euclNorm (remJ j) :=
                Finset.sum_congr rfl fun j _ => euclNorm_smul _ _
            _ ≤ ∑ j, |lamY y₁ j - lamY y₂ j| * (h / (32 * (p : ℝ))) :=
                Finset.sum_le_sum fun j _ =>
                  mul_le_mul_of_nonneg_left ((hremJ_le j).trans hrem_bd) (abs_nonneg _)
            _ = (∑ j, |lamY y₁ j - lamY y₂ j|) * (h / (32 * (p : ℝ))) := by rw [← Finset.sum_mul]
            _ ≤ (4 * (p : ℝ) / h * euclNorm (y₁ - y₂)) * (h / (32 * (p : ℝ))) :=
                mul_le_mul_of_nonneg_right hsum_lam (div_nonneg hh_pos.le (by positivity))
            _ = (1 / 8 : ℝ) * euclNorm (y₁ - y₂) := by
                have hp_ne : (p : ℝ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
                field_simp [hh_pos.ne', hp_ne]; ring
            _ ≤ (1 / 2 : ℝ) * euclNorm (y₁ - y₂) := by linarith [euclNorm_nonneg (y₁ - y₂)]
        have hT_0 : euclNorm (T 0) ≤ (h / (8 * (p : ℝ))) / 2 := by
          have hp_ne : (p : ℝ) ≠ 0 := by linarith [hp1_r]
          have hrem_bd : (p : ℝ) * h ^ 2 + Real.sqrt p * ε ≤ h / (32 * (p : ℝ)) := by
            have h1 : (p : ℝ) * h ^ 2 ≤ h / (64 * (p : ℝ)) := by
              have hm := mul_le_mul_of_nonneg_right hph_64 hh_pos.le
              have hL : (p : ℝ) * h ^ 2 = (p : ℝ) * h * h := by ring
              have hR : 1 / (64 * (p : ℝ)) * h = h / (64 * (p : ℝ)) := by field_simp [hp_ne]
              linarith
            have h2 : h / (64 * (p : ℝ)) + h / (64 * (p : ℝ)) = h / (32 * (p : ℝ)) := by
              field_simp [hp_ne]; ring
            linarith [hsqp_ε_h]
          calc euclNorm (T 0)
              ≤ euclNorm (∑ j, lamY 0 j • remJ j) := euclNorm_diagLinEquiv_symm_le d hd_ge1 _
            _ ≤ ∑ j, euclNorm (lamY 0 j • remJ j) := hsum_norm Finset.univ _
            _ = ∑ j, lamY 0 j * euclNorm (remJ j) := Finset.sum_congr rfl fun j _ => by
                rw [euclNorm_smul, abs_of_nonneg (hlamY_nn 0 (by simp [euclNorm, euclNormSq]; positivity) j)]
            _ ≤ ∑ j, lamY 0 j * (h / (32 * (p : ℝ))) := Finset.sum_le_sum fun j _ =>
                mul_le_mul_of_nonneg_left ((hremJ_le j).trans hrem_bd)
                  (hlamY_nn 0 (by simp [euclNorm, euclNormSq]; positivity) j)
            _ = h / (32 * (p : ℝ)) := by rw [← Finset.sum_mul, hlamY_sum 0, one_mul]
            _ ≤ (h / (8 * (p : ℝ))) / 2 := by
                have hR : (h / (8 * (p : ℝ))) / 2 = h / (16 * (p : ℝ)) := by field_simp [hp_ne]; ring
                rw [hR]; have : 0 < h / (32 * (p : ℝ)) := by positivity
                have h2 : h / (16 * (p : ℝ)) = 2 * (h / (32 * (p : ℝ))) := by field_simp [hp_ne]; ring
                linarith
        -- Invoke Banach fixed point (`exists_unique_zero_of_contraction`) on `g(y) = y - T(y)`.
        obtain ⟨y, ⟨hy_le, hy_fix⟩, _⟩ := exists_unique_zero_of_contraction
          (fun y => y - T y) (LinearEquiv.refl ℝ (Fin p → ℝ)) 0
          (r := h / (8 * (p : ℝ))) (L := 1 / 2)
          (by positivity) (by norm_num) (by norm_num)
          (fun y₁ y₂ _ _ => by
            simpa [LinearEquiv.refl_symm, LinearEquiv.refl_apply, sub_sub_cancel] using hT_lip y₁ y₂)
          (by
            simp only [LinearEquiv.refl_symm, LinearEquiv.refl_apply, zero_sub]
            have hneg_e : euclNorm (-T 0) = euclNorm (T 0) := by
              have : -T 0 = (-1 : ℝ) • T 0 := by ext α; simp
              rw [this, euclNorm_smul]; simp
            rw [hneg_e]
            linarith [hT_0])
        have hzf0 : IsZeroFacet q0 (Fin.last (p + 1)) := by
          rw [sub_zero] at hy_le
          refine ⟨lamY y, hlamY_nn y hy_le, hlamY_sum y, ?_⟩
          have hTy : diagLinEquiv d hd_pos y = ∑ j, lamY y j • remJ j := by
            have hy_eq : y = T y := sub_eq_zero.mp hy_fix
            conv_lhs => rw [hy_eq]
            simp [T]
          have hvj_near : ∀ j : Fin (p + 1),
              euclNorm ((gridPt (orthVert q0 ((Fin.last (p + 1)).succAbove j))).1 - dVec) ≤ 1 / 4 := by
            intro j
            set vj := (gridPt (orthVert q0 ((Fin.last (p + 1)).succAbove j))).1
            have hsq : euclNormSq (vj - b0Vec) ≤ (p : ℝ) * h ^ 2 := by
              unfold euclNormSq
              calc ∑ α : Fin p, (vj α - b0Vec α) ^ 2
                  ≤ ∑ _α : Fin p, h ^ 2 := Finset.sum_le_sum fun α _ => by
                    rw [show vj α = _ from hv0_eq j α, hb0_coord α]
                    have hfp := hfrac_pos α; have hfu := hfrac_lt_half α
                    have hdiff_eq : h * ((c0 ⟨α.val, Nat.lt_succ_of_lt α.isLt⟩).val + if α.val < j.val then (1 : ℝ) else 0) -
                        h * ((c0 ⟨α.val, Nat.lt_succ_of_lt α.isLt⟩).val + frac α) =
                        h * ((if α.val < j.val then (1 : ℝ) else 0) - frac α) := by ring
                    rw [hdiff_eq, mul_pow]
                    have ha : |(if α.val < j.val then (1 : ℝ) else 0) - frac α| ≤ 1 := by
                      split_ifs <;> rw [abs_le] <;> constructor <;> linarith
                    have ha2 : ((if α.val < j.val then (1 : ℝ) else 0) - frac α) ^ 2 ≤ 1 := by
                      rw [← sq_abs]; nlinarith [abs_nonneg ((if α.val < j.val then (1 : ℝ) else 0) - frac α)]
                    nlinarith [sq_nonneg h]
                _ = (p : ℝ) * h ^ 2 := by simp
            have h1 : euclNorm (vj - b0Vec) ≤ Real.sqrt p * h := by
              unfold euclNorm
              calc Real.sqrt (euclNormSq _) ≤ Real.sqrt ((p : ℝ) * h ^ 2) := Real.sqrt_le_sqrt hsq
                _ = Real.sqrt p * h := by rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hh_pos.le]
            have ht := euclNorm_add_le (vj - b0Vec) eVec
            rw [show vj - b0Vec + eVec = vj - dVec by rw [hb0_eq]; abel] at ht
            linarith [hsqph_64, heVec_128]
          have hlin_y : diagLinEquiv d hd_pos y =
              ∑ j, lamY y j • diagLinEquiv d hd_pos
                ((gridPt (orthVert q0 ((Fin.last (p + 1)).succAbove j))).1 - b0Vec) := by
            have hy_vec : y = ∑ j, lamY y j •
                ((gridPt (orthVert q0 ((Fin.last (p + 1)).succAbove j))).1 - b0Vec) := by
              ext α; simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using (hlamY_lin y α).symm
            conv_lhs => rw [hy_vec]
            rw [map_sum]; refine Finset.sum_congr rfl fun j _ => map_smul _ _ _
          have hsub0 : ∑ j, lamY y j • gFull (orthVert q0 ((Fin.last (p + 1)).succAbove j)) =
              ∑ j, lamY y j • diagLinEquiv d hd_pos
                ((gridPt (orthVert q0 ((Fin.last (p + 1)).succAbove j))).1 - b0Vec) -
              ∑ j, lamY y j • remJ j := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [← smul_sub]; congr 1
            dsimp only [remJ]
            rw [hF0_expand _ (hvj_near j)]; abel
          rw [hsub0, ← hlin_y, hTy, sub_self]
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq0_can, hzf0⟩, hq0_bdry⟩
    rw [hcard_eq, Finset.card_singleton]
  have hsplit : A.card = A_int.card + A_bdry.card := by
    have hdisj : Disjoint A_int A_bdry := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h1 h2
    have hunion : A_int ∪ A_bdry = A := by
      ext x; simp only [Finset.mem_union, Finset.mem_filter, A_int, A_bdry]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h; by_cases hb : IsOrthBdry x.1 x.2
        · exact Or.inr ⟨h, hb⟩
        · exact Or.inl ⟨h, hb⟩
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  rw [hA_bdry_card] at hsplit
  obtain ⟨a, ha⟩ := hA_even
  obtain ⟨b, hb⟩ := hA_int_even
  omega

end DirichletHalfOrder
