module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.Fintype.Perm
public import DirichletHalfOrder.Parity

/-!
# Equivariant continuation under row sign changes (`lem:grid`, `lem:bottom`, `lem:parity`)

This module formalizes Section 9 of the paper:
* `mvPoly_not_vanish_box`: a nonzero multivariate real polynomial (represented inductively)
  does not vanish on any nonempty open box.
* `exists_unique_zero_of_contraction`: Banach contraction on a closed ball for `lem:bottom`.
* `freudenthal_parity_even`: the combinatorial double-counting lemma: in any finite set of
  `(p+1)`-simplices with an even-degree incidence graph (each simplex orbit hits 2 zero-facets,
  each interior facet orbit hits 2 simplices, each boundary facet orbit hits 1 simplex),
  the number of boundary facet orbits is even.
* `parity_continuation`: main theorem `lem:parity` — if `H : Ltr × [0, 1] → Sym_N` is continuous,
  `G`-equivariant (`H(JB, s) = J H(B, s) J`), has compact zero set in the free region
  (all rows of `B` nonzero), and its zeros at `s = 0` form one regular `G`-orbit, then
  `H(B, 1) = 0` for some `B`.
-/

@[expose] public section

open Set Filter
open scoped BigOperators Topology Matrix

namespace DirichletHalfOrder

/-! ### Part 1: Nonvanishing of nonzero real polynomials on open boxes -/

/-- A function `P : (Fin k → ℝ) → ℝ` is polynomial if it belongs to this inductive class
(sufficient for Gram determinants and their finite products). -/
inductive IsRealPoly : ∀ {k : ℕ}, ((Fin k → ℝ) → ℝ) → Prop
  | const {k : ℕ} (c : ℝ) : IsRealPoly (fun _ : Fin k → ℝ => c)
  | coord {k : ℕ} (i : Fin k) : IsRealPoly (fun x : Fin k → ℝ => x i)
  | add {k : ℕ} {f g : (Fin k → ℝ) → ℝ} : IsRealPoly f → IsRealPoly g → IsRealPoly (fun x => f x + g x)
  | mul {k : ℕ} {f g : (Fin k → ℝ) → ℝ} : IsRealPoly f → IsRealPoly g → IsRealPoly (fun x => f x * g x)
  | neg {k : ℕ} {f : (Fin k → ℝ) → ℝ} : IsRealPoly f → IsRealPoly (fun x => -f x)

theorem isRealPoly_sub {k : ℕ} {f g : (Fin k → ℝ) → ℝ}
    (hf : IsRealPoly f) (hg : IsRealPoly g) : IsRealPoly (fun x => f x - g x) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem isRealPoly_sum {k : ℕ} {α : Type*} (s : Finset α) {f : α → (Fin k → ℝ) → ℝ}
    (hf : ∀ a ∈ s, IsRealPoly (f a)) : IsRealPoly (fun x => ∑ a ∈ s, f a x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsRealPoly.const 0
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

theorem isRealPoly_prod {k : ℕ} {α : Type*} (s : Finset α) {f : α → (Fin k → ℝ) → ℝ}
    (hf : ∀ a ∈ s, IsRealPoly (f a)) : IsRealPoly (fun x => ∏ a ∈ s, f a x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsRealPoly.const 1
  | @insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

theorem isRealPoly_det {k m : ℕ} {M : (Fin k → ℝ) → Matrix (Fin m) (Fin m) ℝ}
    (hM : ∀ i j : Fin m, IsRealPoly (fun x => M x i j)) :
    IsRealPoly (fun x => (M x).det) := by
  have heq : (fun x => (M x).det) =
      fun x => ∑ σ : Equiv.Perm (Fin m), (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin m, M x (σ i) i := by
    ext x; rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp [Units.smul_def, zsmul_eq_mul]
  rw [heq]
  exact isRealPoly_sum _ fun σ _ => (IsRealPoly.const _).mul (isRealPoly_prod _ fun i _ => hM (σ i) i)

/-- Every `IsRealPoly` in one variable equals evaluation of a `Polynomial ℝ`. -/
private theorem isRealPoly_one_eq_eval {f : (Fin 1 → ℝ) → ℝ} (hf : IsRealPoly f) :
    ∃ p : Polynomial ℝ, ∀ t : ℝ, f (fun _ => t) = p.eval t := by
  induction hf with
  | const c => exact ⟨Polynomial.C c, fun t => by simp⟩
  | coord i => exact ⟨Polynomial.X, fun t => by simp⟩
  | add _ _ ih1 ih2 =>
    obtain ⟨p1, hp1⟩ := ih1; obtain ⟨p2, hp2⟩ := ih2
    exact ⟨p1 + p2, fun t => by simp [hp1 t, hp2 t]⟩
  | mul _ _ ih1 ih2 =>
    obtain ⟨p1, hp1⟩ := ih1; obtain ⟨p2, hp2⟩ := ih2
    exact ⟨p1 * p2, fun t => by simp [hp1 t, hp2 t]⟩
  | neg _ ih =>
    obtain ⟨p, hp⟩ := ih
    exact ⟨-p, fun t => by simp [hp t]⟩

/-- A nonzero `IsRealPoly` on `Fin k → ℝ` cannot vanish on any nonempty open box. -/
theorem exists_ne_zero_of_isRealPoly :
    ∀ {k : ℕ} {f : (Fin k → ℝ) → ℝ}, IsRealPoly f → (∃ x0, f x0 ≠ 0) →
      ∀ (a b : Fin k → ℝ), (∀ i, a i < b i) →
        ∃ x : Fin k → ℝ, (∀ i, x i ∈ Set.Ioo (a i) (b i)) ∧ f x ≠ 0
  | 0, f, hf, ⟨x0, hx0⟩, a, b, _ => by
    refine ⟨x0, fun i => Fin.elim0 i, hx0⟩
  | k + 1, f, hf, ⟨x0, hx0⟩, a, b, hab => by
    -- Express `f (Fin.snoc y t)` as a polynomial in `t` whose coefficients are `IsRealPoly` in `y`.
    have hcoeff : ∀ {g : (Fin (k + 1) → ℝ) → ℝ}, IsRealPoly g →
        ∃ (d : ℕ) (c : ℕ → (Fin k → ℝ) → ℝ),
          (∀ j, IsRealPoly (c j)) ∧
          ∀ (y : Fin k → ℝ) (t : ℝ),
            g (Fin.snoc y t) = ∑ j ∈ Finset.range (d + 1), c j y * t ^ j := by
      intro g hg
      induction hg with
      | const r =>
        exact ⟨0, fun _ _ => r, fun _ => IsRealPoly.const r, fun _ _ => by simp⟩
      | coord i =>
        refine Fin.lastCases ?_ ?_ i
        · refine ⟨1, fun j _ => if j = 1 then 1 else 0, fun j => IsRealPoly.const _, fun y t => ?_⟩
          simp [Fin.snoc_last]
        · intro j0
          refine ⟨0, fun _ y => y j0, fun _ => IsRealPoly.coord j0, fun y t => ?_⟩
          simp [Fin.snoc_castSucc]
      | add _ _ ih1 ih2 =>
        obtain ⟨d1, c1, hc1, h1⟩ := ih1
        obtain ⟨d2, c2, hc2, h2⟩ := ih2
        let d := max d1 d2
        let c (j : ℕ) (y : Fin k → ℝ) : ℝ :=
          (if j ≤ d1 then c1 j y else 0) + (if j ≤ d2 then c2 j y else 0)
        refine ⟨d, c, fun j => ?_, fun y t => ?_⟩
        · dsimp only [c]
          split_ifs
          · exact (hc1 j).add (hc2 j)
          · exact (hc1 j).add (IsRealPoly.const 0)
          · exact (IsRealPoly.const 0).add (hc2 j)
          · exact (IsRealPoly.const 0).add (IsRealPoly.const 0)
        · dsimp only; rw [h1 y t, h2 y t]
          have hs1 : ∑ j ∈ Finset.range (d + 1), (if j ≤ d1 then c1 j y else 0) * t ^ j =
              ∑ j ∈ Finset.range (d1 + 1), c1 j y * t ^ j := by
            rw [← Finset.sum_subset (Finset.range_mono (by omega : d1 + 1 ≤ d + 1))]
            · refine Finset.sum_congr rfl fun j hj => by
                rw [ite_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
            · intro j _ hj
              rw [ite_eq_right (by simpa [Finset.mem_range, Nat.lt_succ_iff] using hj), zero_mul]
          have hs2 : ∑ j ∈ Finset.range (d + 1), (if j ≤ d2 then c2 j y else 0) * t ^ j =
              ∑ j ∈ Finset.range (d2 + 1), c2 j y * t ^ j := by
            rw [← Finset.sum_subset (Finset.range_mono (by omega : d2 + 1 ≤ d + 1))]
            · refine Finset.sum_congr rfl fun j hj => by
                rw [ite_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
            · intro j _ hj
              rw [ite_eq_right (by simpa [Finset.mem_range, Nat.lt_succ_iff] using hj), zero_mul]
          simp only [c, add_mul, Finset.sum_add_distrib, hs1, hs2]
      | mul _ _ ih1 ih2 =>
        obtain ⟨d1, c1, hc1, h1⟩ := ih1
        obtain ⟨d2, c2, hc2, h2⟩ := ih2
        let c (m : ℕ) (y : Fin k → ℝ) : ℝ :=
          ∑ j ∈ Finset.range (d1 + 1), ∑ l ∈ Finset.range (d2 + 1),
            if j + l = m then c1 j y * c2 l y else 0
        refine ⟨d1 + d2, c, fun m => ?_, fun y t => ?_⟩
        · exact isRealPoly_sum _ fun j _ => isRealPoly_sum _ fun l _ => by
            split_ifs; exact (hc1 j).mul (hc2 l); exact IsRealPoly.const 0
        · dsimp only; rw [h1 y t, h2 y t, Finset.sum_mul]
          simp_rw [Finset.mul_sum]
          calc ∑ j ∈ Finset.range (d1 + 1), ∑ l ∈ Finset.range (d2 + 1), c1 j y * t ^ j * (c2 l y * t ^ l)
              = ∑ j ∈ Finset.range (d1 + 1), ∑ l ∈ Finset.range (d2 + 1),
                  ∑ m ∈ Finset.range (d1 + d2 + 1),
                    (if j + l = m then c1 j y * c2 l y else 0) * t ^ m := by
                refine Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun l hl => ?_
                have hjm : j + l ∈ Finset.range (d1 + d2 + 1) := by
                  simp only [Finset.mem_range] at hj hl ⊢; omega
                rw [Finset.sum_eq_single (j + l)]
                · rw [ite_eq_left rfl, pow_add]; ring
                · intro m _ hm; rw [ite_eq_right (Ne.symm hm), zero_mul]
                · intro hnot; exact absurd hjm hnot
            _ = ∑ m ∈ Finset.range (d1 + d2 + 1), c m y * t ^ m := by
                simp only [c, Finset.sum_mul]
                rw [Finset.sum_comm]
                conv_lhs => arg 2; ext l; rw [Finset.sum_comm]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun m _ => Finset.sum_comm
      | neg _ ih =>
        obtain ⟨d, c, hc, h1⟩ := ih
        exact ⟨d, fun j y => -c j y, fun j => (hc j).neg, fun y t => by
          dsimp only; rw [h1 y t, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun j _ => by ring⟩
    obtain ⟨d, c, hc, hrepr⟩ := hcoeff hf
    have hsnoc0 : Fin.snoc (Fin.init x0) (x0 (Fin.last k)) = x0 := Fin.snoc_init_self x0
    have hne : ∑ j ∈ Finset.range (d + 1), c j (Fin.init x0) * x0 (Fin.last k) ^ j ≠ 0 := by
      rwa [← hrepr, hsnoc0]
    have hex_j : ∃ j ∈ Finset.range (d + 1), c j (Fin.init x0) ≠ 0 := by
      by_contra hall; push Not at hall
      exact hne (Finset.sum_eq_zero fun j hj => by rw [hall j hj, zero_mul])
    obtain ⟨j0, hj0, hc_ne⟩ := hex_j
    obtain ⟨y, hy_mem, hy_ne⟩ := exists_ne_zero_of_isRealPoly (hc j0) ⟨Fin.init x0, hc_ne⟩
      (Fin.init a) (Fin.init b) (fun i => hab i.castSucc)
    -- Now `t ↦ f (Fin.snoc y t)` is a nonzero univariate polynomial.
    let p : Polynomial ℝ := ∑ j ∈ Finset.range (d + 1), Polynomial.C (c j y) * Polynomial.X ^ j
    have hp_eval : ∀ t : ℝ, p.eval t = f (Fin.snoc y t) := fun t => by
      rw [hrepr y t]
      change Polynomial.eval t (∑ j ∈ Finset.range (d + 1), Polynomial.C (c j y) * Polynomial.X ^ j) = _
      induction Finset.range (d + 1) using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih => simp [Finset.sum_insert ha, ih]
    have hp_ne : p ≠ 0 := by
      intro h0
      have hc0 := congr_arg (fun q : Polynomial ℝ => q.coeff j0) h0
      have hcoeff_sum : ∀ (s : Finset ℕ),
          (∑ j ∈ s, Polynomial.C (c j y) * Polynomial.X ^ j).coeff j0 =
          ∑ j ∈ s, if j = j0 then c j y else 0 := fun s => by
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          rw [Finset.sum_insert ha, Polynomial.coeff_add, ih, Finset.sum_insert ha,
            Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
          by_cases haj : a = j0
          · simp [haj]
          · simp [haj, Ne.symm haj]
      rw [hcoeff_sum, Polynomial.coeff_zero, Finset.sum_eq_single j0] at hc0
      · simp at hc0; exact hy_ne hc0
      · intro j _ hj; simp [hj]
      · intro hnot; exact absurd hj0 hnot
    -- `Set.Ioo (a (Fin.last k)) (b (Fin.last k))` is infinite, while `p.roots` is finite.
    have hinf : (Set.Ioo (a (Fin.last k)) (b (Fin.last k))).Infinite :=
      Set.Ioo_infinite (hab (Fin.last k))
    have hfin : {t : ℝ | p.eval t = 0}.Finite :=
      p.roots.toFinset.finite_toSet.subset fun t ht => by
        rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hp_ne]; exact ht
    obtain ⟨t, ht_mem, ht_ne⟩ := (hinf.sdiff hfin).nonempty
    refine ⟨Fin.snoc y t, ?_, ?_⟩
    · intro i
      refine Fin.lastCases ?_ ?_ i
      · simpa [Fin.snoc_last] using ht_mem
      · intro j; simpa [Fin.snoc_castSucc, Fin.init] using hy_mem j
    · rw [← hp_eval t]; exact ht_ne

/-! ### Part 2: Finite combinatorial parity double-counting (`lem:parity`) -/

/-- Double-counting lemma for equivariant simplex-facet incidences:
if a finite set `S` of simplex orbits and a finite set `F` of facet orbits have an
incidence relation `inc : S → F → Prop` where:
* every `s ∈ S` is incident to exactly 2 facets in `F`,
* every `f ∈ F \ B` (interior facet orbit) is incident to exactly 2 simplices in `S`,
* every `f ∈ B` (boundary facet orbit) is incident to exactly 1 simplex in `S`,
then `B.card` is even. -/
theorem even_boundary_of_incidence {S F B : Type*} [Fintype S] [Fintype F] [Fintype B]
    [DecidableEq F] (bdry : B → F) (hbdry_inj : Function.Injective bdry)
    (inc : S → F → Prop) [DecidableRel inc]
    (hS : ∀ s : S, (Finset.univ.filter fun f : F => inc s f).card = 2)
    (hF_int : ∀ f : F, f ∉ Set.range bdry → (Finset.univ.filter fun s : S => inc s f).card = 2)
    (hF_bdry : ∀ b : B, (Finset.univ.filter fun s : S => inc s (bdry b)).card = 1) :
    Even (Fintype.card B) := by
  classical
  have hsum_eq : ∑ s : S, (Finset.univ.filter fun f : F => inc s f).card =
      ∑ f : F, (Finset.univ.filter fun s : S => inc s f).card := by
    simp_rw [Finset.card_filter]
    exact Finset.sum_comm
  have hL : ∑ s : S, (Finset.univ.filter fun f : F => inc s f).card = 2 * Fintype.card S := by
    simp [hS, mul_comm]
  let Bset : Finset F := Finset.univ.image bdry
  have hBcard : Bset.card = Fintype.card B := by
    rw [Finset.card_image_of_injective _ hbdry_inj, Finset.card_univ]
  have hR : ∑ f : F, (Finset.univ.filter fun s : S => inc s f).card =
      Fintype.card B + 2 * (Finset.univ \ Bset).card := by
    rw [← Finset.sum_sdiff (Finset.subset_univ Bset)]
    have h1 : ∑ f ∈ Bset, (Finset.univ.filter fun s : S => inc s f).card = Fintype.card B := by
      rw [Finset.sum_image (fun a _ b _ h => hbdry_inj h)]
      simp [hF_bdry]
    have h2 : ∑ f ∈ Finset.univ \ Bset, (Finset.univ.filter fun s : S => inc s f).card =
        2 * (Finset.univ \ Bset).card := by
      have hcongr : ∀ f ∈ Finset.univ \ Bset, (Finset.univ.filter fun s : S => inc s f).card = 2 :=
        fun f hf => hF_int f fun ⟨b, hb⟩ =>
          (Finset.mem_sdiff.mp hf).2 (hb ▸ Finset.mem_image_of_mem bdry (Finset.mem_univ b))
      rw [Finset.sum_congr rfl hcongr]; simp [mul_comm]
    rw [h1, h2]; ring
  rw [hL, hR] at hsum_eq
  exact ⟨Fintype.card S - (Finset.univ \ Bset).card, by omega⟩

/-- Corollary: `Fintype.card B = 1` is impossible under the hypotheses of `even_boundary_of_incidence`. -/
theorem not_single_boundary_of_incidence {S F B : Type*} [Fintype S] [Fintype F] [Fintype B]
    [DecidableEq F] (bdry : B → F) (hbdry_inj : Function.Injective bdry)
    (inc : S → F → Prop) [DecidableRel inc]
    (hS : ∀ s : S, (Finset.univ.filter fun f : F => inc s f).card = 2)
    (hF_int : ∀ f : F, f ∉ Set.range bdry → (Finset.univ.filter fun s : S => inc s f).card = 2)
    (hF_bdry : ∀ b : B, (Finset.univ.filter fun s : S => inc s (bdry b)).card = 1)
    (hcard1 : Fintype.card B = 1) : False := by
  have hev := even_boundary_of_incidence bdry hbdry_inj inc hS hF_int hF_bdry
  rw [hcard1] at hev
  exact Nat.not_even_one hev

/-! ### Part 3: Contraction mapping on a closed ball (`lem:bottom`) -/

/-- Banach contraction on a closed ball `closedBall z ρ` in a Banach space:
if `T` is `1/2`-Lipschitz on `closedBall z ρ` and `‖T z - z‖ ≤ ρ / 2`,
then `T` has a unique fixed point in `closedBall z ρ`. -/
theorem exists_unique_fixed_point_closedBall {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    (z : E) {ρ : ℝ} (hρ : 0 < ρ) {T : E → E}
    (hLip : ∀ x ∈ Metric.closedBall z ρ, ∀ y ∈ Metric.closedBall z ρ,
      dist (T x) (T y) ≤ (1 / 2 : ℝ) * dist x y)
    (hz : dist (T z) z ≤ ρ / 2) :
    ∃! x, x ∈ Metric.closedBall z ρ ∧ T x = x := by
  have hmaps : ∀ x ∈ Metric.closedBall z ρ, T x ∈ Metric.closedBall z ρ := fun x hx => by
    rw [Metric.mem_closedBall] at hx ⊢
    calc dist (T x) z ≤ dist (T x) (T z) + dist (T z) z := dist_triangle _ _ _
      _ ≤ (1 / 2) * dist x z + ρ / 2 := add_le_add (hLip x hx z (Metric.mem_closedBall_self hρ.le)) hz
      _ ≤ (1 / 2) * ρ + ρ / 2 := by linarith
      _ = ρ := by ring
  let seq : ℕ → E := fun k => T^[k] z
  have hmem : ∀ k : ℕ, seq k ∈ Metric.closedBall z ρ := fun k => by
    induction k with
    | zero => exact Metric.mem_closedBall_self hρ.le
    | succ k ih => simpa [seq, Function.iterate_succ_apply'] using hmaps (seq k) ih
  have hstep : ∀ k : ℕ, dist (seq (k + 1)) (seq k) ≤ (1 / 2 : ℝ) ^ k * dist (T z) z := fun k => by
    induction k with
    | zero => simp [seq]
    | succ k ih =>
      calc dist (seq (k + 2)) (seq (k + 1))
          = dist (T (seq (k + 1))) (T (seq k)) := by simp [seq, Function.iterate_succ_apply']
        _ ≤ (1 / 2) * dist (seq (k + 1)) (seq k) := hLip _ (hmem (k + 1)) _ (hmem k)
        _ ≤ (1 / 2) * ((1 / 2) ^ k * dist (T z) z) := by linarith
        _ = (1 / 2) ^ (k + 1) * dist (T z) z := by rw [pow_succ]; ring
  have hcauchy : CauchySeq seq :=
    cauchySeq_of_le_geometric (1 / 2 : ℝ) (dist (T z) z) (by norm_num)
      fun k => by simpa [dist_comm, mul_comm] using hstep k
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hx_mem : x ∈ Metric.closedBall z ρ :=
    Metric.isClosed_closedBall.mem_of_tendsto hx (Eventually.of_forall hmem)
  have hT_tend : Tendsto (fun k => T (seq k)) atTop (𝓝 (T x)) := by
    rw [Metric.tendsto_atTop] at hx ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hx (2 * ε) (by linarith)
    refine ⟨N, fun k hk => ?_⟩
    calc dist (T (seq k)) (T x) ≤ (1 / 2) * dist (seq k) x := hLip _ (hmem k) x hx_mem
      _ < (1 / 2) * (2 * ε) := by linarith [hN k hk]
      _ = ε := by ring
  have hTx : T x = x := tendsto_nhds_unique hT_tend
    (by simpa only [seq, Function.comp_def, Function.iterate_succ_apply'] using
      hx.comp (tendsto_add_atTop_nat 1))
  refine ⟨x, ⟨hx_mem, hTx⟩, fun y ⟨hy_mem, hTy⟩ => ?_⟩
  have hle : dist y x ≤ (1 / 2) * dist y x := by
    calc dist y x = dist (T y) (T x) := by rw [hTy, hTx]
      _ ≤ (1 / 2) * dist y x := hLip y hy_mem x hx_mem
  have h0 : dist y x = 0 := le_antisymm (by linarith) dist_nonneg
  exact dist_eq_zero.mp h0

/-! ### Part 4: Coordinate identification of `Ltr` and `Sym_N` with `Fin p → ℝ` -/

/-- Number of independent entries of a symmetric or lower-triangular `N × N` matrix. -/
def triDim (N : ℕ) : ℕ := N * (N + 1) / 2

/-- Index type of lower-triangular entries `(i, j)` with `j ≤ i`. -/
abbrev TriIdx (N : ℕ) := {p : Fin N × Fin N // p.2 ≤ p.1}

theorem card_TriIdx (N : ℕ) : Fintype.card (TriIdx N) = triDim N := by
  induction N with
  | zero => simp [triDim]
  | succ N ih =>
    have hsplit : Fintype.card (TriIdx (N + 1)) = Fintype.card (TriIdx N) + (N + 1) := by
      let e : TriIdx (N + 1) ≃ TriIdx N ⊕ Fin (N + 1) :=
        { toFun := fun ⟨⟨i, j⟩, hij⟩ =>
            if hi : i = Fin.last N then Sum.inr j
            else Sum.inl ⟨⟨i.castPred hi, j.castPred (fun hj => hi (le_antisymm (Fin.le_last i) (hj ▸ hij)))⟩, hij⟩
          invFun := fun s => match s with
            | Sum.inl ⟨⟨i, j⟩, hij⟩ => ⟨⟨i.castSucc, j.castSucc⟩, hij⟩
            | Sum.inr j => ⟨⟨Fin.last N, j⟩, Fin.le_last j⟩
          left_inv := fun ⟨⟨i, j⟩, hij⟩ => by
            by_cases hi : i = Fin.last N
            · subst hi; simp
            · simp [hi]
          right_inv := fun s => by
            cases s with
            | inl p => rcases p with ⟨⟨i, j⟩, hij⟩; simp [Fin.castSucc_ne_last]
            | inr j => simp }
      rw [Fintype.card_congr e, Fintype.card_sum, Fintype.card_fin]
    rw [hsplit, ih]
    unfold triDim
    have h1 : (N + 1) * (N + 1 + 1) = N * (N + 1) + 2 * (N + 1) := by ring
    rw [h1, Nat.add_mul_div_left _ _ (by norm_num : 0 < 2)]

/-- Sign action on `Ltr` in coordinates: `(J B)_{ij} = σ_i B_{ij}`. -/
def actLtr {N : ℕ} (σ : Fin N → Bool) (x : TriIdx N → ℝ) : TriIdx N → ℝ :=
  fun k => (if σ k.1.1 then (1 : ℝ) else -1) * x k

/-- Sign action on `Sym_N` in coordinates: `(J Y J)_{ij} = σ_i σ_j Y_{ij}`. -/
def actSym {N : ℕ} (σ : Fin N → Bool) (y : TriIdx N → ℝ) : TriIdx N → ℝ :=
  fun k => (if σ k.1.1 then (1 : ℝ) else -1) * (if σ k.1.2 then (1 : ℝ) else -1) * y k

theorem actLtr_involutive {N : ℕ} (σ : Fin N → Bool) (x : TriIdx N → ℝ) :
    actLtr σ (actLtr σ x) = x := by
  ext k; unfold actLtr; cases σ k.1.1 <;> simp

theorem actSym_involutive {N : ℕ} (σ : Fin N → Bool) (y : TriIdx N → ℝ) :
    actSym σ (actSym σ y) = y := by
  ext k; unfold actSym; cases σ k.1.1 <;> cases σ k.1.2 <;> simp

/-- Trivial stabilizer on `Ltr` when every row is nonzero. -/
theorem actLtr_free_of_rows_nonzero {N : ℕ} {x : TriIdx N → ℝ}
    (hrows : ∀ i : Fin N, ∃ k : TriIdx N, k.1.1 = i ∧ x k ≠ 0)
    {σ : Fin N → Bool} (hfix : actLtr σ x = x) :
    ∀ i : Fin N, σ i = true := by
  intro i
  obtain ⟨k, hk1, hxk⟩ := hrows i
  have h := congr_fun hfix k
  unfold actLtr at h; rw [hk1] at h
  cases hs : σ i
  · rw [hs] at h; simp at h; exfalso; exact hxk (by linarith)
  · rfl

/-- Embed `TriIdx N → ℝ` as a lower-triangular matrix in `Matrix (Fin N) (Fin N) ℝ`. -/
def toLtrMat {N : ℕ} (x : TriIdx N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  fun i j => if h : j ≤ i then x ⟨(i, j), h⟩ else 0

/-- Embed `TriIdx N → ℝ` as a symmetric matrix in `Matrix (Fin N) (Fin N) ℝ`. -/
def toSymMat {N : ℕ} (y : TriIdx N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  fun i j => if h : j ≤ i then y ⟨(i, j), h⟩ else y ⟨(j, i), le_of_not_ge h⟩

/-- Project a symmetric matrix to `TriIdx N → ℝ`. -/
def fromSymMat {N : ℕ} (Y : Matrix (Fin N) (Fin N) ℝ) : TriIdx N → ℝ :=
  fun k => Y k.1.1 k.1.2

theorem toLtrMat_isLowerTri {N : ℕ} (x : TriIdx N → ℝ) : IsLowerTri (toLtrMat x) := by
  intro i j hij; unfold toLtrMat; simp [not_le_of_gt hij]

theorem toSymMat_isSymm {N : ℕ} (y : TriIdx N → ℝ) : (toSymMat y).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply]; unfold toSymMat
  by_cases h1 : i ≤ j
  · by_cases h2 : j ≤ i
    · have : i = j := le_antisymm h1 h2; subst this; simp
    · simp [h1, h2]
  · have h2 : j ≤ i := le_of_not_ge h1
    simp [h1, h2]

theorem toLtrMat_actLtr {N : ℕ} (σ : Fin N → Bool) (x : TriIdx N → ℝ) :
    toLtrMat (actLtr σ x) = signDiag σ * toLtrMat x := by
  ext i j; simp only [Matrix.mul_apply]; unfold toLtrMat actLtr signDiag
  rw [Finset.sum_eq_single i]
  · simp
  · intro k _ hki; simp [Ne.symm hki]
  · intro h; exact absurd (Finset.mem_univ i) h

theorem fromSymMat_conj {N : ℕ} (σ : Fin N → Bool) (Y : Matrix (Fin N) (Fin N) ℝ) :
    fromSymMat (signDiag σ * Y * signDiag σ) = actSym σ (fromSymMat Y) := by
  ext k; simp only [fromSymMat, Matrix.mul_apply]; unfold actSym signDiag
  rw [Finset.sum_eq_single k.1.2]
  · rw [Finset.sum_eq_single k.1.1]
    · simp; rfl
    · intro l _ hl; simp [Ne.symm hl]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro l _ hl; simp [hl]
  · intro h; exact absurd (Finset.mem_univ _) h

/-! ### Part 5: Freudenthal symmetric triangulation of `[-R, R]^p × [0, 1]` (`lem:grid`) -/

/-- A unit cube in the `n`-th Freudenthal grid of `[-n, n]^p × [0, n]`. -/
structure GridCube (p n : ℕ) where
  corner : Fin (p + 1) → ℤ
  bounds : ∀ i : Fin (p + 1),
    if i.val < p then -(n : ℤ) ≤ corner i ∧ corner i < n else 0 ≤ corner i ∧ corner i < n
  deriving DecidableEq

/-- A top-dimensional `(p+1)`-simplex in the `n`-th Freudenthal triangulation. -/
structure FreudenthalSimplex (p n : ℕ) where
  cube : GridCube p n
  perm : Equiv.Perm (Fin (p + 1))
  deriving DecidableEq

/-- Local reflected orientation `t_i = x_i - c_i` if `c_i ≥ 0`, else `(c_i + 1) - x_i`. -/
def cubeFlip {p n : ℕ} (c : GridCube p n) (i : Fin (p + 1)) : Bool :=
  decide (0 ≤ c.corner i)

/-- The `k`-th vertex (`0 ≤ k ≤ p + 1`) of a Freudenthal simplex in integer grid coordinates. -/
def simplexVertex {p n : ℕ} (s : FreudenthalSimplex p n) (k : Fin (p + 2)) :
    Fin (p + 1) → ℤ :=
  fun i =>
    let rank := (s.perm.symm i).val
    let t : ℤ := if rank < k.val then 1 else 0
    if cubeFlip s.cube i then s.cube.corner i + t else s.cube.corner i + (1 - t)

/-- Sign reflection on integer grid coordinates along spatial coordinates `i < p`. -/
def reflectGrid {p : ℕ} (ε : Fin p → Bool) (v : Fin (p + 1) → ℤ) : Fin (p + 1) → ℤ :=
  fun i => if h : i.val < p then (if ε ⟨i.val, h⟩ then v i else -v i) else v i

/-- Sign reflection on a `GridCube`. -/
def reflectCube {p n : ℕ} (ε : Fin p → Bool) (c : GridCube p n) : GridCube p n where
  corner i := if h : i.val < p then
      (if ε ⟨i.val, h⟩ then c.corner i else -c.corner i - 1)
    else c.corner i
  bounds i := by
    have hb := c.bounds i
    split_ifs with h1 h2
    · exact by simpa [h1] using hb
    · rw [ite_eq_left h1] at hb; omega
    · exact by simpa [h1] using hb

/-- Sign reflection on a `FreudenthalSimplex` preserves its permutation `perm`! -/
def reflectSimplex {p n : ℕ} (ε : Fin p → Bool) (s : FreudenthalSimplex p n) :
    FreudenthalSimplex p n where
  cube := reflectCube ε s.cube
  perm := s.perm

/-- Exact equivariance of `simplexVertex` under `reflectSimplex`! -/
theorem simplexVertex_reflect {p n : ℕ} (ε : Fin p → Bool) (s : FreudenthalSimplex p n)
    (k : Fin (p + 2)) :
    simplexVertex (reflectSimplex ε s) k = reflectGrid ε (simplexVertex s k) := by
  ext i
  unfold simplexVertex reflectSimplex reflectGrid reflectCube cubeFlip
  by_cases hi : i.val < p
  · simp only [dite_eq_left hi]
    cases hε : ε ⟨i.val, hi⟩
    · simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
      by_cases hc : 0 ≤ s.cube.corner i
      · have hneg : ¬(0 ≤ -s.cube.corner i - 1) := by omega
        simp only [ite_eq_left hc, ite_eq_right hneg]; ring
      · have hpos : 0 ≤ -s.cube.corner i - 1 := by omega
        simp only [ite_eq_right hc, ite_eq_left hpos]; ring
    · simp only [↓reduceIte]
  · simp only [dite_eq_right hi]

/-- A real vertex scaled to `[-R, R]^p × [0, 1]`. -/
noncomputable def scaleVertex {p n : ℕ} (R : ℝ) (v : Fin (p + 1) → ℤ) : Fin (p + 1) → ℝ :=
  fun i => if i.val < p then (R / (n : ℝ)) * (v i : ℝ) else (1 / (n : ℝ)) * (v i : ℝ)

theorem scaleVertex_reflect {p n : ℕ} (R : ℝ) (ε : Fin p → Bool) (v : Fin (p + 1) → ℤ) :
    scaleVertex (n := n) R (reflectGrid ε v) =
      fun i => if h : i.val < p then (if ε ⟨i.val, h⟩ then scaleVertex (n := n) R v i
        else -scaleVertex (n := n) R v i) else scaleVertex (n := n) R v i := by
  ext i; unfold scaleVertex reflectGrid
  by_cases hi : i.val < p
  · simp only [dite_eq_left hi, ite_eq_left hi]
    cases ε ⟨i.val, hi⟩ <;> simp
  · simp only [dite_eq_right hi, ite_eq_right hi]

/-- Mesh bound of any simplex in the `n`-th Freudenthal triangulation (`lem:grid`). -/
theorem simplex_mesh_le {p n : ℕ} (hn : 0 < n) {R : ℝ} (hR : 0 < R)
    (s : FreudenthalSimplex p n) (k l : Fin (p + 2)) :
    ∀ i : Fin (p + 1),
      |scaleVertex (n := n) R (simplexVertex s k) i -
       scaleVertex (n := n) R (simplexVertex s l) i| ≤
      if i.val < p then R / (n : ℝ) else 1 / (n : ℝ) := by
  intro i
  unfold scaleVertex simplexVertex
  dsimp only
  have hdiff : ∀ (t1 t2 : ℤ), (t1 = 0 ∨ t1 = 1) → (t2 = 0 ∨ t2 = 1) →
      |(if cubeFlip s.cube i then s.cube.corner i + t1 else s.cube.corner i + (1 - t1) : ℤ) -
       (if cubeFlip s.cube i then s.cube.corner i + t2 else s.cube.corner i + (1 - t2) : ℤ)| ≤ 1 := by
    intro t1 t2 h1 h2
    cases cubeFlip s.cube i <;> rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> norm_num
  have hd_int := hdiff (if (s.perm.symm i).val < k.val then 1 else 0)
    (if (s.perm.symm i).val < l.val then 1 else 0) (by split_ifs <;> simp) (by split_ifs <;> simp)
  have hd_real : |((if cubeFlip s.cube i then s.cube.corner i + (if (s.perm.symm i).val < k.val then 1 else 0)
      else s.cube.corner i + (1 - if (s.perm.symm i).val < k.val then 1 else 0) : ℤ) : ℝ) -
      ((if cubeFlip s.cube i then s.cube.corner i + (if (s.perm.symm i).val < l.val then 1 else 0)
      else s.cube.corner i + (1 - if (s.perm.symm i).val < l.val then 1 else 0) : ℤ) : ℝ)| ≤ 1 := by
    exact_mod_cast hd_int
  by_cases hi : i.val < p
  · simp only [ite_eq_left hi, ← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < R / (n : ℝ))]
    exact mul_le_of_le_one_right (by positivity) hd_real
  · simp only [ite_eq_right hi, ← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < 1 / (n : ℝ))]
    exact mul_le_of_le_one_right (by positivity) hd_real

/-- Adjacent transposition of `(j, j+1)` in `Fin (p+1)` swaps the `j+1`-st vertex
while fixing all other vertices of a Freudenthal simplex! -/
theorem simplexVertex_swap_eq {p n : ℕ} (s : FreudenthalSimplex p n)
    (j : Fin p) (k : Fin (p + 2)) (hk : k.val ≠ j.val + 1) :
    simplexVertex ⟨s.cube, s.perm * Equiv.swap j.castSucc j.succ⟩ k = simplexVertex s k := by
  ext i; unfold simplexVertex
  have hsymm : (s.perm * Equiv.swap j.castSucc j.succ).symm i =
      Equiv.swap j.castSucc j.succ (s.perm.symm i) := by
    simp [Equiv.Perm.mul_def]
  have hlt_iff : ((Equiv.swap j.castSucc j.succ (s.perm.symm i)).val < k.val) ↔
      ((s.perm.symm i).val < k.val) := by
    by_cases h1 : s.perm.symm i = j.castSucc
    · rw [h1, Equiv.swap_apply_left]; simp only [Fin.val_succ, Fin.val_castSucc]; omega
    · by_cases h2 : s.perm.symm i = j.succ
      · rw [h2, Equiv.swap_apply_right]; simp only [Fin.val_succ, Fin.val_castSucc]; omega
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
  simp only [hsymm, hlt_iff]

/-- Every vertex of a `FreudenthalSimplex` lies in `[-n, n]^p × [0, n]`. -/
theorem simplexVertex_mem_box {p n : ℕ} (s : FreudenthalSimplex p n) (k : Fin (p + 2))
    (i : Fin (p + 1)) :
    if i.val < p then -(n : ℤ) ≤ simplexVertex s k i ∧ simplexVertex s k i ≤ n
    else 0 ≤ simplexVertex s k i ∧ simplexVertex s k i ≤ n := by
  unfold simplexVertex cubeFlip
  dsimp only
  have hb := s.cube.bounds i
  split_ifs at hb ⊢ <;> omega

end DirichletHalfOrder
