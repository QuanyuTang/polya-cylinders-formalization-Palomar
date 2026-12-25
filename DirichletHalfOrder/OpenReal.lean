module

public import Mathlib.Topology.Connected.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Order.Compact

/-!
# Countable interval decomposition of open subsets of `ℝ` (`lem:oned`)

Every nonempty open subset `O ⊂ ℝ` of finite Lebesgue measure decomposes into an at most
countable family of pairwise disjoint nonempty bounded open intervals `(a_k, b_k)`.
-/

@[expose] public section

open MeasureTheory Set Filter

namespace DirichletHalfOrder

/-- Every nonempty open set `S ⊆ ℝ` of finite measure is an at most countable union of
pairwise disjoint nonempty bounded open intervals `(a i, b i)`. -/
theorem open_real_eq_countable_disjoint_Ioo {S : Set ℝ} (hS_open : IsOpen S)
    (hS_fin : volume S < ⊤) :
    ∃ (ι : Type) (_ : Countable ι) (a b : ι → ℝ),
      (∀ i, a i < b i) ∧
      Pairwise (fun i j => Disjoint (Set.Ioo (a i) (b i)) (Set.Ioo (a j) (b j))) ∧
      S = ⋃ i : ι, Set.Ioo (a i) (b i) := by
  let ι := {C : Set ℝ // C.Nonempty ∧ C ⊆ S ∧ IsOpen C ∧ IsPreconnected C ∧
    ∀ D : Set ℝ, D ⊆ S → IsPreconnected D → C ⊆ D → D = C}
  have hcomp_Ioo : ∀ C : ι, ∃ a b : ℝ, a < b ∧ C.1 = Set.Ioo a b := by
    intro ⟨C, hne, hCS, hCo, hCp, hmax⟩
    have hbdd_above : BddAbove C := by
      by_contra hnot
      have hbdd_below : ∀ x ∈ C, ∃ y ∈ C, x < y := fun x _ => by
        obtain ⟨y, hy, hxy⟩ := not_bddAbove_iff.mp hnot x; exact ⟨y, hy, hxy⟩
      obtain ⟨x0, hx0⟩ := hne
      have hray : Set.Ici x0 ⊆ C := fun z hz => by
        obtain ⟨y, hy, hzy⟩ := not_bddAbove_iff.mp hnot z
        exact (hCp.ordConnected).out hx0 hy ⟨hz, hzy.le⟩
      have hinf : volume S = ⊤ := eq_top_iff.mpr <| by
        calc ⊤ = volume (Set.Ici x0) := Real.volume_Ici.symm
          _ ≤ volume C := measure_mono hray
          _ ≤ volume S := measure_mono hCS
      exact hS_fin.ne hinf
    have hbdd_below : BddBelow C := by
      by_contra hnot
      obtain ⟨x0, hx0⟩ := hne
      have hray : Set.Iic x0 ⊆ C := fun z hz => by
        obtain ⟨y, hy, hyz⟩ := not_bddBelow_iff.mp hnot z
        exact (hCp.ordConnected).out hy hx0 ⟨hyz.le, hz⟩
      have hinf : volume S = ⊤ := eq_top_iff.mpr <| by
        calc ⊤ = volume (Set.Iic x0) := Real.volume_Iic.symm
          _ ≤ volume C := measure_mono hray
          _ ≤ volume S := measure_mono hCS
      exact hS_fin.ne hinf
    set a := sInf C
    set b := sSup C
    have hab : a < b := by
      obtain ⟨x0, hx0⟩ := hne
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hCo x0 hx0
      have h1 : x0 - ε / 2 ∈ C := hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
      have h2 : x0 + ε / 2 ∈ C := hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
      exact lt_of_le_of_lt (csInf_le hbdd_below h1) (lt_of_lt_of_le (by linarith) (le_csSup hbdd_above h2))
    refine ⟨a, b, hab, Set.Subset.antisymm ?_ ?_⟩
    · intro x hx
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hCo x hx
      have h1 : x - ε / 2 ∈ C := hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
      have h2 : x + ε / 2 ∈ C := hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
      exact ⟨lt_of_le_of_lt (csInf_le hbdd_below h1) (by linarith),
        lt_of_lt_of_le (by linarith) (le_csSup hbdd_above h2)⟩
    · intro x ⟨hax, hxb⟩
      obtain ⟨y1, hy1, hy1x⟩ := exists_lt_of_csInf_lt hne hax
      obtain ⟨y2, hy2, hxy2⟩ := exists_lt_of_lt_csSup hne hxb
      exact (hCp.ordConnected).out hy1 hy2 ⟨hy1x.le, hxy2.le⟩
  choose a b hab hCeq using hcomp_Ioo
  have hdisj : Pairwise fun i j : ι => Disjoint (Set.Ioo (a i) (b i)) (Set.Ioo (a j) (b j)) := by
    intro i j hne
    rw [← hCeq i, ← hCeq j]
    by_contra hnot
    obtain ⟨x, hxi, hxj⟩ := Set.not_disjoint_iff.mp hnot
    have hD_sub : i.1 ∪ j.1 ⊆ S := Set.union_subset i.2.2.1 j.2.2.1
    have hD_pc : IsPreconnected (i.1 ∪ j.1) := i.2.2.2.2.1.union x hxi hxj j.2.2.2.2.1
    have hi_eq : i.1 ∪ j.1 = i.1 := i.2.2.2.2.2 _ hD_sub hD_pc Set.subset_union_left
    have hj_eq : i.1 ∪ j.1 = j.1 := j.2.2.2.2.2 _ hD_sub hD_pc Set.subset_union_right
    exact hne (Subtype.ext (hi_eq.symm.trans hj_eq))
  have hcount : Countable ι := by
    have hex_rat : ∀ i : ι, ∃ q : ℚ, (q : ℝ) ∈ Set.Ioo (a i) (b i) := fun i => exists_rat_btwn (hab i)
    choose q hq using hex_rat
    have hinj : Function.Injective q := fun i j heq => by
      by_contra hne
      exact Set.disjoint_left.mp (hdisj hne) (hq i) (heq ▸ hq j)
    exact hinj.countable
  have hcover : S = ⋃ i : ι, Set.Ioo (a i) (b i) := by
    ext x
    simp only [Set.mem_iUnion, ← hCeq]
    constructor
    · intro hx
      let C := connectedComponentIn S x
      have hxC : x ∈ C := mem_connectedComponentIn hx
      have hCS : C ⊆ S := connectedComponentIn_subset S x
      have hCpc : IsPreconnected C := isPreconnected_connectedComponentIn
      have hCo : IsOpen C := by
        rw [isOpen_iff_mem_nhds]
        intro y hy
        obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hS_open y (hCS hy)
        refine Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hε)) ?_
        have hsub_C : Metric.ball y ε ⊆ C := by
          have hCy : C = connectedComponentIn S y := connectedComponentIn_eq hy
          rw [hCy]
          exact (convex_ball y ε).isPreconnected.subset_connectedComponentIn (Metric.mem_ball_self hε) hball
        exact hsub_C
      have hCmax : ∀ D : Set ℝ, D ⊆ S → IsPreconnected D → C ⊆ D → D = C := fun D hDS hDpc hCD =>
        Set.Subset.antisymm (hDpc.subset_connectedComponentIn (hCD hxC) hDS) hCD
      exact ⟨⟨C, ⟨x, hxC⟩, hCS, hCo, hCpc, hCmax⟩, hxC⟩
    · rintro ⟨i, hx⟩
      exact i.2.2.1 hx
  exact ⟨ι, hcount, a, b, hab, hdisj, hcover⟩

end DirichletHalfOrder
