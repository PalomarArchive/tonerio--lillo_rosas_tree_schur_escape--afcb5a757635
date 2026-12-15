module

public import Record

/-! Main results for the commutative record symmetric function. -/

@[expose] public section
namespace Bonsai

/-- The cut counts and normalization hold on arbitrary unordered forests. -/
theorem pruning_recursion {h : ℕ} (F : Forest h) :
    (cuts F).card = size F ∧
    (∀ q ∈ cuts F, 0 < q.1 ∧ q.1 + size q.2 = size F) ∧
    R F (fun _ => 1) = 1 ∧
    (0 < size F → ∀ f : List ℕ → ℚ,
      (size F : ℚ) * R F f = ((cuts F).map fun q => R q.2 (fun μ => f (q.1 :: μ))).sum) := by
  exact ⟨(cut_spec F).1, (cut_spec F).2, mass_one F, prune F⟩

/-- Integral record distribution on positive words, of total mass `n!`. -/
theorem integral_law {h : ℕ} (F : Forest h) :
    ∃ A : Multiset (List ℕ), A.card = (size F).factorial ∧
      (∀ μ ∈ A, μ.sum = size F ∧ ∀ k ∈ μ, 0 < k) ∧
      ∀ f : List ℕ → ℚ, (A.map f).sum = (size F).factorial * R F f := by
  have e := words_spec F
  exact ⟨words (size F) F, e.1, fun μ hμ => ⟨(e.2 μ hμ).1, (e.2 μ hμ).2.2⟩,
    scale_words (size F) F⟩

/-- The pruning identity in the commuting power-sum variables. -/
theorem power_sum_recursion {h : ℕ} (F : Forest h) (hn : 0 < size F) (p : ℕ → ℚ) :
    (size F : ℚ) * powerSum F p =
      ((cuts F).map fun q => p q.1 * powerSum q.2 p).sum := by
  unfold powerSum
  rw [prune F hn]
  simp only [List.map_cons, List.prod_cons, Moves.R_mul]

/-- The character test is independent of the order of the parts. -/
theorem character_class (l μ ν : List ℕ) (e : μ.Perm ν) : character l μ = character l ν := by
  exact cycle_order (minor (arms (rank l) l) (legs (rank l) l)) μ ν e

/-- The example has a single component of order 25. -/
theorem connected_tree : T25.card = 1 ∧ size T25 = 25 := by
  exact ⟨Multiset.card_singleton _, Results.order25⟩

/-- Cardinalities of the two test sets, counting partitions rather than compositions. -/
theorem window_sizes :
    {l | PartitionOf 25 l ∧ row l 1 ≤ 2}.ncard = 157 ∧
    {l | PartitionOf 25 l ∧ row l 2 ≤ 2}.ncard = 597 := by
  rw [Inventory.count, Inventory.count]
  exact Inventory.counts

/-- Strict positivity on the window defined by the second part. -/
theorem second_part (l : List ℕ) (p : PartitionOf 25 l) (h : row l 1 ≤ 2) :
    0 < schur T25 l := by
  exact Results.positive p ((Shapes.down p).trans h)

/-- Strict positivity on the entire Durfee-two-or-less window. -/
theorem durfee_two (l : List ℕ) (p : PartitionOf 25 l) (h : row l 2 ≤ 2) :
    0 < schur T25 l := by
  exact Results.positive p h

/-- The same sharp lower bound holds on both windows. -/
theorem sharp_bound :
    (∀ l, PartitionOf 25 l → row l 2 ≤ 2 → 12517/10094700 ≤ schur T25 l) ∧
    schur T25 (2 :: List.replicate 23 1) = 12517/10094700 := by
  exact ⟨fun _ => Results.lower, Results.minimum⟩

/-- A specified negative coefficient beyond the Durfee window. -/
theorem negative_coefficient :
    PartitionOf 25 outside ∧ row outside 2 = 3 ∧
    schur T25 outside = -35680876673/181704600 ∧ schur T25 outside < 0 := by
  exact ⟨Results.bad.1, Results.bad.2.1, Results.loss, Results.bad.2.2⟩

/-- Thus even the stronger of the two tests does not imply Schur positivity. -/
theorem escape :
    (∀ l, PartitionOf (size T25) l → row l 2 ≤ 2 → 0 < schur T25 l) ∧
    ¬ SchurPositive T25 := by
  exact ⟨by rw [Results.order25]; exact durfee_two, Results.fails⟩

/-- The four-vertex planted fork passes every hook but fails at the square. -/
theorem hook_calibration :
    size T4 = 4 ∧ (∀ l, PartitionOf 4 l → row l 1 ≤ 1 → 0 ≤ schur T4 l) ∧
    schur T4 [2,2] = -1/4 ∧ ¬ SchurPositive T4 := by
  refine ⟨Results.order4, fun _ => Results.small_hooks, Results.small_loss, ?_⟩
  intro h
  have h₀ := h [2,2] (by rw [Results.order4]; simp [PartitionOf])
  rw [Results.small_loss] at h₀
  norm_num at h₀

/-- Murnaghan–Nakayama in Frobenius coordinates, derived from the determinant.
The new cycle has length `k+1`; coordinates are kept in their current order. -/
theorem border_strip {r : ℕ} (a b : Fin (r+1) → ℕ) (k : ℕ)
    (μ : List ℕ) (hp : ∀ j ∈ μ, 0 < j) :
    distribute ((k+1) :: μ) (minor a b) =
      (∑ i, if k+1 ≤ a i then
        distribute μ (minor (Function.update a i (a i - (k+1))) b) else 0) +
      (∑ j, if k+1 ≤ b j then
        (-1 : ℚ)^k * distribute μ (minor a (Function.update b j (b j - (k+1)))) else 0) +
      ∑ j, ∑ i, if k+1 = a i + b j + 1 then
        (-1 : ℚ)^(i.val+j.val) * (-1 : ℚ)^(b j) *
          distribute μ (minor (a ∘ i.succAbove) (b ∘ j.succAbove)) else 0 := by
  exact Moves.border (k+1) a b μ hp

/-- The only nonzero Schur coefficient of a path is the row, with value one. -/
theorem path_spectrum (n : ℕ) (l : List ℕ) (p : PartitionOf n l) :
    schur (path n) l = if l.length ≤ 1 then 1 else 0 := by
  exact Stem.path_test n l p

/-- Complete characterization for every positive stem length, with no order bound. -/
theorem broom_criterion (m k : ℕ) (hm : 1 ≤ m) :
    SchurPositive (broom m k) ↔ k ≤ 1 ∨ m = 1 ∨ (m = 2 ∧ Even k ∧ 8 ≤ k) := by
  exact Brooms.criterion m k hm

/-- In the excluded cases a hook or an elbow is strictly negative. -/
theorem broom_obstruction (m k : ℕ) (hm : 1 ≤ m)
    (h : ¬(k ≤ 1 ∨ m = 1 ∨ (m = 2 ∧ Even k ∧ 8 ≤ k))) :
    PartitionOf (m+k) (obstruction m k) ∧ row (obstruction m k) 1 ≤ 2 ∧
      schur (broom m k) (obstruction m k) < 0 := by
  exact Brooms.witness m k hm h

/-- The second-part test is sufficient on brooms, unlike on all rooted trees. -/
theorem broom_window (m k : ℕ) (hm : 1 ≤ m) :
    SchurPositive (broom m k) ↔
      ∀ l, PartitionOf (m+k) l → row l 1 ≤ 2 → 0 ≤ schur (broom m k) l := by
  exact Brooms.thin m k hm

/-- A stem forces a minimum first row, irrespective of the core forest. -/
theorem stem_support {h m : ℕ} (F : Forest h) (hm : 0 < m) (l : List ℕ)
    (p : PartitionOf (m + size F) l) (short : row l 0 < m) :
    schur (plant m F) l = 0 := by
  exact Stem.first_row F l hm p short

/-- For a stem at least as long as the nonempty core, the boundary
two-row coefficient detects whether the core is disconnected. -/
theorem long_stem {h m : ℕ} (F : Forest h) (pos : 0 < size F) (le : size F ≤ m) :
    (F.card = 1 → schur (plant m F) [m, size F] = 0) ∧
    (2 ≤ F.card → schur (plant m F) [m, size F] ≤ -1 / (↑(m + size F : ℕ) : ℚ) ∧
      ¬ SchurPositive (plant m F)) := by
  have e := Stem.estimate F pos le
  rw [Stem.edge_eq _ _ pos le] at e
  refine ⟨e.1,fun c => ⟨e.2 c,?_⟩⟩
  intro ok
  have p : PartitionOf (size (plant m F)) [m,size F] := by
    simp [PartitionOf, Stem.plant_size, le, pos, show 0 < m by omega]
  have hm : 0 < m := by omega
  have neg : -1 / (↑(m+size F:ℕ):ℚ) < 0 :=
    by rw [neg_div]; exact neg_neg_of_pos (div_pos zero_lt_one (by positivity))
  exact (not_lt_of_ge (ok _ p)) ((e.2 c).trans_lt neg)

/-- Raising the bound on height changes no record test. -/
theorem height_invariant {h : ℕ} (F : Forest h) :
    size (liftHeight F) = size F ∧ R (liftHeight F) = R F := by
  exact ⟨lift_size F, funext (lift_law F)⟩

/-- The power-sum evaluation is unital and multiplicative on disjoint unions. -/
theorem multiplicative {h : ℕ} (A B : Forest h) (p : ℕ → ℚ) :
    powerSum (0 : Forest h) p = 1 ∧ powerSum (A+B) p = powerSum A p * powerSum B p := by
  exact ⟨by simp [powerSum, R, law], multiply A B p⟩

/-- Pieri closure under adjoining an isolated vertex. -/
theorem isolated_vertex {h : ℕ} (F : Forest (h+1)) (p : SchurPositive F) :
    SchurPositive (F + leaf h) := by
  exact Moves.leaf_positive p

/-- All rooted forests of order at most three are Schur-positive. -/
theorem small_forests {h : ℕ} (F : Forest h) (bd : size F ≤ 3) : SchurPositive F := by
  exact Small.through_three F bd

/-- A single isolated vertex repairs the planted fork. -/
theorem repaired_fork : ¬ SchurPositive T4 ∧ SchurPositive (T4 + leaf 5) := by
  exact ⟨hook_calibration.2.2.2, fork_repair⟩

/-- For brooms on a two-vertex stem, exactly which numbers of isolated
vertices suffice? The three positive even exceptions need 1, 3, 1 respectively. -/
theorem padding_criterion (k r : ℕ) :
    SchurPositive (pad (broom 2 k) r) ↔ k ≤ 1 ∨
      Even k ∧ (8 ≤ k ∨ ((k = 2 ∨ k = 6) ∧ 1 ≤ r) ∨ (k = 4 ∧ 3 ≤ r)) := by
  exact Brooms.padded_criterion k r

/-- For every longer stem as well, no number of isolated vertices can
repair the odd-leaf obstruction. -/
theorem persistent_hook (t k r : ℕ) (odd : Odd k) (hk : 3 ≤ k) :
    schur (pad (broom (t+2) k) r) ((t+2) :: List.replicate (k+r) 1) < 0 ∧
    ¬ SchurPositive (pad (broom (t+2) k) r) := by
  exact ⟨Brooms.permanent t k r odd hk, Brooms.permanent_bad t k r odd hk⟩


open Literal JT Alphabet Finset
variable {V : Type} [LinearOrder V] [Fintype V] {a : V → V → Prop} {h : ℕ} {F : Forest h}

/-- Every finite forest order admits an unordered realization. -/
theorem all_vertex_orders (o : Realizes.OrderSpec a univ) :
    ∃ G : Forest (Fintype.card V), Realizes a univ G ∧ (Positive a ↔ SchurPositive G) := by
  exact JT.all_vertex_orders o

/-- Every realization gives the full ordered distribution under uniform bijections. -/
theorem edge_expectation (M : Realizes a univ F) (f : List ℕ → ℚ) :
    R F f = (∑ L : Equiv.Perm V, f (edgeWord a univ L)) / (size F).factorial := by
  exact Literal.edge_expectation M f

/-- The literal and recursive sign tests agree on every realization. -/
theorem literal_iff (M : Realizes a univ F) : Positive a ↔ SchurPositive F := by
  exact JT.literal_iff M

/-- The finite index contains exactly the partitions. -/
theorem diagram_index (n : ℕ) (l : List ℕ) : l ∈ diagrams n ↔ PartitionOf n l := by
  exact JT.mem_diagrams

/-- Full expansion in row determinants over the free complete generators. -/
theorem record_expansion (G : Forest h) :
    record G = ∑ l ∈ diagrams (size G), MvPolynomial.C (schur G l) * schurPoly l := by
  exact JT.record_expansion G

/-- Uniqueness on partitions of the correct weight. -/
theorem record_unique (G : Forest h) (f : List ℕ → ℚ)
    (e : record G = ∑ l ∈ diagrams (size G), MvPolynomial.C (f l) * schurPoly l)
    {l : List ℕ} (p : PartitionOf (size G) l) : schur G l = f l := by
  exact JT.record_unique G f e p

/-- Both universal directions and a labeling space for each multiset forest. -/
theorem dictionary (G : Forest h) :
    (∀ {U : Type} [LinearOrder U] [Fintype U] {b : U → U → Prop}, Realizes.OrderSpec b univ →
      ∃ D : Forest (Fintype.card U), Realizes b univ D ∧ (Positive b ↔ SchurPositive D)) ∧
    (∀ {U : Type} [LinearOrder U] [Fintype U] {b : U → U → Prop} {j : ℕ} {D : Forest j},
      Realizes b univ D → (Positive b ↔ SchurPositive D)) ∧
    ∃ b : Fin (size G) → Fin (size G) → Prop, Realizes b univ G ∧ Realizes.OrderSpec b univ ∧
      (∀ f : List ℕ → ℚ, R G f =
        (∑ L : Equiv.Perm (Fin (size G)), f (edgeWord b univ L)) / (size G).factorial) ∧
      (fromLabels b = ∑ l ∈ diagrams (size G), MvPolynomial.C (schur G l) * schurPoly l) ∧
      (∀ c : List ℕ → ℚ, fromLabels b = ∑ l ∈ diagrams (size G), MvPolynomial.C (c l) * schurPoly l →
        ∀ l, PartitionOf (size G) l → c l = schur G l) ∧ (Positive b ↔ SchurPositive G) := by
  exact ⟨fun o => JT.all_vertex_orders o, fun M => JT.literal_iff M,
    realization_dictionary G⟩

open JacobiTrudi

/-- Character formula in the independent power-sum presentation. -/
theorem character_eq_jacobiTrudi {n : ℕ} {l : List ℕ} (p : PartitionOf n l)
    (μ : List ℕ) (hμ : ∀ k ∈ μ, 0 < k) :
    character l μ = hallInner (pWord μ) (jacobiTrudiPoly l l.length) := by
  exact JacobiTrudi.character_eq_jacobiTrudi p μ hμ

/-- Hall pairing against the determinant with any admissible padding. -/
theorem schur_eq_hallInner_jacobiTrudi (G : Forest h) (l : List ℕ) (hp : l.Pairwise (· ≥ ·))
    (N : ℕ) (hN : column l 0 ≤ N) :
    schur G l = hallInner (recordSym G) (jacobiTrudiPoly l N) := by
  exact JacobiTrudi.schur_eq_hallInner_jacobiTrudi G l hp N hN

/-- The order is L+8. The case L=17 is T25. -/
def branchTree (L : ℕ) : Forest 6 := root (L • leaf 4 + root (2 • leaf 3 + path 4))

/-- Every padding retains the bound, a narrow negative witness and the obstruction at all heights. -/
theorem gap_forever (r : ℕ) :
    size (pad T25 r) = 25+r ∧
    (∀ l, PartitionOf (25+r) l → row l 2 ≤ 2 → 12517/10094700 ≤ schur (pad T25 r) l) ∧
    (∃ l, PartitionOf (25+r) l ∧ 3 ≤ row l 2 ∧ row l 0 ≤ 4 ∧ schur (pad T25 r) l < 0) ∧
    (∀ k, ∀ G : Forest (6+k), ¬SchurPositive (widen (pad T25 r) k + G)) := by
  obtain ⟨win, neg⟩ := Face.gap_narrow r
  refine ⟨(padded_gap r).1, win, neg, ?_⟩
  intro k G
  have e : widen (pad T25 r) k = widen T25 k + widen (r • leaf 5) k := by
    clear G
    induction k with
    | zero => rfl
    | succ k ih => rw [widen, ih, lift_add, widen, widen]
  rw [e, add_assoc (widen T25 k)]
  exact (Alphabet.forest_blockers k _).1

/-- An arbitrary partner, with no constraint on its Schur signs. -/
theorem infinite_blockers (L k : ℕ) (hl : 0 < L) (G : Forest (6+k)) :
    ¬SchurPositive (widen (branchTree L) k + G) := by
  exact Four.infinite_blockers L k hl G

/-- The same obstruction on every labeled realization. -/
theorem permanent_family (L k : ℕ) (hl : 0 < L) (G : Forest (6+k))
    (M : Realizes a univ (widen (branchTree L) k + G)) : ¬Positive a := by
  exact permanent_realization L k hl G M

/-- The negative coefficient can always be found in width at most four under isolated padding. -/
theorem negative_four (L : ℕ) (hl : 0 < L) (r : ℕ) :
    ∃ l, PartitionOf (L+8+r) l ∧ row l 0 ≤ 4 ∧ schur (pad (branchTree L) r) l < 0 := by
  exact Face.negative_four L hl r

/-- A negative first nonzero hook obstructs every disjoint union. -/
theorem no_mask (G : Forest h) {i : ℕ} (hi : i < size F)
    (low : ∀ j < i, HookProduct.coef F j = 0) (bad : HookProduct.coef F i < 0) :
    ¬SchurPositive (F+G) := by
  exact HookProduct.no_mask G hi low bad

/-- One arm dominates the initial stem and the entire opposite branch. -/
theorem long_arm_blocker (s r : ℕ) (A : Forest h) (B : Forest (h+r))
    (gt : s+1+size (root B) ≤ r+1) (G : Forest ((h+r+1)+(s+1))) :
    ¬SchurPositive (plant (s+1) (root (plant r A) + root B) + G) := by
  exact Twig.long_arm_blocker s r A B gt G

/-- The threshold L₀ is existential and can depend on d. -/
theorem balanced_family (d : ℕ) (hd : 3 ≤ d) :
    ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ k : ℕ, ∀ G : Forest (d+3+k),
      ∀ {U : Type} [LinearOrder U] [Fintype U] {b : U → U → Prop},
      Realizes b univ (widen (root (L • leaf (d+1) + Balanced.Ctree d)) k + G) → ¬Positive b := by
  exact balanced_realization d hd

end Bonsai
