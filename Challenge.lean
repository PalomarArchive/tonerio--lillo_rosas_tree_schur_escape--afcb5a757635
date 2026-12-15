module

public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Data.Multiset.Bind

/-!
# The commutative record function and its Schur coefficients

Lillo and Rosas, arXiv:2612.18870v1, Final comments (c).
The height bound is a type index, not a restriction to any one class of trees.
Power-sum words are in pruning order. Their evaluation is commutative.
For the Schur test we use Frobenius characteristic and Giambelli, with the
hook entries expanded by Jacobi–Trudi. Everything below works in any order.
-/

@[expose] public section

namespace Bonsai

/-- A tree of height at most `h+1` is an unordered multiset of trees of height
at most `h`. Height counts vertices. There are no trees of height zero. -/
abbrev Tree (h : ℕ) : Type :=
  Nat.rec (motive := fun _ => Type) Empty (fun _ T => Multiset T) h

abbrev Forest (h : ℕ) := Multiset (Tree h)

variable {h d : ℕ}

/-- Raise the height bound without adding vertices. -/
def liftHeight : {h : ℕ} → Forest h → Forest (h+1)
  | 0, _ => 0
  | h+1, F => F.map (fun t => liftHeight (h := h) t)

def root (F : Forest h) : Forest (h+1) := ({F} : Multiset (Forest h))

def size : {h : ℕ} → Forest h → ℕ
  | 0, _ => 0
  | _+1, F => (F.map (fun t => size t + 1)).sum

/-- All choices of a vertex, retaining multiplicities. For a component `t`,
cut either at its root or inside its child forest and regraft the remainder. -/
noncomputable def cuts : {h : ℕ} → Forest h → Multiset (ℕ × Forest h)
  | 0, _ => 0
  | h+1, F => by
    classical
    exact F.bind fun t =>
      let rest := F.erase t
      (size (h := h) t + 1, rest) ::ₘ
        (cuts (h := h) t).map fun q => (q.1, rest + root q.2)

/-- Pruning at the largest label, evaluated against an arbitrary test of the
block sizes. The index `n` starts at the order and decreases by the cut size. -/
noncomputable def law : ℕ → Forest h → (List ℕ → ℚ) → ℚ
  | 0, _, test => test []
  | n+1, F, test =>
    ((cuts F).map fun q => law (n - (q.1 - 1)) q.2 (fun μ => test (q.1 :: μ))).sum /
      ((n+1 : ℕ) : ℚ)
termination_by n _ _ => n

noncomputable def R (F : Forest h) (test : List ℕ → ℚ) : ℚ := law (size F) F test

noncomputable def powerSum (F : Forest h) (p : ℕ → ℚ) : ℚ := R F (fun μ => (μ.map p).prod)

/-- Positive parts in weakly decreasing order, with trailing zeroes implicit. -/
def PartitionOf (n : ℕ) (l : List ℕ) : Prop :=
  l.sum = n ∧ l.Pairwise (· ≥ ·) ∧ ∀ a ∈ l, 0 < a

def row (l : List ℕ) (i : ℕ) : ℕ := l[i]?.getD 0

def column (l : List ℕ) (i : ℕ) : ℕ := l.countP fun a => i < a

def diagonal : ℕ → List ℕ → ℕ
  | _, [] => 0
  | i, a :: l => if i < a then diagonal (i+1) l + 1 else 0

def rank (l : List ℕ) : ℕ := diagonal 0 l

/-- The accumulated degrees of the `h` slots and `e` slots, respectively. -/
abbrev Degrees (d : ℕ) := (Fin d → ℕ) × (Fin d → ℕ)

def raise (x : Fin d → ℕ) (i : Fin d) (k : ℕ) : Fin d → ℕ :=
  fun j => x j + if j = i then k else 0

/-- Distribute each power sum to one slot of a product of complete and
 elementary functions. A cycle of size `k` in an elementary slot has sign
 `(-1)^(k-1)`, in a complete slot sign `+1`. This is the Hall pairing with
 `p_μ`, i.e. indistinguishable lengths still give separate choices. -/
def distribute : List ℕ → (Degrees d → ℚ) → ℚ
  | [], f => f (0, 0)
  | k :: μ, f => distribute μ fun s => ∑ i : Fin d,
      (f (raise s.1 i k, s.2) + (-1 : ℚ)^(k-1) * f (s.1, raise s.2 i k))

/-- Coefficient of `h_x e_y` in the hook expansion
`s_(a|b) = ∑_{t=0}^a (-1)^t h_(a-t) e_(b+1+t)` (Frobenius notation). -/
def hook (a b x y : ℕ) : ℚ :=
  if x ≤ a ∧ y = b + 1 + (a - x) then (-1)^(a - x) else 0

/-- Giambelli determinant at a fixed assignment of all the power sums.
The row owns its complete slot, the column its elementary slot. -/
def minor (a b : Fin d → ℕ) (s : Degrees d) : ℚ :=
  Matrix.det (Matrix.of fun i j => hook (a i) (b j) (s.1 i) (s.2 j))

def character (l μ : List ℕ) : ℚ :=
  let a := fun i : Fin (rank l) => row l i - (i.val + 1)
  let b := fun i : Fin (rank l) => column l i - (i.val + 1)
  distribute μ (minor a b)

/-- `[s_l] R(F) = E χ^l(μ)`. -/
noncomputable def schur (F : Forest h) (l : List ℕ) : ℚ := R F (character l)

def SchurPositive (F : Forest h) : Prop :=
  ∀ l, PartitionOf (size F) l → 0 ≤ schur F l

def path : (n : ℕ) → Forest n
  | 0 => 0
  | n+1 => root (path n)

def leaf (h : ℕ) : Forest (h+1) := root (0 : Forest h)

def T25 : Forest 6 := root (17 • leaf 4 + root (2 • leaf 3 + path 4))

def outside : List ℕ := List.replicate 4 3 ++ List.replicate 3 2 ++ List.replicate 7 1

def T4 : Forest 6 := root (root (2 • leaf 3))

/-- Adjoin a stem of `m` vertices above the forest. -/
def plant {h : ℕ} : (m : ℕ) → Forest h → Forest (h+m)
  | 0, F => F
  | m+1, F => root (plant m F)

/-- A broom, counting the vertex bearing the leaves on the stem. -/
def broom (m k : ℕ) : Forest (1+m) := plant m (k • leaf 0)

/-- An explicit test shape used for brooms outside the positive cases. -/
def obstruction (m k : ℕ) : List ℕ :=
  if Even k then m :: 2 :: List.replicate (k-2) 1 else m :: List.replicate k 1

/-- Adjoin `r` isolated vertices as new components. -/
def pad {h : ℕ} (F : Forest (h+1)) (r : ℕ) := F + r • leaf h

set_option warn.sorry false

/-- The cut counts and normalization hold on arbitrary unordered forests. -/
theorem pruning_recursion {h : ℕ} (F : Forest h) :
    (cuts F).card = size F ∧
    (∀ q ∈ cuts F, 0 < q.1 ∧ q.1 + size q.2 = size F) ∧
    R F (fun _ => 1) = 1 ∧
    (0 < size F → ∀ f : List ℕ → ℚ,
      (size F : ℚ) * R F f = ((cuts F).map fun q => R q.2 (fun μ => f (q.1 :: μ))).sum) := by
  sorry

/-- Integral record distribution on positive words, of total mass `n!`. -/
theorem integral_law {h : ℕ} (F : Forest h) :
    ∃ A : Multiset (List ℕ), A.card = (size F).factorial ∧
      (∀ μ ∈ A, μ.sum = size F ∧ ∀ k ∈ μ, 0 < k) ∧
      ∀ f : List ℕ → ℚ, (A.map f).sum = (size F).factorial * R F f := by
  sorry

/-- The pruning identity in the commuting power-sum variables. -/
theorem power_sum_recursion {h : ℕ} (F : Forest h) (hn : 0 < size F) (p : ℕ → ℚ) :
    (size F : ℚ) * powerSum F p =
      ((cuts F).map fun q => p q.1 * powerSum q.2 p).sum := by
  sorry

/-- The character test is independent of the order of the parts. -/
theorem character_class (l μ ν : List ℕ) (e : μ.Perm ν) : character l μ = character l ν := by
  sorry

/-- The example has a single component of order 25. -/
theorem connected_tree : T25.card = 1 ∧ size T25 = 25 := by
  sorry

/-- Cardinalities of the two test sets, counting partitions rather than compositions. -/
theorem window_sizes :
    {l | PartitionOf 25 l ∧ row l 1 ≤ 2}.ncard = 157 ∧
    {l | PartitionOf 25 l ∧ row l 2 ≤ 2}.ncard = 597 := by
  sorry

/-- Strict positivity on the window defined by the second part. -/
theorem second_part (l : List ℕ) (p : PartitionOf 25 l) (h : row l 1 ≤ 2) :
    0 < schur T25 l := by
  sorry

/-- Strict positivity on the entire Durfee-two-or-less window. -/
theorem durfee_two (l : List ℕ) (p : PartitionOf 25 l) (h : row l 2 ≤ 2) :
    0 < schur T25 l := by
  sorry

/-- The same sharp lower bound holds on both windows. -/
theorem sharp_bound :
    (∀ l, PartitionOf 25 l → row l 2 ≤ 2 → 12517/10094700 ≤ schur T25 l) ∧
    schur T25 (2 :: List.replicate 23 1) = 12517/10094700 := by
  sorry

/-- A specified negative coefficient beyond the Durfee window. -/
theorem negative_coefficient :
    PartitionOf 25 outside ∧ row outside 2 = 3 ∧
    schur T25 outside = -35680876673/181704600 ∧ schur T25 outside < 0 := by
  sorry

/-- Thus even the stronger of the two tests does not imply Schur positivity. -/
theorem escape :
    (∀ l, PartitionOf (size T25) l → row l 2 ≤ 2 → 0 < schur T25 l) ∧
    ¬ SchurPositive T25 := by
  sorry

/-- The four-vertex planted fork passes every hook but fails at the square. -/
theorem hook_calibration :
    size T4 = 4 ∧ (∀ l, PartitionOf 4 l → row l 1 ≤ 1 → 0 ≤ schur T4 l) ∧
    schur T4 [2,2] = -1/4 ∧ ¬ SchurPositive T4 := by
  sorry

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
  sorry

/-- The only nonzero Schur coefficient of a path is the row, with value one. -/
theorem path_spectrum (n : ℕ) (l : List ℕ) (p : PartitionOf n l) :
    schur (path n) l = if l.length ≤ 1 then 1 else 0 := by
  sorry

/-- Complete characterization for every positive stem length, with no order bound. -/
theorem broom_criterion (m k : ℕ) (hm : 1 ≤ m) :
    SchurPositive (broom m k) ↔ k ≤ 1 ∨ m = 1 ∨ (m = 2 ∧ Even k ∧ 8 ≤ k) := by
  sorry

/-- In the excluded cases a hook or an elbow is strictly negative. -/
theorem broom_obstruction (m k : ℕ) (hm : 1 ≤ m)
    (h : ¬(k ≤ 1 ∨ m = 1 ∨ (m = 2 ∧ Even k ∧ 8 ≤ k))) :
    PartitionOf (m+k) (obstruction m k) ∧ row (obstruction m k) 1 ≤ 2 ∧
      schur (broom m k) (obstruction m k) < 0 := by
  sorry

/-- The second-part test is sufficient on brooms, unlike on all rooted trees. -/
theorem broom_window (m k : ℕ) (hm : 1 ≤ m) :
    SchurPositive (broom m k) ↔
      ∀ l, PartitionOf (m+k) l → row l 1 ≤ 2 → 0 ≤ schur (broom m k) l := by
  sorry

/-- A stem forces a minimum first row, irrespective of the core forest. -/
theorem stem_support {h m : ℕ} (F : Forest h) (hm : 0 < m) (l : List ℕ)
    (p : PartitionOf (m + size F) l) (short : row l 0 < m) :
    schur (plant m F) l = 0 := by
  sorry

/-- For a stem at least as long as the nonempty core, the boundary
two-row coefficient detects whether the core is disconnected. -/
theorem long_stem {h m : ℕ} (F : Forest h) (pos : 0 < size F) (le : size F ≤ m) :
    (F.card = 1 → schur (plant m F) [m, size F] = 0) ∧
    (2 ≤ F.card → schur (plant m F) [m, size F] ≤ -1 / (↑(m + size F : ℕ) : ℚ) ∧
      ¬ SchurPositive (plant m F)) := by
  sorry

/-- Raising the bound on height changes no record test. -/
theorem height_invariant {h : ℕ} (F : Forest h) :
    size (liftHeight F) = size F ∧ R (liftHeight F) = R F := by
  sorry

/-- The power-sum evaluation is unital and multiplicative on disjoint unions. -/
theorem multiplicative {h : ℕ} (A B : Forest h) (p : ℕ → ℚ) :
    powerSum (0 : Forest h) p = 1 ∧ powerSum (A+B) p = powerSum A p * powerSum B p := by
  sorry

/-- Pieri closure under adjoining an isolated vertex. -/
theorem isolated_vertex {h : ℕ} (F : Forest (h+1)) (p : SchurPositive F) :
    SchurPositive (F + leaf h) := by
  sorry

/-- All rooted forests of order at most three are Schur-positive. -/
theorem small_forests {h : ℕ} (F : Forest h) (bd : size F ≤ 3) : SchurPositive F := by
  sorry

/-- A single isolated vertex repairs the planted fork. -/
theorem repaired_fork : ¬ SchurPositive T4 ∧ SchurPositive (T4 + leaf 5) := by
  sorry

/-- For brooms on a two-vertex stem, exactly which numbers of isolated
vertices suffice? The three positive even exceptions need 1, 3, 1 respectively. -/
theorem padding_criterion (k r : ℕ) :
    SchurPositive (pad (broom 2 k) r) ↔ k ≤ 1 ∨
      Even k ∧ (8 ≤ k ∨ ((k = 2 ∨ k = 6) ∧ 1 ≤ r) ∨ (k = 4 ∧ 3 ≤ r)) := by
  sorry

/-- For every longer stem as well, no number of isolated vertices can
repair the odd-leaf obstruction. -/
theorem persistent_hook (t k r : ℕ) (odd : Odd k) (hk : 3 ≤ k) :
    schur (pad (broom (t+2) k) r) ((t+2) :: List.replicate (k+r) 1) < 0 ∧
    ¬ SchurPositive (pad (broom (t+2) k) r) := by
  sorry

end Bonsai
