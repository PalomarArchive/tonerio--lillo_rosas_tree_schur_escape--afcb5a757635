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

end Bonsai
