module

public import Record.Colour

/-! A deletion-closed family of *actual* multisets. In particular when the
path has shrunk to a leaf we still count all `b+1` choices. -/

@[expose] public section
noncomputable section
namespace Bonsai.Family
open Multiset

variable {h : ℕ}

/-- The path on `c` vertices at a common height bound four (`0 ≤ c ≤ 4`). -/
def arm : ℕ → Forest 4
  | 0 => 0
  | 1 => leaf 3
  | 2 => root (leaf 2)
  | 3 => root (root (leaf 1))
  | _ => path 4

def star (a : ℕ) := root (a • leaf 4)
def branch (a b c : ℕ) := root (a • leaf 4 + root (b • leaf 3 + arm c))

theorem five_cases (c : ℕ) (hc : c ≤ 4) : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 := by omega

theorem arm_size (c : ℕ) (hc : c ≤ 4) : size (arm c) = c := by
  rcases five_cases c hc with rfl | rfl | rfl | rfl | rfl <;> simp [arm]

@[simp] theorem size_star (a : ℕ) : size (star a) = a + 1 := by simp [star]

theorem size_branch (a b c : ℕ) (hc : c ≤ 4) : size (branch a b c) = a+b+c+2 := by
  unfold branch
  rw [size_root, size_add, size_root, size_add, arm_size c hc]
  rw [size_smul, size_leaf, mul_one, size_smul, size_leaf, mul_one]
  omega

theorem cuts_leaves (h a : ℕ) :
    cuts (a • leaf h) = a • {(1, (a-1) • leaf h)} := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [succ_nsmul, cuts_add, ih, Nat.succ_sub_one, succ_nsmul]
    have t : cuts (leaf h) = {(1,0)} := by simp [leaf]
    rw [t, map_nsmul, map_singleton, map_singleton]
    simp only [beside, zero_add]
    cases a with
    | zero => simp
    | succ a => rw [Nat.succ_sub_one, ← succ_nsmul]

theorem cuts_star (a : ℕ) : cuts (star a) =
    (a+1,0) ::ₘ (a • {(1, star (a-1))}) := by
  unfold star
  rw [cuts_root, cuts_leaves, map_nsmul, map_singleton, size_smul, size_leaf, mul_one]

/-- Pruning inside the path and regrafting twice. -/
def inside (a b : ℕ) (q : ℕ × Forest 4) : ℕ × Forest 6 :=
  (q.1, root (a • leaf 4 + root (b • leaf 3 + q.2)))

theorem cuts_branch (a b c : ℕ) (hc : c ≤ 4) : cuts (branch a b c) =
    (a+b+c+2,0) ::ₘ
      (a • {(1,branch (a-1) b c)} +
        ((b+c+1,star a) ::ₘ (b • {(1,branch a (b-1) c)} + (cuts (arm c)).map (inside a b)))) := by
  unfold branch
  rw [cuts_root, cuts_add, cuts_leaves, cuts_root, cuts_add, cuts_leaves]
  rw [size_add, size_root, size_add, arm_size c hc, size_smul, size_leaf, mul_one,
    size_smul, size_leaf, mul_one]
  simp only [map_add, map_cons, map_nsmul, map_singleton, map_map, Function.comp_def,
    beside, inside, zero_add, star]
  rw [show a + (b+c+1) + 1 = a+b+c+2 by omega]
  simp only [add_comm (root _ : Forest 5) (a • leaf 4), add_comm _ (b • leaf 3)]
  rfl

/-- `n` is one less than the current order. -/
def part (n : ℕ) (p : ℕ → ℕ) (q : ℕ × Forest h) : ℕ :=
  (p q.1 * value q.2 p) * (n.factorial / (n - (q.1-1)).factorial)

theorem value_succ (F : Forest h) {n : ℕ} (e : size F = n+1) (p : ℕ → ℕ) :
    value F p = ((cuts F).map (part n p)).sum := by
  rw [value, e, words, map_bind, sum_bind]
  apply congrArg Multiset.sum
  apply map_congr rfl
  intro q hq
  have := (cut_spec F).2 q hq
  have s : size q.2 = n - (q.1-1) := by omega
  simp only [part, value, s, map_nsmul, sum_nsmul, map_map, Function.comp_def,
    List.map_cons, List.prod_cons, sum_map_mul_left, smul_eq_mul]
  rw [mul_comm]

@[simp] theorem value_zero (p : ℕ → ℕ) : value (0 : Forest h) p = 1 := by
  simp [value, words]

theorem whole (h n : ℕ) (p : ℕ → ℕ) :
    part n p (n+1, (0 : Forest h)) = p (n+1) * n.factorial := by
  simp [part]

theorem single (n : ℕ) (p : ℕ → ℕ) (F : Forest h) :
    part n p (1, F) = p 1 * value F p := by
  simp [part, Nat.div_self (Nat.factorial_pos n)]

theorem star_step (a : ℕ) (p : ℕ → ℕ) :
    value (star a) p = p (a+1) * a.factorial + p 1 * (value (star (a-1)) p * a) := by
  rw [value_succ _ (size_star a), cuts_star, map_cons, map_nsmul, map_singleton,
    sum_cons, sum_nsmul, sum_singleton, whole, single, smul_eq_mul]
  ring

/-- Contributions to a branch from all suffixes of its path. -/
def suffix (n : ℕ) (p : ℕ → ℕ) (v : ℕ → ℕ) (c : ℕ) :=
  ∑ i ∈ Finset.range c,
    p (i+1) * v (c-1-i) * (n.factorial / (n-i).factorial)

theorem path_sum (n a b c : ℕ) (p : ℕ → ℕ) (hc : c ≤ 4) :
    (((cuts (arm c)).map (inside a b)).map (part n p)).sum =
      suffix n p (fun j => value (branch a b j) p) c := by
  rcases five_cases c hc with rfl | rfl | rfl | rfl | rfl <;>
    simp [arm, suffix, path, leaf, inside, part, branch, Finset.sum_range_succ,
      Nat.div_self (Nat.factorial_pos n)] <;> ac_rfl

theorem branch_step (a b c : ℕ) (p : ℕ → ℕ) (hc : c ≤ 4) :
    let n := a+b+c+1
    value (branch a b c) p =
      (p (n+1) * n.factorial + p (b+c+1) * value (star a) p * (n.factorial / (a+1).factorial)) +
        p 1 * (value (branch (a-1) b c) p * a + value (branch a (b-1) c) p * b) +
        suffix n p (fun j => value (branch a b j) p) c := by
  let n := a+b+c+1
  have e : size (branch a b c) = n+1 := size_branch a b c hc
  have h : part n p (b+c+1, star a) =
      p (b+c+1) * value (star a) p * (n.factorial / (a+1).factorial) := by
    unfold part
    dsimp only
    rw [show n - (b+c+1-1) = a+1 by unfold n; omega]
  change value (branch a b c) p = _
  rw [value_succ _ e, cuts_branch _ _ _ hc]
  simp only [map_cons, map_add, map_nsmul, map_singleton, sum_cons, sum_add,
    sum_nsmul, sum_singleton, smul_eq_mul, path_sum _ _ _ _ _ hc]
  rw [single, single, h, show a+b+c+2 = n+1 by rfl, whole]
  unfold n
  ring

end Bonsai.Family
