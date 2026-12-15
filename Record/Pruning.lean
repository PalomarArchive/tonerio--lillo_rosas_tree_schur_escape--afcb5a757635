module

public import Record.Definitions
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FieldSimp

/-! Pruning on multisets, and the integral normalization of the whole law. -/

@[expose] public section
noncomputable section
namespace Bonsai
open Multiset
variable {h : ℕ}

@[simp] theorem size_zero : size (0 : Forest h) = 0 := by cases h <;> simp [size]

@[simp] theorem size_root (F : Forest h) : size (root F) = size F + 1 := by
  rw [size]
  exact (congrArg Multiset.sum (Multiset.map_singleton (fun t : Forest h => size t + 1) F)).trans
    (sum_singleton _)

@[simp] theorem size_add (A B : Forest h) : size (A + B) = size A + size B := by
  cases h <;> simp [size]

@[simp] theorem size_smul (n : ℕ) (A : Forest h) : size (n • A) = n * size A := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul, size_add, ih, Nat.succ_mul]

@[simp] theorem size_path (n : ℕ) : size (path n) = n := by
  induction n <;> simp_all [path]

@[simp] theorem size_leaf (n : ℕ) : size (leaf n) = 1 := by simp [leaf]

@[simp] theorem cuts_zero : cuts (0 : Forest h) = 0 := by cases h <;> simp [cuts]

@[simp] theorem cuts_root (F : Forest h) :
    cuts (root F) = (size F + 1, 0) ::ₘ (cuts F).map (fun q => (q.1, root q.2)) := by
  rw [cuts]
  simp [root]

def beside (B : Forest h) (q : ℕ × Forest h) : ℕ × Forest h := (q.1, q.2 + B)

theorem cuts_add (A B : Forest h) :
    cuts (A + B) = (cuts A).map (beside B) + (cuts B).map (beside A) := by
  classical
  cases h with
  | zero => simp [cuts]
  | succ h =>
    rw [cuts, cuts, cuts, add_bind, map_bind, map_bind]
    congr 1
    · apply Multiset.bind_congr
      intro t ht
      simp only [erase_add_left_pos B ht, map_cons, map_map, Function.comp_def, beside]
      simp only [add_comm, add_left_comm]
    · apply Multiset.bind_congr
      intro t ht
      simp only [erase_add_right_pos A ht, map_cons, map_map, Function.comp_def, beside]
      simp only [add_comm, add_left_comm]

/-- The recursion enumerates one cut per vertex, each of the stated size. -/
theorem cut_spec (F : Forest h) :
    (cuts F).card = size F ∧ ∀ q ∈ cuts F, 0 < q.1 ∧ q.1 + size q.2 = size F := by
  induction h with
  | zero => simp [cuts, size]
  | succ h ih =>
    induction F using Multiset.induction_on with
    | empty => simp
    | cons t A iA =>
      let B : Forest h := t
      rw [← singleton_add]
      change (cuts (root B + A)).card = size (root B + A) ∧
        ∀ q ∈ cuts (root B + A), 0 < q.1 ∧ q.1 + size q.2 = size (root B + A)
      rw [cuts_add, cuts_root, size_add (root B) A, size_root B]
      have iB := ih B
      constructor
      · simp only [card_add, card_map, card_cons, iA.1, iB.1]
      · intro q hq
        rcases mem_add.mp hq with left | right
        · obtain ⟨p, hp, rfl⟩ := mem_map.mp left
          rcases mem_cons.mp hp with rfl | hp
          · simp [beside]
          · obtain ⟨u, hu, rfl⟩ := mem_map.mp hp
            have := iB.2 u hu
            simp only [beside]
            rw [size_add (root u.2) A, size_root]
            omega
        · obtain ⟨p, hp, rfl⟩ := mem_map.mp right
          have := iA.2 p hp
          simp only [beside]
          rw [size_add p.2 (root B), size_root]
          omega

theorem prune (F : Forest h) (hF : 0 < size F) (f : List ℕ → ℚ) :
    (size F : ℚ) * R F f = ((cuts F).map fun q => R q.2 (fun μ => f (q.1 :: μ))).sum := by
  unfold R
  cases e : size F with
  | zero => omega
  | succ n =>
    rw [law, mul_div_cancel₀ _ (by positivity)]
    apply congrArg Multiset.sum
    apply map_congr rfl
    intro q hq
    have := (cut_spec F).2 q hq
    rw [show n - (q.1 - 1) = size q.2 by omega]

/-- At each cut reinstate `(N-1)!/(N-k)!` permutations of unused labels.
This works for all cuts, not just those in a particular example. -/
def words : ℕ → Forest h → Multiset (List ℕ)
  | 0, _ => {[]}
  | n+1, F => (cuts F).bind fun q =>
    let m := n - (q.1 - 1)
    (n.factorial / m.factorial) • (words m q.2).map (q.1 :: ·)
termination_by n _ => n

theorem scale_words (n : ℕ) (F : Forest h) (f : List ℕ → ℚ) :
    ((words n F).map f).sum = n.factorial * law n F f := by
  induction n using Nat.strong_induction_on generalizing F f with
  | ind n ih =>
    cases n with
    | zero => simp [words, law]
    | succ n =>
      rw [words, map_bind, sum_bind, law, Nat.factorial_succ, Nat.cast_mul,
        mul_assoc, mul_left_comm, mul_div_cancel₀ _ (by positivity), ← sum_map_mul_left]
      apply congrArg Multiset.sum
      apply map_congr rfl
      intro q _
      let m := n - (q.1 - 1)
      have div : (n.factorial / m.factorial) * m.factorial = n.factorial :=
        Nat.div_mul_cancel (Nat.factorial_dvd_factorial (Nat.sub_le _ _))
      simp only [map_nsmul, sum_nsmul, map_map, nsmul_eq_mul]
      rw [ih m (by unfold m; omega), ← mul_assoc, ← Nat.cast_mul, div]
      rfl

theorem words_spec (F : Forest h) :
    (words (size F) F).card = (size F).factorial ∧
      ∀ μ ∈ words (size F) F, μ.sum = size F ∧ μ.length ≤ size F ∧ ∀ k ∈ μ, 0 < k := by
  suffices ∀ n, ∀ A : Forest h, size A = n →
      (words n A).card = n.factorial ∧
        ∀ μ ∈ words n A, μ.sum = n ∧ μ.length ≤ n ∧ ∀ k ∈ μ, 0 < k from this _ F rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro A e
    cases n with
    | zero => simp [words]
    | succ n =>
      rw [words]
      constructor
      · rw [card_bind]
        trans ((cuts A).map fun _ => n.factorial).sum
        · apply congrArg Multiset.sum
          apply map_congr rfl
          intro q hq
          have := (cut_spec A).2 q hq
          have s : size q.2 = n - (q.1 - 1) := by omega
          rw [Function.comp_apply, card_nsmul, card_map, (ih _ (by omega) q.2 s).1]
          exact Nat.div_mul_cancel (Nat.factorial_dvd_factorial (Nat.sub_le _ _))
        · rw [map_const', sum_replicate, (cut_spec A).1, e, smul_eq_mul, Nat.factorial_succ]
      · intro μ hμ
        obtain ⟨q, hq, hμ⟩ := mem_bind.mp hμ
        have hq' := (cut_spec A).2 q hq
        have s : size q.2 = n - (q.1 - 1) := by omega
        obtain ⟨ν, hν, rfl⟩ := mem_map.mp (mem_nsmul.mp hμ).2
        obtain ⟨u, v, w⟩ := (ih _ (by omega) q.2 s).2 ν hν
        refine ⟨by rw [List.sum_cons]; omega, by rw [List.length_cons]; omega, ?_⟩
        simpa only [List.forall_mem_cons] using And.intro hq'.1 w

theorem mass_one (F : Forest h) : R F (fun _ => 1) = 1 := by
  rw [← mul_right_inj' (show ((size F).factorial : ℚ) ≠ 0 by positivity)]
  unfold R
  rw [← scale_words, map_const', sum_replicate, (words_spec F).1, nsmul_eq_mul]

end Bonsai
