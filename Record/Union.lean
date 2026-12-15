module

public import Record.Broom.Rule

/-! Commutativity and multiplicativity from the pruning definition. -/

@[expose] public section
noncomputable section
namespace Bonsai
open Multiset Moves
variable {h d : ℕ}

def Invariant (f : List ℕ → ℚ) := ∀ l m, l.Perm m → f l = f m

private theorem prune_all (F : Forest h) (f : List ℕ → ℚ) :
    (size F:ℚ) * R F f = ((cuts F).map fun q => R q.2 (fun μ => f (q.1::μ))).sum := by
  rcases Nat.eq_zero_or_pos (size F) with h|h
  · have z : cuts F = 0 := Multiset.card_eq_zero.mp ((cut_spec F).1.trans h)
    rw [h,z]; simp
  · exact prune F h f

theorem R_multisum (F : Forest h) {α : Type} (s : Multiset α) (f : α → List ℕ → ℚ) :
    R F (fun μ => (s.map fun i => f i μ).sum) = (s.map fun i => R F (f i)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp [R_zero]
  | cons i s ih => simp only [map_cons, sum_cons, R_add, ih]

/-- The order of the cuts interleaves, but every commutative test sees
precisely the product of the two distributions. -/
theorem join_record (A B : Forest h) (f : List ℕ → ℚ) (comm : Invariant f) :
    R (A+B) f = R A (fun μ => R B (fun ν => f (μ++ν))) := by
  induction hn : size A + size B using Nat.strong_induction_on generalizing A B f with
  | ind n ih =>
    by_cases z : n = 0
    · have a : size A = 0 := by omega
      have b : size B = 0 := by omega
      rw [R, size_add, a, b, zero_add, law, R, a, law, R, b, law]
      rfl
    have w : 0 < size (A+B) := by rw [size_add]; omega
    apply mul_left_cancel₀ (show (size (A+B):ℚ) ≠ 0 by positivity)
    rw [prune _ w, cuts_add, Multiset.map_add, sum_add, map_map, map_map, size_add, Nat.cast_add,
      add_mul, prune_all, ← R_mul A (size B : ℚ)]
    simp_rw [prune_all B]
    rw [R_multisum A (cuts B) (fun q μ => R q.2 (fun ν => f (μ++q.1::ν)))]
    congr 1
    · apply congrArg Multiset.sum
      apply map_congr rfl
      intro q hq
      have s := (cut_spec A).2 q hq
      exact ih _ (show size q.2 + size B < n by omega) q.2 B (fun μ => f (q.1::μ))
        (fun l m t => comm _ _ (t.cons _)) rfl
    · apply congrArg Multiset.sum
      apply map_congr rfl
      intro q hq
      have s := (cut_spec B).2 q hq
      change R (q.2+A) (fun μ => f (q.1::μ)) = _
      rw [add_comm, ih _ (show size A + size q.2 < n by omega) A q.2 (fun μ => f (q.1::μ))
        (fun l m t => comm _ _ (t.cons _)) rfl]
      apply R_congr
      intro μ _
      apply R_congr
      intro ν _
      exact comm _ _ (List.perm_middle.symm)

theorem multiply (A B : Forest h) (p : ℕ → ℚ) :
    powerSum (A+B) p = powerSum A p * powerSum B p := by
  have inv : Invariant (fun μ => (μ.map p).prod) := fun _ _ e => (e.map p).prod_eq
  unfold powerSum
  rw [join_record A B _ inv, mul_comm, ← R_mul]
  apply R_congr
  intro μ _
  simp only [List.map_append, List.prod_append, R_mul]
  ring

private theorem raise_comm (x : Vec d) (i j : Fin d) (k t : ℕ) :
    raise (raise x i k) j t = raise (raise x j t) i k := by
  funext l
  simp only [raise]
  exact add_right_comm _ _ _

theorem cycle_comm (f : Degrees d → ℚ) (k t : ℕ) :
    cycleStep k (cycleStep t f) = cycleStep t (cycleStep k f) := by
  funext s
  simp only [cycleStep, Finset.mul_sum, ← Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [raise_comm s.1 j i k t, raise_comm s.2 j i k t]
  ring

theorem cycle_order (f : Degrees d → ℚ) : Invariant (fun μ => distribute μ f) := by
  intro l m e
  induction e generalizing f with
  | nil => rfl
  | cons k _ ih => exact ih (cycleStep k f)
  | swap k t l => exact congrArg (distribute l) (cycle_comm f k t)
  | trans _ _ a b => exact (a f).trans (b f)

theorem add_leaf (F : Forest (h+1)) (f : List ℕ → ℚ) (hf : Invariant f) :
    R (F + leaf h) f = R F (fun μ => f (1::μ)) := by
  rw [add_comm F, join_record _ _ _ hf]
  have e : ∀ g, R (leaf h) g = g [1] := by
    intro g
    rw [R, size_leaf, law, leaf, cuts_root, size_zero, cuts_zero]
    simp [law]
  rw [e]; rfl

theorem pieri (F : Forest (h+1)) (a b : Vec (d+1)) :
    spectrum (F + leaf h) _ a b = action 1 (spectrum F) a b := by
  rw [spectrum, add_leaf F (χ a b) (cycle_order (minor a b)), cut_action]

end Bonsai
