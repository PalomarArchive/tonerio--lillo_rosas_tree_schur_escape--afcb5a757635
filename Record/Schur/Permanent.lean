module

public import Record.Schur.HookProducts
public import Record.Schur.LiteralPositive
public import Record.Schur.TwoArms

@[expose] public section

/-! A conditional obstruction on **all disconnected forests**, with no bound
on the number or shapes of the padding components. -/
namespace Bonsai.HookProduct
open Harmonic Stem Literal
variable {h : ℕ}

theorem stem_low (t : ℕ) (F : Forest h) : ∀ i < t, coef (plant (t+1) F) i = 0 := by
  intro i hi
  unfold coef
  apply first_row _ _ (by omega)
  · rw [plant_size]
    have q := hook_partition i (t+1+size F-(i+1))
    rwa [Nat.add_sub_of_le (by omega : i+1 ≤ t+1+size F)] at q
  · simp [row];omega

/-- A bad lowest admissible hook persists against any hook-nonnegative forest. -/
theorem stem_no_repair (t : ℕ) (F : Forest h) (G : Forest (h+(t+1)))
    (ok : HooksOK G) (bad : schur (plant (t+1) F) ((t+1)::List.replicate (size F) 1) < 0) :
    ¬SchurPositive (plant (t+1) F + G) := by
  have b : coef (plant (t+1) F) t < 0 := by
    rw [coef,plant_size,Nat.add_sub_cancel_left]; exact bad
  exact fun p => no_repair (by rw [plant_size];omega) (stem_low t F) b ok (ok_hooks _ p)

theorem odd_split_no_repair (t : ℕ) (F : Forest h) (G : Forest (h+(t+1)))
    (ok : HooksOK G) (odd : Odd (size F)) (pos : 0 < lead t F) :
    ¬SchurPositive (plant (t+1) F + G) := by
  apply stem_no_repair t F G ok
  rwa [lead,odd.neg_one_pow,neg_one_mul,neg_pos] at pos

theorem binary_no_repair (t : ℕ) (A B : Forest h) (G : Forest ((h+1)+(t+1)))
    (odd : Odd (size (root A+root B))) (ok : HooksOK G) :
    ¬ SchurPositive (plant (t+1) (root A+root B) + G) :=
  stem_no_repair t _ _ ok (binary_obstruction t A B odd).1

theorem branch_no_repair (F : Forest (h+1)) (G : Forest (h+2)) (ev : Even (size (root F)))
    (branch : 2 ≤ F.card) (notStar : F ≠ F.card • leaf h) (ok : HooksOK G) :
    ¬ SchurPositive (root F + G) := by
  have bad : schur (root F) (List.replicate (size (root F)) 1) < 0 :=
    lt_of_not_ge fun t => notStar (branch_star F ev branch t)
  rw [size_root,List.replicate_succ] at bad
  exact stem_no_repair 0 F G ok bad

/-- The even branching-root result is an iff for trees, with the root test
itself already sufficient on the non-unary subfamily. -/
theorem branch_criterion (F : Forest (h+1)) (ev : Even (size (root F))) (branch : 2 ≤ F.card) :
    SchurPositive (root F) ↔ F = F.card • leaf h := by
  refine ⟨even_rigidity F ev branch,fun e => ?_⟩
  rw [e]; exact Small.star_positive _ _

theorem binary_no_literal_repair {V : Type} [LinearOrder V] [Fintype V] {a : V → V → Prop}
    (t : ℕ) (A B : Forest h) (G : Forest ((h+1)+(t+1)))
    (odd : Odd (size (root A+root B))) (ok : SchurPositive G)
    (M : Realizes a Finset.univ (plant (t+1) (root A+root B) + G)) : ¬ JT.Positive a :=
  fun yes => binary_no_repair t A B G odd (ok_hooks _ ok) ((JT.literal_iff M).mp yes)
end Bonsai.HookProduct
