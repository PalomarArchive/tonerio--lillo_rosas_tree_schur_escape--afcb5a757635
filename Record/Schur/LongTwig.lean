module

public import Record.Schur.StrictOdd

@[expose] public section

/-! Opposite to the initial-stem exclusion: an embedded long stretch *below*
a branch, followed by an arbitrary terminal forest. The equal-column
specialization vanishes because of a zero factor on the adjoint side. -/
noncomputable section
namespace Bonsai.Twig
open Polynomial Harmonic Alphabet JT
variable {h d b : ℕ}

theorem kill (F : Forest h) (r j : ℕ) (lo : j < d) (hi : d ≤ j+r) :
    mean (X^j * profile d (plant r F)) = 0 := by
  induction r generalizing j with
  | zero => omega
  | succ r ih =>
    rw [plant,graft]
    apply mul_left_cancel₀ (show (j:ℚ)+1 ≠ 0 by positivity)
    rw [graft_moment,mul_zero]
    by_cases e : j+1 = d
    · rw [← e,Nat.cast_add,Nat.cast_one,sub_self,zero_mul]
    · rw [ih _ (by omega) (by omega),mul_zero]

/-- A distinguished planted subtree with at least d vertices in its stem.
The second index is exactly the number of vertices outside that subtree. -/
inductive HasTwig (d : ℕ) : {h : ℕ} → Forest h → ℕ → Prop where
  | hole {h : ℕ} (F : Forest h) (r : ℕ) (le : d ≤ r) : HasTwig d (plant r F) 0
  | outer {h b : ℕ} {F : Forest h} : HasTwig d F b → HasTwig d (root F) (b+1)
  | side {h b : ℕ} {F : Forest h} (G : Forest h) : HasTwig d F b → HasTwig d (F+G) (b+size G)

theorem mul_moment {p q : P} (j : ℕ) (le : j+q.natDegree+b < d)
    (h : ∀ i, i+b < d → mean (X^i*p) = 0) : mean (X^j * (p*q)) = 0 := by
  have sub (s : Finset ℕ) (hs : ∀ x ∈ s, x ≤ q.natDegree) :
      mean (X^j * (p * (∑ i ∈ s, C (q.coeff i)*X^i))) = 0 := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      have bi := hs i (Finset.mem_insert_self ..)
      rw [Finset.sum_insert hi,mul_add,mul_add,mean_add,ih (fun x hx => hs x (Finset.mem_insert_of_mem hx)),
        add_zero,show X^j*(p*(C (q.coeff i)*X^i)) = C (q.coeff i)*(X^(j+i)*p) by rw [pow_add];ring,
        mean_C,h _ (by omega),mul_zero]
  have t := sub (Finset.range (q.natDegree+1)) (fun x hx => Nat.le_of_lt_succ (Finset.mem_range.mp hx))
  rw [← q.as_sum_range_C_mul_X_pow] at t
  exact t

theorem vanish_moments {F : Forest h} (t : HasTwig d F b) (j : ℕ) (lt : j+b < d) :
    mean (X^j * profile d F) = 0 := by
  induction t generalizing j with
  | hole F r le => exact kill _ _ _ (by omega) (by omega)
  | outer t ih =>
    rw [graft]
    apply mul_left_cancel₀ (show (j:ℚ)+1 ≠ 0 by positivity)
    rw [graft_moment,ih _ (by omega),mul_zero,mul_zero]
  | side G t ih =>
    rw [disjoint]
    exact mul_moment j (by have := degree_profile d G; omega) ih

theorem zero_twig {F : Forest h} (t : HasTwig d F b) (lt : b < d) :
    eval 0 (spec d (record (root F))) = 0 := by
  have v := vanish_moments t 0 (by omega)
  rw [pow_zero,one_mul,mean,neg_eq_zero] at v
  rw [odd_eval,graft,L,eval_add,eval_mul,eval_mul,eval_X,v];ring

theorem twig_obstruction {F : Forest h} (t : HasTwig d F b) (lt : b < d)
    {l : List ℕ} (p : PartitionOf (size (root F)) l) (width : row l 0 ≤ d)
    (ne : schur (root F) l ≠ 0) : ¬SchurPositive (root F) :=
  odd_zero_excludes d (zero_twig t lt) p width ne

/-- Each extra graft increases the outside count by one. -/
theorem HasTwig.planted {F : Forest h} (t : HasTwig d F b) (s : ℕ) :
    HasTwig d (plant s F) (b+s) := by
  induction s with
  | zero => exact t
  | succ s ih => exact .outer ih

/-- A long pendant chain in either arm kills a binary split with any initial
stem. No parity restriction and no shape restriction on either terminal forest. -/
theorem long_arm (s r : ℕ) (A : Forest h) (B : Forest (h+r))
    (gt : s+1+size (root B) ≤ r+1) :
    ¬SchurPositive (plant (s+1) (root (plant r A) + root B)) := by
  let F := root (plant r A) + root B
  have t : HasTwig (r+1) F (0+size (root B)) :=
    .side (root B) (.hole A (r+1) le_rfl)
  have e := zero_twig (t.planted s) (by omega)
  have p := initial_binary s (plant r A) B
  apply odd_zero_excludes _ e (l := (s+1)::List.replicate (size F) 1)
  · change PartitionOf (size (plant (s+1) F)) _
    rw [Stem.plant_size];exact hook_partition _ _
  · change s+1 ≤ r+1; omega
  · intro he
    exact p.ne' (by change (-1:ℚ)^size F * schur (root (plant s F)) _ = 0;rw [he,mul_zero])
end Bonsai.Twig
