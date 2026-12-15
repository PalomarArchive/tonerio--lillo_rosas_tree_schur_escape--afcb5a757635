module

public import Record.Schur.Polarity

@[expose] public section

/-! Interpolate the specializations of the trees of orders 25 and 27 in one
ordinary variable. Record.Table supplies all sample values in the kernel.
One negative constant and nonnegative remaining coefficients give
an obstruction to every disjoint partner. -/
namespace Bonsai.Alphabet
open Polynomial Family
noncomputable section

def fromList : List ℤ → Pol
  | [] => 0
  | a::as => C (a:ℚ) + X * fromList as

theorem list_degree (a : ℤ) (as : List ℤ) : (fromList (a::as)).natDegree ≤ as.length := by
  induction as generalizing a with
  | nil => simp [fromList]
  | cons b bs ih =>
    rw [fromList,List.length_cons]
    apply (natDegree_add_le _ _).trans
    rw [max_le_iff,natDegree_C]
    exact ⟨by omega,natDegree_mul_le.trans (by rw [natDegree_X];have := ih b;omega)⟩

theorem list_positive (as : List ℤ) (ok : ∀ a ∈ as, 0 ≤ a) : Nonneg (fromList as) := by
  induction as with
  | nil => exact pos_zero
  | cons a as ih =>
    have ht := ih (fun x hx => ok x (List.mem_cons_of_mem _ hx))
    intro i
    rw [fromList,coeff_add]
    cases i with
    | zero => simp; exact ok _ (by simp)
    | succ i => rw [coeff_C,ite_eq_right (by omega),zero_add,coeff_X_mul];exact ht i

theorem list_separated (a : ℤ) (as : List ℤ) (ha : a < 0) (ok : ∀ x ∈ as, 0 ≤ x) :
    Separated (fromList (a::as)) := by
  constructor
  · simp [fromList,ha]
  · intro i hi
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
    rw [fromList,coeff_add,coeff_C,ite_eq_right (by omega),zero_add,coeff_X_mul]
    exact list_positive as ok i

end

def horner (x : ℕ) : List ℤ → ℤ
  | [] => 0
  | a::as => a + x*horner x as

def packedValue (r x : ℕ) := (Table.table (fun k u => natural x k * u) r).two.v

def points (r : ℕ) (c : List ℤ) (i : ℕ) :=
  decide ((packedValue r (i+4) : ℤ) = horner (i+4) c)

noncomputable section

theorem list_eval (x : ℕ) (as : List ℤ) :
    Polynomial.eval (x:ℚ) (fromList as) = (horner x as:ℚ) := by
  induction as with
  | nil => simp [fromList,horner]
  | cons a as ih => simp [fromList,ih,horner]

theorem points_eq (r : ℕ) (c : List ℤ) (i : ℕ) (e : points r c i = true) :
    Polynomial.eval (↑(i+4:ℕ):ℚ) (raw 4 (branch r 2 4)) =
      Polynomial.eval (↑(i+4:ℕ):ℚ) (fromList c) := by
  have eq := of_decide_eq_true e
  have act : Table.Acts (fun k u => natural (i+4) k * u) (natural (i+4)) := fun _ _ _ => rfl
  have t : packedValue r (i+4) = value (branch r 2 4) (natural (i+4)) :=
    (Table.table_correct act r).two 4 (by decide)
  rw [raw_nat _ _ (by omega),list_eval,← t,← eq]
  simp

theorem interpolate (r : ℕ) (a : ℤ) (as : List ℤ) (len : as.length = r+8)
    (ok : (List.range (r+9)).all (points r (a::as)) = true) :
    raw 4 (branch r 2 4) = fromList (a::as) := by
  apply Polynomial.eq_of_natDegree_lt_card_of_eval_eq _ _
    (f := fun i : Fin (r+9) => (↑(i.val+4:ℕ) : ℚ))
  · intro i j e
    exact Fin.ext (Nat.add_right_cancel (Nat.cast_injective (R:=ℚ) e))
  · intro i
    exact points_eq _ _ i.val (List.all_eq_true.mp ok i.val (List.mem_range.mpr i.isLt))
  · rw [Fintype.card_fin]
    have e := degree_raw 4 (branch r 2 4)
    rw [size_branch _ _ _ (by decide)] at e
    have := list_degree a as
    omega

end
end Bonsai.Alphabet
