module

public import Record.Schur.AlphaPower

@[expose] public section

/-! A coefficientwise separation argument. If A has negative constant and
nonnegative remaining coefficients, A*B cannot have nonnegative coefficients
for *any* B having even one strictly positive coefficient. -/
noncomputable section
namespace Bonsai.Alphabet
open JT Polynomial Finset
variable {h : ℕ}

def Separated (p : Pol) := p.coeff 0 < 0 ∧ ∀ k : ℕ, 0 < k → 0 ≤ p.coeff k

theorem Separated.bad {p q : Pol} (hp : Separated p) (hq : ∃ i, 0 < q.coeff i) :
    ¬ Nonneg (p*q) := by
  classical
  let j := Nat.find hq
  have hj : 0 < q.coeff j := Nat.find_spec hq
  intro nn
  have g := nn j
  rw [coeff_mul] at g
  let s := Finset.antidiagonal j
  have hm : (0,j) ∈ s := by simp [s]
  rw [← Finset.add_sum_erase s _ hm] at g
  have hsum : (∑ v ∈ s.erase (0,j), p.coeff v.1 * q.coeff v.2) ≤ 0 := by
    apply sum_nonpos
    rintro ⟨x,y⟩ hxy
    obtain ⟨hne,h⟩ := mem_erase.mp hxy
    have e : x+y=j := mem_antidiagonal.mp h
    have pos : 0 < x := by
      by_contra! h0
      exact hne (Prod.ext (by change x=0;omega) (by change y=j;omega))
    exact mul_nonpos_of_nonneg_of_nonpos (hp.2 x pos)
      (le_of_not_gt (Nat.find_min hq (show y < j by omega)))
  exact (add_neg_of_neg_of_nonpos (mul_neg_of_neg_of_pos hp.1 hj) hsum).not_ge g

theorem positive_some_coeff {p : Pol} {x : ℚ} (hx : 0 ≤ x) (e : 0 < eval x p) :
    ∃ i, 0 < p.coeff i := by
  by_contra! h
  rw [eval_eq_sum_range] at e
  exact e.not_ge (sum_nonpos fun i _ => mul_nonpos_of_nonpos_of_nonneg (h i) (pow_nonneg hx i))

def natural (x : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => if i%2=0 then x^(i+1)+4 else x^(i+1)-4

theorem eval_natural {x : ℕ} (hx : 4 ≤ x) (k : ℕ) :
    eval (x:ℚ) (colour 4 k) = (natural x k:ℚ) := by
  cases k with
  | zero => simp [colour,natural]
  | succ i =>
    have h4 : 4 ≤ x^(i+1) := hx.trans (Nat.le_self_pow (by omega) x)
    rw [natural,colour,eval_add,eval_pow,eval_X,eval_mul,eval_pow,eval_neg,eval_one,eval_natCast]
    rcases Nat.even_or_odd i with e|e
    · rw [ite_eq_left (Nat.even_iff.mp e),e.neg_one_pow];push_cast;ring
    · rw [ite_eq_right (show i%2 ≠ 0 by rw [Nat.odd_iff.mp e];decide),e.neg_one_pow,
        Nat.cast_sub h4];push_cast;ring

theorem raw_nat (F : Forest h) (x : ℕ) (hx : 4 ≤ x) :
    eval (x:ℚ) (raw 4 F) = (value F (natural x):ℚ) := by
  rw [raw_eval,value_eval]
  simp only [eval_natural hx]

theorem raw_five_pos (F : Forest h) : 0 < eval 5 (raw 4 F) := by
  have e (i : ℕ) (hi : 0 < i) : 0 < natural 5 i := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
    have h : 5 ≤ 5^(j+1) := Nat.le_self_pow (by omega) 5
    rw [natural];split <;> omega
  have pos (μ : List ℕ) (hp : ∀ i ∈ μ, 0 < i) : 0 < (μ.map (natural 5)).prod := by
    induction μ with
    | nil => simp
    | cons i μ ih =>
      rw [List.map_cons,List.prod_cons]
      exact Nat.mul_pos (e i (hp i (by simp))) (ih fun j hj => hp j (List.mem_cons_of_mem _ hj))
  have pos' : 0 < value F (natural 5) := by
    have sub : ∀ s : Multiset (List ℕ), (∀ μ ∈ s, ∀ i ∈ μ, 0 < i) →
        s.card ≤ (s.map fun μ => (μ.map (natural 5)).prod).sum := by
      intro s
      induction s using Multiset.induction_on with
      | empty => simp
      | cons μ s ih =>
        intro hs
        rw [Multiset.card_cons,Multiset.map_cons,Multiset.sum_cons]
        have h1 := pos μ (hs μ (by simp))
        have h2 := ih (fun ν hν => hs ν (Multiset.mem_cons_of_mem hν))
        omega
    have v := sub _ (fun μ hm => ((words_spec F).2 μ hm).2.2)
    rw [(words_spec F).1] at v
    exact lt_of_lt_of_le (Nat.factorial_pos _) v
  have eq := raw_nat F 5 (by decide)
  norm_num at eq
  rw [eq];exact_mod_cast pos'

theorem spec_five_pos (F : Forest h) : 0 < eval 5 (spec 4 (record F)) := by
  rw [spec_record,eval_mul,eval_C]
  exact mul_pos (by positivity) (raw_five_pos F)

theorem separated_blocker {F : Forest h} (bad : Separated (raw 4 F)) (G : Forest h) :
    ¬SchurPositive (F+G) := by
  intro ok
  have g := record_nonneg 4 ok
  rw [spec_product,spec_record 4 F,mul_assoc] at g
  have pos : 0 < (((size F).factorial:ℚ)⁻¹) := by positivity
  apply bad.bad (positive_some_coeff (by norm_num) (spec_five_pos G))
  intro k
  have u := g k
  rw [coeff_C_mul] at u
  exact nonneg_of_mul_nonneg_right u pos
end Bonsai.Alphabet
