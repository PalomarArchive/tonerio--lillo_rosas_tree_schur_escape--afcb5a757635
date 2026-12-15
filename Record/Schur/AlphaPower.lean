module

public import Record.Schur.OddAlphabet
public import Record.Table

@[expose] public section

/-! The one-plus-d odd alphabet on cycles and forests. -/
noncomputable section
namespace Bonsai.Alphabet
open JT Polynomial Finset

def colour (d : ℕ) : ℕ → Pol
  | 0 => 0
  | k+1 => X^(k+1) + (-1)^k * (d:Pol)

theorem more (d n : ℕ) : complete (d+1) (n+1) = complete d (n+1)+complete d n := by rw [complete]

theorem alt (d n : ℕ) :
    ∑ i ∈ range (n+1), (-1:Pol)^i * complete (d+1) (n-i) = complete d n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ']
    simp only [Nat.succ_sub_succ_eq_sub,pow_succ,pow_zero,
      Nat.sub_zero,one_mul,mul_neg_one,neg_mul,sum_neg_distrib]
    rw [ih,more];ring

theorem newton (d n : ℕ) :
    ∑ i ∈ range (n+1), colour d (i+1) * complete d (n-i) = ((n:Pol)+1)*complete d (n+1) := by
  induction d generalizing n with
  | zero =>
    have eq : ∀ i ∈ range (n+1), colour 0 (i+1) * complete 0 (n-i) = (X:Pol)^(n+1) := by
      intro i hi
      have h := mem_range.mp hi
      simp [colour,complete,← pow_add,show i+1+(n-i)=n+1 by omega]
    rw [sum_congr rfl eq,sum_const,card_range,nsmul_eq_mul,complete]
    push_cast; rfl
  | succ d ih =>
    have e (i : ℕ) : colour (d+1) (i+1) = colour d (i+1) + (-1)^i := by
      simp only [colour,Nat.cast_succ];ring
    simp_rw [e,add_mul,sum_add_distrib,alt]
    have e' : (∑ i ∈ range (n+1), colour d (i+1) * complete (d+1) (n-i)) =
        ((n:Pol)+1)*complete d (n+1) + (n:Pol)*complete d n := by
      rw [← ih n]
      cases n with
      | zero => simp
      | succ n =>
        rw [sum_range_succ,sum_range_succ (fun i => colour d (i+1)*complete d (n+1-i))]
        have ex : (∑ i ∈ range (n+1), colour d (i+1)*complete (d+1) (n+1-i)) =
            (∑ i ∈ range (n+1), colour d (i+1)*complete d (n+1-i)) +
            ∑ i ∈ range (n+1),colour d (i+1)*complete d (n-i) := by
          rw [← sum_add_distrib]
          apply sum_congr rfl
          intro i hi
          have := mem_range.mp hi
          rw [show n+1-i = n-i+1 by omega,more,mul_add]
        rw [ex,ih n,Nat.sub_self,complete_zero,complete_zero,Nat.cast_succ];ring
    rw [e',more];ring

theorem newton_full (d n k : ℕ) (h : k ≤ n) :
    (k:Pol)*complete d k = ∑ j ∈ range (n+1), colour d j * spec d (part H k j) := by
  have hs : range (k+1) ⊆ range (n+1) := range_mono (by omega)
  rw [← sum_subset hs (show ∀ j ∈ range (n+1), j ∉ range (k+1) →
      colour d j * spec d (part H k j) = 0 from by
        intro j _ hj
        have t : ¬ j ≤ k := by simpa [Nat.lt_succ_iff] using hj
        simp [part,t])]
  cases k with
  | zero => simp [colour]
  | succ k =>
    rw [sum_range_succ',colour,zero_mul,add_zero,Nat.cast_succ,← newton d k]
    apply sum_congr rfl
    intro i hi
    rw [part,ite_eq_left (show i+1 ≤ k+1 from mem_range.mp hi),Nat.succ_sub_succ_eq_sub,spec_H]

/-- The abstract power generator specializes to X^k + (−1)^(k−1)d. -/
theorem spec_power (d n : ℕ) : spec d (power n) = colour d n := by
  rw [newton_p,conv,map_sum]
  trans ∑ i ∈ range (n+1), (∑ j ∈ range (n+1), colour d j * spec d (part H i j)) * spec d (E (n-i))
  · apply sum_congr rfl
    intro i hi
    rw [← newton_full _ _ _ (Nat.le_of_lt_succ (mem_range.mp hi)),map_mul,map_mul,map_natCast,spec_H]
  simp only [Finset.sum_mul,mul_assoc,← map_mul]
  rw [sum_comm,sum_eq_single_of_mem n (mem_range.mpr (Nat.lt_succ_self n))]
  · rw [← Finset.mul_sum,← map_sum]
    change colour d n * spec d (conv (fun i => part H i n) E n) = colour d n
    rw [conv_shift,part,ite_eq_left le_rfl,Nat.sub_self,inverse];simp
  · intro j hj hn
    rw [← Finset.mul_sum,← map_sum]
    change colour d j * spec d (conv (fun i => part H i j) E n) = 0
    have h := mem_range.mp hj
    rw [conv_shift,part,ite_eq_left (by omega),inverse,ite_eq_right (by omega),map_zero,mul_zero]

variable {h : ℕ}

def coloured (d : ℕ) (μ : List ℕ) : Pol := (μ.map (colour d)).prod

def raw (d : ℕ) (F : Forest h) := ((words (size F) F).map (coloured d)).sum

theorem spec_word (d : ℕ) (μ : List ℕ) : spec d (powerWord μ) = coloured d μ := by
  simp only [powerWord,coloured,map_list_prod,List.map_map,Function.comp_def,spec_power]

theorem spec_record (d : ℕ) (F : Forest h) : spec d (record F) =
    C (((size F).factorial:ℚ)⁻¹) * raw d F := by
  rw [record,map_mul,map_multiset_sum,Multiset.map_map]
  simp only [Function.comp_def,spec_word,raw]
  rw [show spec d (MvPolynomial.C (((size F).factorial:ℚ)⁻¹)) = C (((size F).factorial:ℚ)⁻¹) by
    simp [spec]]

theorem raw_eval (d : ℕ) (F : Forest h) (x : ℚ) :
    eval x (raw d F) = ((size F).factorial:ℚ) * powerSum F (fun i => eval x (colour d i)) := by
  rw [raw,eval_multisetSum,Multiset.map_map]
  simp only [Function.comp_def,coloured,eval_list_prod,List.map_map]
  rw [scale_words]; rfl

theorem spec_eval (d : ℕ) (F : Forest h) (x : ℚ) :
    eval x (spec d (record F)) = powerSum F (fun i => eval x (colour d i)) := by
  rw [spec_record,eval_mul,eval_C,raw_eval,inv_mul_cancel_left₀ (by positivity)]

theorem spec_product (d : ℕ) (F G : Forest h) :
    spec d (record (F+G)) = spec d (record F) * spec d (record G) := by
  apply Polynomial.funext
  intro x
  rw [eval_mul,spec_eval,spec_eval,spec_eval,multiply]

theorem degree_colour (d i : ℕ) : (colour d i).natDegree ≤ i := by
  cases i with
  | zero => simp [colour]
  | succ i =>
    rw [colour]
    apply (natDegree_add_le _ _).trans
    rw [max_le_iff,natDegree_X_pow]
    refine ⟨le_rfl,?_⟩
    have e : (-1:Pol)^i*(d:Pol) = C ((-1:ℚ)^i*d) := by
      rw [map_mul,map_pow,map_neg,map_one,map_natCast]
    rw [e,natDegree_C];omega

theorem degree_raw (d : ℕ) (F : Forest h) : (raw d F).natDegree ≤ size F := by
  have bd (μ : List ℕ) : (coloured d μ).natDegree ≤ μ.sum := by
    induction μ with
    | nil => simp [coloured]
    | cons a μ ih => rw [coloured,List.map_cons,List.prod_cons,List.sum_cons];
                     exact natDegree_mul_le.trans (Nat.add_le_add (degree_colour d a) ih)
  suffices ∀ s : Multiset (List ℕ), (∀ μ ∈ s, μ.sum = size F) → ((s.map (coloured d)).sum).natDegree ≤ size F
      from this _ (fun μ hm => ((words_spec F).2 μ hm).1)
  intro s
  induction s using Multiset.induction_on with
  | empty => simp
  | cons μ s ih =>
    intro h
    rw [Multiset.map_cons,Multiset.sum_cons]
    exact (natDegree_add_le _ _).trans (max_le ((bd μ).trans (h μ (by simp)).le)
      (ih fun ν hν => h ν (Multiset.mem_cons_of_mem hν)))
end Bonsai.Alphabet
