module

public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.List
public import Record.Schur.InfiniteBlockers

@[expose] public section

/-! A negative first hook is incompatible even with a negative partner.
Unlike the leading-product rule, this theorem needs no sign assumption about
the other components. It uses the rational root separator at one odd colour. -/
noncomputable section
namespace Bonsai.HookProduct
open JT Alphabet Polynomial Harmonic
variable {h : ℕ}

def indicator (r x : ℕ) : ℚ := if x = r then 1 else 0

theorem painted (μ : List ℕ) (hp : ∀ k ∈ μ, 0 < k) (r : ℕ) :
    (coloured 1 μ).coeff r = paint μ (indicator r) := by
  induction μ generalizing r with
  | nil => simp [coloured,paint,indicator,coeff_one,eq_comm]
  | cons k μ ih =>
    have hk := hp k (by simp)
    have hm := fun j (hj : j ∈ μ) => hp j (List.mem_cons_of_mem _ hj)
    have p : colour 1 k = X^k+C ((-1:ℚ)^(k-1)) := by
      obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
      simp [colour]
    have eq : coloured 1 (k::μ) = colour 1 k * coloured 1 μ := by simp [coloured]
    rw [eq,p,add_mul,coeff_add,coeff_X_pow_mul',coeff_C_mul,paint,paint_add,paint_mul,ih hm r]
    congr 1
    split
    · rw [ih hm];apply paint_congr
      intro i _;unfold indicator;split_ifs <;> first | rfl | omega
    · rw [show (fun x => indicator r (x+k)) = fun _ => 0 by
        funext i; rw [indicator,ite_eq_right (by omega)]]
      simpa using (paint_mul μ 0 (fun _ => 0)).symm

theorem spec_coeff (F : Forest h) (r : ℕ) :
    (spec 1 (record F)).coeff r = integrate F (indicator r) := by
  have all (s : Multiset (List ℕ)) : ((s.map (coloured 1)).sum).coeff r =
      (s.map fun μ => (coloured 1 μ).coeff r).sum := by
    induction s using Multiset.induction_on <;> simp_all
  have marks : ((words (size F) F).map fun μ => (coloured 1 μ).coeff r).sum =
      ((size F).factorial:ℚ)*integrate F (indicator r) := by
    unfold integrate R
    rw [← scale_words]
    apply congrArg Multiset.sum;apply Multiset.map_congr rfl
    intro μ hm
    exact painted μ ((words_spec F).2 _ hm).2.2 r
  rw [spec_record,coeff_C_mul,raw,all,marks,inv_mul_cancel_left₀ (by positivity)]

theorem power_strict (F : Forest h) (p : ℕ → ℚ) (pos : ∀ k, 0 < k → 0 < p k) :
    0 < powerSum F p := by
  have e := scale_words (size F) F (fun μ => (μ.map p).prod)
  have aux (s : Multiset (List ℕ)) (hs : ∀ μ ∈ s, ∀ k ∈ μ, 0 < k) :
      (0:ℚ) ≤ (s.map fun μ => (μ.map p).prod).sum ∧
      (0 < s.card → (0:ℚ) < (s.map fun μ => (μ.map p).prod).sum) := by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons μ s ih =>
      have a : 0 < (μ.map p).prod := by
        apply List.prod_pos
        intro x hx
        obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hx
        exact pos k (hs _ (by simp) k hk)
      have b := (ih (fun ν hν => hs ν (Multiset.mem_cons_of_mem hν))).1
      rw [Multiset.map_cons,Multiset.sum_cons]
      exact ⟨add_nonneg a.le b,fun _ => add_pos_of_pos_of_nonneg a b⟩
  have g := (aux _ (fun μ hμ => ((words_spec F).2 μ hμ).2.2)).2 (by rw [(words_spec F).1];positivity)
  rw [e] at g
  exact pos_of_mul_pos_right g (by positivity)

theorem test_five (F : Forest h) : 0 < eval 5 (spec 1 (record F)) := by
  rw [spec_eval]
  apply power_strict
  intro k hk
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have h : (5:ℚ)^1 ≤ 5^(i+1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have s : (-1:ℚ) ≤ (-1)^i := by
    rcases Nat.even_or_odd i with t|t
    · rw [t.neg_one_pow]; norm_num
    · rw [t.neg_one_pow]
  simp [colour]
  linarith

theorem no_mask {F : Forest h} (G : Forest h) {a : ℕ} (ha : a < size F)
    (low : ∀ i < a, coef F i = 0) (bad : coef F a < 0) : ¬SchurPositive (F+G) := by
  have e := leading_of F ha low
  have l (i : ℕ) (hi : i < a) : (spec 1 (record F)).coeff i = 0 := by
    rw [spec_coeff,e (indicator i) (fun j hj => by simp [indicator,show j ≠ i by omega])]
    simp [indicator,hi.ne']
  obtain ⟨q,hq⟩ := X_pow_dvd_iff.mpr l
  have neg : eval 0 q < 0 := by
    have p := e (indicator a) (fun j hj => by simp [indicator,hj.ne'])
    rw [← spec_coeff,hq,coeff_X_pow_mul',ite_eq_left le_rfl,Nat.sub_self,coeff_zero_eq_eval_zero] at p
    simpa [indicator] using p.trans_lt (show coef F a * indicator a a < 0 by simpa [indicator] using bad)
  have pos := test_five F
  rw [hq,eval_mul,eval_pow,eval_X] at pos
  intro ok
  have nn := record_nonneg 1 ok
  rw [spec_product,hq,mul_assoc] at nn
  apply crosses neg (pos_of_mul_pos_right pos (by positivity)) (test_five G)
  intro k
  simpa only [coeff_X_pow_mul] using nn (k+a)

theorem stem_blocker (t : ℕ) (F : Forest h) (bad :
    schur (plant (t+1) F) ((t+1)::List.replicate (size F) 1) < 0)
    (G : Forest (h+(t+1))) : ¬SchurPositive (plant (t+1) F + G) := by
  apply no_mask G _ (stem_low t F)
  · rw [coef,Stem.plant_size,Nat.add_sub_cancel_left];exact bad
  · rw [Stem.plant_size];omega

theorem odd_binary_blocker (t : ℕ) (A B : Forest h) (odd : Odd (size (root A+root B)))
    (G : Forest ((h+1)+(t+1))) : ¬SchurPositive (plant (t+1) (root A+root B) + G) :=
  stem_blocker _ _ (binary_obstruction t A B odd).1 G

theorem even_branch_blocker (F : Forest (h+1)) (ev : Even (size (root F))) (br : 2 ≤ F.card)
    (ns : F ≠ F.card • leaf h) (G : Forest (h+2)) : ¬SchurPositive (root F+G) := by
  have neg : schur (root F) (List.replicate (size (root F)) 1) < 0 :=
    lt_of_not_ge fun v => ns (branch_star F ev br v)
  rw [size_root,List.replicate_succ] at neg
  exact stem_blocker 0 F neg G
end Bonsai.HookProduct
