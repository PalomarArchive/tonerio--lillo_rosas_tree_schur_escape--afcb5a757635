module

public import Record.Schur.Transport

@[expose] public section

/-! The next hook and the minimal elbow, for an arbitrary forest. One sign is
especially easy to get wrong: one-box contributions to B and D have opposite
signs. The formal value D(∅)=-1 accounts for deleting a whole tail. -/
noncomputable section
namespace Bonsai.Harmonic
open Moves Stem Multiset
variable {h : ℕ}

def nextHook (t : ℕ) (F : Forest h) := (-1:ℚ)^(size F-1) *
  spectrum (plant (t+1) F) 1 ![t+1] ![size F-1]

def elbow (t : ℕ) (F : Forest h) :=
  if size F = 0 then -1 else (-1:ℚ)^(size F)*
    spectrum (plant (t+1) F) 2 ![t,0] ![size F-1,0]

theorem next_eq (t : ℕ) (F : Forest h) : nextHook t F =
    (-1:ℚ)^(size F-1)*schur (plant (t+1) F) ((t+2)::List.replicate (size F-1) 1) := by
  rw [row_witness (t+1)]; rfl

theorem elbow_eq (t : ℕ) (F : Forest h) (ht : 0 < t) (hf : 2 ≤ size F) :
    elbow t F = (-1:ℚ)^(size F)*schur (plant (t+1) F) ((t+1)::2::List.replicate (size F-2) 1) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
  rw [elbow,ite_eq_right (by omega),elbow_witness,show size F-2+1 = size F-1 by omega]

theorem sign_sq (n : ℕ) : (-1:ℚ)^n*(-1)^n = 1 := by rw [← mul_pow]; norm_num

theorem next_zero (t : ℕ) (F : Forest h) (hf : size F = 0) : nextHook t F = 0 := by
  unfold nextHook
  rw [wrong_size _ _ _ (by rw [Brooms.h_weight,plant_size,hf]; omega),mul_zero]

theorem next_cut (t : ℕ) (F : Forest h) (q : ℕ × Forest h) (hq : q ∈ cuts F) :
    (-1:ℚ)^(size F-1)*action q.1 (spectrum (plant (t+1) q.2)) ![t+1] ![size F-1] =
    (if q.1 = 1 then lead t q.2 else 0) - nextHook t q.2 := by
  obtain ⟨hp,he⟩ := (cut_spec F).2 _ hq
  let G := plant (t+1) q.2
  have l : (-1:ℚ)^(size F-1) * (if q.1 ≤ t+1 then
      spectrum G 1 (lower ![t+1] 0 q.1) ![size F-1] else 0) =
      if q.1 = 1 then lead t q.2 else 0 := by
    by_cases e : q.1 = 1
    · have v : lower ![t+1] 0 q.1 = ![t] := by
        funext i; rw [Subsingleton.elim i 0];simp [lower,e]
      rw [ite_eq_left (by omega),ite_eq_left e,v,lead,row_witness,show size F-1 = size q.2 by omega]
    · rw [ite_eq_right e]
      split
      · have z : spectrum G 1 (lower ![t+1] 0 q.1) ![size F-1] = 0 := by
          apply support _ (by omega)
          intro i
          rw [Subsingleton.elim i 0]
          simp [lower]; omega
        rw [z,mul_zero]
      · rw [mul_zero]
  have r : (-1:ℚ)^(size F-1) * (if q.1 ≤ size F-1 then
      (-1:ℚ)^(q.1-1) * spectrum G 1 ![t+1] (lower ![size F-1] 0 q.1) else 0) = -nextHook t q.2 := by
    split
    · have v : lower ![size F-1] 0 q.1 = ![size q.2-1] := by
        funext i; rw [Subsingleton.elim i 0];simp only [lower,Function.update_self,Matrix.cons_val_zero];omega
      rw [← mul_assoc,v,show size F-1 = q.1+(size q.2-1) by omega,drop_sign _ _ hp,neg_mul]
      rfl
    · rw [next_zero _ _ (by omega),mul_zero,neg_zero]
  have ne : q.1 ≠ t+1+(size F-1)+1 := by omega
  simp only [action,Nat.reduceAdd,Fin.sum_univ_one]
  erw [ite_eq_right ne,add_zero,mul_add,l,r,sub_eq_add_neg]

theorem next_step (t : ℕ) (F : Forest h) (hf : 0 < size F) :
    ((t+1+size F:ℕ):ℚ)*nextHook t F = (if size F = 1 then ((t+1:ℕ):ℚ) else 1) +
      ((cuts F).map fun q => (if q.1 = 1 then lead t q.2 else 0) - nextHook t q.2).sum := by
  have w : weight ![t+1] ![size F-1] = t+1+size F := by rw [Brooms.h_weight];omega
  have seed : (-1:ℚ)^(size F-1)*source (t+1+size F) (t+1) ![t+1] ![size F-1] =
      if size F = 1 then ((t+1:ℕ):ℚ) else 1 := by
    rw [source₁ w (by omega) (by omega)]
    by_cases h1 : size F = 1
    · simp [h1]
    · have ne : size F-1 ≠ 0 := by omega
      simp [ne,h1,sign_sq]
  rw [nextHook,mul_left_comm,stem_rule F (by omega),mul_add,seed,← sum_map_mul_left]
  congr 1
  apply congrArg Multiset.sum
  exact map_congr rfl (next_cut t F)

private theorem action2 (k a b : ℕ) (hk : 0 < k) (f : Spectrum) :
    action k f ![a,0] ![b,0] =
    (if k ≤ a then f 2 ![a-k,0] ![b,0] else 0) +
    (if k ≤ b then (-1:ℚ)^(k-1)*f 2 ![a,0] ![b-k,0] else 0) +
    (((if k = a+b+1 then sign (0:Fin 2) 0 ![b,0]*f 1 ![0] ![0] else 0) +
      (if k = b+1 then (-1:ℚ)^(b+1)*f 1 ![a] ![0] else 0)) +
     ((if k = a+1 then -f 1 ![0] ![b] else 0) +
      (if k = 1 then f 1 ![a] ![b] else 0))) := by
  have low (u : ℕ) : lower ![u,0] 0 k = ![u-k,0] := by
    funext i;fin_cases i <;> simp [lower]
  have X (u : ℕ) : dropAt (d:=1) ![u,0] 0 = ![0] := by
    funext i; fin_cases i; rfl
  have Y (u : ℕ) : dropAt (d:=1) ![u,0] 1 = ![u] := by
    funext i; fin_cases i; rfl
  rw [action]
  erw [Fin.sum_univ_two,Fin.sum_univ_two,Fin.sum_univ_two,Fin.sum_univ_two,Fin.sum_univ_two,
    low a,low b,X a,Y a,Y b]
  simp [not_le.mpr hk,pow_succ,sign,neg_mul]
  ring_nf
  exact add_comm _ _

theorem elbow_cut (t : ℕ) (F : Forest h) (ht : 0 < t) (hf : 2 ≤ size F)
    (q : ℕ × Forest h) (hq : q ∈ cuts F) :
    (-1:ℚ)^(size F)*action q.1 (spectrum (plant (t+1) q.2)) ![t,0] ![size F-1,0] =
      -(if q.1 = 1 then lead t q.2 else 0) - elbow t q.2 := by
  obtain ⟨hp,he⟩ := (cut_spec F).2 _ hq
  let G := plant (t+1) q.2
  have sa : spectrum G 2 ![t-q.1,0] ![size F-1,0] = 0 := by
    apply support _ (by omega)
    intro i;fin_cases i <;> simp <;> omega
  have sb : spectrum G 1 ![0] ![size F-1] = 0 := by
    apply support _ (by omega)
    intro i; fin_cases i; simp;omega
  have l : (-1:ℚ)^(size F)*(if q.1=1 then spectrum G 1 ![t] ![size F-1] else 0) =
      -(if q.1=1 then lead t q.2 else 0) := by
    split
    · rw [lead,row_witness,show size F-1 = size q.2 by omega,← he]
      rw [show q.1+size q.2 = size q.2+1 by omega,pow_succ]
      unfold G;ring
    · simp
  have rr : (-1:ℚ)^(size F)*((if q.1 ≤ size F-1 then
        (-1:ℚ)^(q.1-1)*spectrum G 2 ![t,0] ![size F-1-q.1,0] else 0) +
        (if q.1 = size F then (-1:ℚ)^(size F)*spectrum G 1 ![t] ![0] else 0)) = -elbow t q.2 := by
    by_cases h0 : size q.2 = 0
    · have a : spectrum G 1 ![t] ![0] = 1 := by
        have st := lead_step t q.2
        have z : cuts q.2 = 0 := card_eq_zero.mp ((cut_spec q.2).1.trans h0)
        rw [lead,row_witness,h0,z] at st
        simp at st
        exact mul_left_cancel₀ (show (t:ℚ)+1 ≠ 0 by positivity) (by simpa [G] using st)
      rw [ite_eq_right (by omega),ite_eq_left (by omega),zero_add,← mul_assoc,sign_sq,a,
        elbow,ite_eq_left h0];ring
    · rw [ite_eq_left (by omega),ite_eq_right (by omega),add_zero,← mul_assoc,← he,
        drop_sign _ _ hp,neg_mul,elbow,ite_eq_right h0,show q.1+size q.2-1-q.1 = size q.2-1 by omega]
  rw [action2 _ _ _ hp]
  have ne : q.1 ≠ t+(size F-1)+1 := by omega
  rw [show size F-1+1 = size F by omega,ite_eq_right ne]
  change (-1:ℚ)^(size F) * ((if q.1 ≤ t then spectrum G 2 _ _ else 0) + _ +
    ((0+_) + ((if q.1 = t+1 then -spectrum G 1 ![0] ![size F-1] else 0)+_))) = _
  rw [sa,sb,neg_zero,ite_self,ite_self,zero_add,zero_add,zero_add,← add_assoc,mul_add,rr,l]
  ring

theorem elbow_step (t : ℕ) (F : Forest h) (ht : 0 < t) (hf : 2 ≤ size F) :
    ((t+1+size F:ℕ):ℚ)*elbow t F = -1 +
      ((cuts F).map fun q => -(if q.1 = 1 then lead t q.2 else 0) - elbow t q.2).sum := by
  have w : weight ![t,0] ![size F-1,0] = t+1+size F := by rw [Brooms.q_weight];omega
  have seed : (-1:ℚ)^(size F)*source (t+1+size F) (t+1) ![t,0] ![size F-1,0] = -1 := by
    rw [source₂ w (by omega)]
    have h : size F-1 ≠ 0 := by omega
    simp [h,ht]
    rw [show size F = size F-1+1 by omega,pow_succ]
    have := sign_sq (size F-1)
    simp only [Nat.add_sub_cancel];linear_combination -this
  rw [elbow,ite_eq_right (by omega),mul_left_comm,stem_rule F (by omega),mul_add,seed,← sum_map_mul_left]
  congr 1
  apply congrArg Multiset.sum
  exact map_congr rfl (elbow_cut t F ht hf)
end Bonsai.Harmonic
