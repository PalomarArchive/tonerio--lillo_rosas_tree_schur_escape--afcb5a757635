module

public import Record.Schur.Pair
public import Record.Small

@[expose] public section

/-! An all-orders classification with a prescribed first binary split and
arbitrary path lengths. The formal argument never assumes a generating
function for stars, the two-arm formula, or an interpolation certificate. -/
noncomputable section
namespace Bonsai.Harmonic
open Polynomial Stem
variable {h a b : ℕ} {A B : Forest h}

theorem mean_pow (j : ℕ) : mean (X^j) = 1/((j:ℚ)+1) := by
  have e := mean_deriv (X^(j+1))
  rw [derivative_X_pow_succ,mean_C,eval_pow,eval_pow,eval_X,eval_X,one_pow,
    zero_pow (Nat.succ_ne_zero j),sub_zero] at e
  exact (eq_div_iff (by positivity)).mpr (by rw [mul_comm];exact e)

def ab (t a b : ℕ) : ℚ :=
  let z := (t:ℚ)+a+b
  (((a:ℚ)+1)*(b+1))/(z+3) - (((a:ℚ)+1)*b+a*(b+1))/(z+2) + (a:ℚ)*b/(z+1)

theorem ab_mean (t : ℕ) (ha : Bare A a) (hb : Bare B b) :
    phi (t+2) W (A+B) = ab t a b := by
  let n := t+a+b
  have e : X^(t+2)*W (A+B) =
      C (((a:ℚ)+1)*(b+1))*X^(n+2) - C (((a:ℚ)+1)*b+a*(b+1))*X^(n+1) + C ((a:ℚ)*b)*X^n := by
    calc
      _ = X^t*(X*W A)*(X*W B) := by rw [W_add,pow_add];ring
      _ = _ := by
        rw [bare_W ha,bare_W hb]
        simp only [n,pow_add,map_add,map_one,map_mul,map_natCast];ring
  rw [phi,e,mean_add,mean_sub,mean_C,mean_C,mean_C,mean_pow,mean_pow,mean_pow]
  unfold n ab;push_cast;ring

theorem ab_mark (t : ℕ) (ha : Bare A (a+1)) (hb : Bare B b) :
    mean (X^(t+2) * (PW A*W B)) = ab (t+1) a b - ab t a b := by
  obtain ⟨S,hs,e⟩ := bare_pre ha
  rw [← ab_mean (t+1) hs hb,← ab_mean t hs hb,phi,phi,W_add,e,← mean_sub]
  congr 1
  ring

theorem arm0_zeta (t : ℕ) (ha : Bare A (a+1)) : zeta (t+2) (A+0) =
    ab t (a+1) 0 - (ab (t+1) a 0 - ab t a 0) := by
  rw [zeta,ab_mean _ ha .empty,← ab_mark t ha (Bare.empty (h:=h)),phi,PW_add,PW_empty]
  simp

theorem arms_zeta (t : ℕ) (ha : Bare A (a+1)) (hb : Bare B (b+1)) :
    zeta (t+2) (A+B) = ab t (a+1) (b+1) -
      ((ab (t+1) a (b+1) - ab t a (b+1)) + (ab (t+1) b (a+1) - ab t b (a+1))) := by
  rw [zeta,ab_mean t ha hb,phi,PW_add,mul_add,mean_add,ab_mark t ha hb,
    mul_comm (W A), ab_mark t hb ha]

theorem saved_moment (t : ℕ) (ha : Bare A (a+1)) (hb : Bare B (b+1)) :
    phi t saved (root A+root B) - phi t U (root A+root B) =
    let z := (t:ℚ)+a+b
    1/(z+5) - 2/(z+4) + 1/(z+3) := by
  rw [phi,phi,saved_add,bare_saved ha (by omega),bare_saved hb (by omega),U_add,
    mul_add,mean_add,add_sub_cancel_right,bare_U ha,bare_U hb]
  rw [show X^t * ((X-1)*X^(a+1)*((X-1)*X^(b+1))) =
      (X^(t+a+b+4) - (↑(2:ℕ):P)*X^(t+a+b+3) + X^(t+a+b+2)) by simp only [pow_add];push_cast;ring,
    mean_add,mean_sub,mean_nat,mean_pow,mean_pow,mean_pow]
  push_cast;ring

theorem saved_moment0 (t : ℕ) (ha : Bare A (a+1)) :
    phi t saved (root A+leaf h) - phi t U (root A+leaf h) =
    1/((t:ℚ)+a+4)-1/((t:ℚ)+a+3) := by
  rw [phi,phi,saved_add,bare_saved ha (by omega),U_add,mul_add,mean_add,
    add_sub_cancel_left,leaf,saved_root,U_zero,mul_one,bare_U ha]
  rw [show (X:P)^t * ((X-1)*X^(a+1)*X) = X^(t+a+3) - X^(t+a+2) by simp only [pow_add];ring,
    mean_sub,mean_pow,mean_pow]
  push_cast;ring

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2600000 in
theorem two_next_both (t : ℕ) (ha : Bare A (a+1)) (hb : Bare B (b+1)) :
    let n := (t:ℚ)+a+b+5
    n*(n-1)*(n-2)*(n-3)*nextHook t (root A+root B) =
      n*(n+1)*t + 2*n*((a:ℚ)*b+a+b) + 6*((a:ℚ)+2)*(b+2) := by
  rw [pair_next,arms_zeta _ ha hb,saved_moment _ ha hb]
  dsimp only [ab]
  push_cast
  let z : ℚ := t+a+b
  have hz : 0 ≤ z := by unfold z;positivity
  simp only [show (t:ℚ)+(a+1)+(b+1)=z+2 by unfold z;ring,
    show (t:ℚ)+1+a+(b+1)=z+2 by unfold z;ring,
    show (t:ℚ)+1+b+(a+1)=z+2 by unfold z;ring,
    show (t:ℚ)+a+(b+1)=z+1 by unfold z;ring,
    show (t:ℚ)+b+(a+1)=z+1 by unfold z;ring]
  change (z+5)*(z+5-1)*(z+5-2)*(z+5-3)*(_ + ((t:ℚ)+1)*(1/(z+5)-2/(z+4)+1/(z+3))) = _
  simp only [show z+2+3=z+5 by ring,show z+2+2=z+4 by ring,show z+2+1=z+3 by ring,
    show z+1+3=z+4 by ring,show z+1+2=z+3 by ring,show z+1+1=z+2 by ring]
  field_simp
  unfold z
  ring

set_option maxHeartbeats 800000 in
theorem two_next_one (t : ℕ) (ha : Bare A (a+1)) :
    let n := (t:ℚ)+a+4
    n*(n-1)*(n-2)*nextHook t (root A+leaf h) = 2*((t:ℚ)+2) := by
  rw [leaf,pair_next,arm0_zeta _ ha]
  erw [saved_moment0 _ ha]
  dsimp only [ab]
  push_cast
  simp only [add_zero,mul_zero,zero_div,zero_add,mul_one,
    show (t:ℚ)+1+a=t+(a+1:ℚ) by ring,
    show (t:ℚ)+(a+1)+3=t+(a:ℚ)+4 by ring,show (t:ℚ)+(a+1)+2=t+(a:ℚ)+3 by ring]
  field_simp
  ring

theorem two_next_pos (t : ℕ) (ha : Bare A a) (hb : Bare B b) (p : 0 < a+b) :
    0 < nextHook t (root A+root B) := by
  have short {h a : ℕ} {A : Forest h} (e : Bare A (a+1)) : 0 < nextHook t (root A+leaf h) := by
    have eq := two_next_one t e
    dsimp only at eq
    have g := eq.trans_gt (by positivity)
    exact pos_of_mul_pos_right g (by
      have z1 : (0:ℚ) < t+a+4-1 := by linarith
      have z2 : (0:ℚ) < t+a+4-2 := by linarith
      positivity)
  cases a with
  | zero =>
    cases ha
    cases b with
    | zero => omega
    | succ b => rw [add_comm _ (root B)];exact short hb
  | succ a =>
    cases b with
    | zero => cases hb;exact short ha
    | succ b =>
      have eq := two_next_both t ha hb
      dsimp only at eq
      have g := eq.trans_gt (by positivity)
      exact pos_of_mul_pos_right g (by
        have h1 : (0:ℚ) < t+a+b+5-1 := by linarith
        have h2 : (0:ℚ) < t+a+b+5-2 := by linarith
        have h3 : (0:ℚ) < t+a+b+5-3 := by linarith
        positivity)

theorem two_path_arms_bad (t : ℕ) (ha : Bare A a) (hb : Bare B b) (p : 0 < a+b) :
    ¬SchurPositive (plant (t+1) (root A+root B)) := by
  let F := root A+root B
  rcases Nat.even_or_odd (size F) with ev|od
  · have hk : 2 ≤ size F := by unfold F;rw [size_add,size_root,size_root];omega
    have hh : 0 < nextHook t F := two_next_pos t ha hb p
    have ho : Odd (size F-1) := by rw [Nat.odd_iff,Nat.even_iff] at *;omega
    rw [next_eq,ho.neg_one_pow,neg_one_mul,neg_pos] at hh
    intro ok
    apply hh.not_ge
    apply ok
    rw [plant_size,show t+1+size F=t+1+1+(size F-1) by omega]
    exact hook_partition _ _
  · exact (binary_obstruction t A B od).2

/-- An unbounded iff in the literal two-arm class, no bound on either arm or stem. -/
theorem two_arm_criterion (t : ℕ) (ha : Bare A a) (hb : Bare B b) :
    SchurPositive (plant (t+1) (root A+root B)) ↔ t = 0 ∧ a = 0 ∧ b = 0 := by
  constructor
  · intro ok
    have z : ¬0 < a+b := fun w => two_path_arms_bad t ha hb w ok
    obtain ⟨rfl,rfl⟩ : a = 0 ∧ b = 0 := by omega
    cases ha;cases hb
    refine ⟨?_,rfl,rfl⟩
    by_contra h0
    have ht : 0 < t := Nat.pos_of_ne_zero h0
    let F : Forest (h+1) := root (0:Forest h)+root (0:Forest h)
    have e : size F = 2 := by unfold F;rw [size_add,size_root,size_zero]
    have ne : elbow t F < 0 := by
      unfold F
      rw [pair_elbow t _ _ ht,zeta]
      simp [phi,mean_pow];positivity
    rw [elbow_eq t F ht (by omega),e] at ne
    norm_num at ne
    apply ne.not_ge
    apply ok
    change PartitionOf (size (plant (t+1) F)) _
    rw [plant_size,e]
    simp [PartitionOf];omega
  · rintro ⟨rfl,rfl,rfl⟩
    cases ha; cases hb
    apply Small.through_three
    rw [plant_size,size_add,size_root,size_zero]
end Bonsai.Harmonic
