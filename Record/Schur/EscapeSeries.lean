module

public import Record.Schur.Four

@[expose] public section

/-! Closed four-odd-variable profile of the core of the order-25 escape. -/
noncomputable section
namespace Bonsai.Four
open Polynomial Harmonic Alphabet Family JT

def Y4 : P := 5*X-4
def path2 : P := 15*X^2-20*X+6
def path3 : P := 35*X^3-60*X^2+30*X-4
def path4 : P := 70*X^4-140*X^3+90*X^2-20*X+1

theorem op_eq (p q : P) (d : 5*p+X*derivative p = derivative q) (e : eval 1 p = eval 1 q) :
    op p = q := by
  apply Harmonic.unique
  · rw [← d,op,derivative_add,derivative_mul,derivative_mul,derivative_X,derivative_ofNat,dJ]; ring
  · rw [op,eval_add,eval_mul,eval_mul,endJ,eval_X,e];ring

theorem V_leaf (i : ℕ) : V (leaf i) = Y4 := by
  rw [leaf,V_root,V_zero,op,J_one]; unfold Y4;ring

theorem V_path4 : V (path 4) = path4 := by
  have h1 : op (1:P) = Y4 := by rw [op,J_one];unfold Y4;ring
  have h2 : op Y4 = path2 := by
    apply op_eq <;> simp [Y4,path2,derivative_mul,derivative_pow] <;> norm_num [map_ofNat]; ring
  have h3 : op path2 = path3 := by
    apply op_eq <;> simp [path2,path3,derivative_mul,derivative_pow] <;> norm_num [map_ofNat]; ring
  have h4 : op path3 = path4 := by
    apply op_eq <;> simp [path3,path4,derivative_mul,derivative_pow] <;> norm_num [map_ofNat]; ring
  simp only [path,V_root,V_zero,h1,h2,h3,h4]

def core : Forest 5 := root (2 • leaf 3 + path 4)

def scaled : P := -256 -1020*Y4^2 -1315*Y4^3 +1920*Y4^4 +2706*Y4^5 +980*Y4^6 +110*Y4^7

set_option maxHeartbeats 800000 in
theorem scaled_core : 3125*V core = scaled := by
  rw [core,V_root,V_add,V_smul,V_leaf,V_path4]
  have e (p : P) : 3125*op p = op (3125*p) := by simpa using (op_nat 3125 p).symm
  rw [e]
  apply op_eq
  · simp only [scaled,Y4,path4,derivative_sub,derivative_add,derivative_neg,
      derivative_mul,derivative_ofNat,derivative_X,derivative_one,derivative_pow]
    norm_num [map_ofNat]
    ring
  · norm_num [scaled,Y4,path4]

theorem branch_value (l : ℕ) :
    eval 0 (spec 4 (record (branch l 2 4))) =
      (-1:ℚ)^(l+1)*4 * mean (Y4^l * V core) := by
  rw [odd_evaluation,size_branch _ _ _ (by decide)]
  have e : branch l 2 4 = root (l • leaf 4+core) := rfl
  rw [e,V_root,V_add,V_smul,V_leaf,op,eval_add,eval_mul,eval_mul,eval_mul,eval_X,eval_ofNat,
    show l+2+4+2 = l+8 by omega,pow_add,pow_succ,mean]
  ring

theorem Y4_moment (j : ℕ) :
    mean (Y4^j) = (1-(-4:ℚ)^(j+1))/(5*((j:ℚ)+1)) := by
  have d := mean_deriv (Y4^(j+1))
  have d4 : derivative Y4 = 5 := by simp [Y4,derivative_mul]
  have he : eval 1 Y4 = 1 := by norm_num [Y4]
  have hz : eval 0 Y4 = -4 := by norm_num [Y4]
  rw [derivative_pow,Nat.add_sub_cancel,d4,mul_right_comm,← map_ofNat (C : ℚ →+* P) (n:=5),
    ← map_mul,mean_C,eval_pow,he,one_pow,eval_pow,hz] at d
  apply (eq_div_iff (by positivity)).mpr
  push_cast at d
  linear_combination d

def fraction (j : ℕ) : ℚ := (1-(-4:ℚ)^(j+1))/(5*((j:ℚ)+1))

theorem series (l : ℕ) :
    3125 * mean (Y4^l * V core) =
    -256*fraction l - 1020*fraction (l+2) - 1315*fraction (l+3) + 1920*fraction (l+4) +
       2706*fraction (l+5) + 980*fraction (l+6) + 110*fraction (l+7) := by
  have eq : Y4^l * scaled = C (-256:ℚ)*Y4^l - C (1020:ℚ)*Y4^(l+2) - C (1315:ℚ)*Y4^(l+3) +
      C (1920:ℚ)*Y4^(l+4) + C (2706:ℚ)*Y4^(l+5) + C (980:ℚ)*Y4^(l+6) + C (110:ℚ)*Y4^(l+7) := by
    simp only [scaled,map_neg,map_ofNat,pow_add];ring
  rw [show 3125 * mean (Y4^l * V core) = mean (Y4^l * scaled) by
    rw [← scaled_core,mul_left_comm];simpa using (mean_nat 3125 (Y4^l*V core)).symm,
    eq]
  simp only [mean_add,mean_sub,mean_C,Y4_moment,fraction]
end Bonsai.Four
