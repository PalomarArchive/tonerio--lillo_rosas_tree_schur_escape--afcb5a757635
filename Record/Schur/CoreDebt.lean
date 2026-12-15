module

public import Record.Schur.BalancedCore

@[expose] public section

/-! The balanced-column sign of the record polynomial. -/
noncomputable section
namespace Bonsai.Balanced
open Harmonic Twig Polynomial Stem JT Alphabet

def Ctree (d : ℕ) : Forest (d+2) := root (liftHeight (path d)+path (d+1)+leaf d)

theorem core_size (d : ℕ) : size (Ctree d) = 2*d+3 := by
  unfold Ctree
  rw [size_root,size_add _ (leaf d),size_add _ (path (d+1)),lift_size,size_path,size_path,size_leaf]
  omega

theorem up_bare {h n : ℕ} {F : Forest h} (b : Bare F n) : Bare (liftHeight F) n := by
  induction b with
  | empty => rw [lift_zero];exact .empty
  | next _ ih => rw [lift_root];exact .next ih

def below (d : ℕ) := profile d (liftHeight (path d)+path (d+1)+leaf d)

theorem profile_below (d : ℕ) : (↑(4:ℕ):P)*below d =
    C (1-(d:ℚ))*(Q d*Q d) + C (1-(d:ℚ))*(Q d*Q (d+1)) +
    C ((d:ℚ)+1)*(Y*Q d*Q d) + C ((d:ℚ)+1)*(Y*Q d*Q (d+1)) := by
  have l : 2*profile d (leaf d) = ((d:P)+1)*Y + (1-(d:P)) := by
    rw [leaf,graft,empty,L,J_one,Y];ring
  have r : 2*profile d (path (d+1)) = Q d + Q (d+1) := by
    rw [path,graft,balanced (bare_path d),balanced_next]
  rw [below,disjoint d _ (leaf d),disjoint d _ (path (d+1)),balanced (up_bare (bare_path d))]
  calc
    _ = Q d*(2*profile d (path (d+1)))*(2*profile d (leaf d)) := by push_cast;ring
    _ = _ := by rw [l,r];simp only [map_sub,map_one,map_natCast,map_add];ring

theorem integral_below (d : ℕ) :
    4*(2*(d:ℚ)+1)*(2*d+3)*mean (below d) = 4+d-(d:ℚ)^2 := by
  have e := congrArg mean (profile_below d)
  simp only [mean_nat,mean_add,mean_C,orth (show d < d+1 by omega),same_orth] at e
  push_cast at e
  linear_combination (2*(d:ℚ)+1)*(2*(d:ℚ)+3)*e +
    (1-(d:ℚ))*(2*(d:ℚ)+3)*(norm_Q d) + ((d:ℚ)+1)*(cross_Q d)

theorem core_identity (d : ℕ) :
    eval 0 (spec d (record (Ctree d))) =
    (d:ℚ)*(4+d-(d:ℚ)^2)/(4*(2*(d:ℚ)+1)*(2*d+3)) := by
  rw [odd_eval,core_size,show 2*d+3=2*(d+1)+1 by omega,pow_succ,pow_mul]
  have e : eval 0 (profile d (Ctree d)) = -(d:ℚ)*mean (below d) := by
    rw [Ctree,graft,L,eval_add,eval_mul,eval_mul,eval_X,eval_natCast,mean,below];ring
  rw [e]
  apply (eq_div_iff (by positivity)).mpr
  linear_combination (d:ℚ)*integral_below d

theorem core_negative (d : ℕ) (hd : 3 ≤ d) : eval 0 (spec d (record (Ctree d))) < 0 := by
  rw [core_identity]
  have h : (3:ℚ) ≤ d := by exact_mod_cast hd
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by linarith) (by nlinarith)) (by positivity)
end Bonsai.Balanced
