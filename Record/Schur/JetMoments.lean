module

public import Record.Schur.Marked

@[expose] public section

/-! Exact rational integral formulas for the two lowest hooks and elbow on
arbitrary unordered forests, including the virtual empty-tail correction. -/
noncomputable section
namespace Bonsai.Harmonic
open Polynomial Multiset Moves Stem
variable {h : ℕ}

def rho (t : ℕ) (F : Forest h) (f : Forest h → ℚ) :=
  (↑(t+1+size F):ℚ) * f F + ((cuts F).map fun q => f q.2).sum

def single (F : Forest h) (f : Forest h → ℚ) :=
  ((cuts F).map fun q => if q.1 = 1 then f q.2 else 0).sum

def phi (t : ℕ) (m : Forest h → P) (F : Forest h) := mean (X^t*m F)

theorem rho_inj (t : ℕ) {f g : Forest h → ℚ} (a : ∀ F, rho t F f = rho t F g) : f = g := by
  funext F
  induction F using WellFounded.induction (measure (size (h:=h))).wf with
  | h F ih =>
    specialize a F
    have e : ((cuts F).map fun q => f q.2).sum = ((cuts F).map fun q => g q.2).sum := by
      apply congrArg Multiset.sum;apply map_congr rfl
      intro q hq
      have sp := (cut_spec F).2 q hq
      exact ih _ (show size q.2 < size F by omega)
    rw [rho,rho,e] at a
    exact mul_left_cancel₀ (by positivity) (add_right_cancel a)

theorem rho_add (t : ℕ) (F : Forest h) (f g : Forest h → ℚ) :
    rho t F (fun A => f A+g A) = rho t F f+rho t F g := by
  simp only [rho,sum_map_add];ring

theorem rho_sub (t : ℕ) (F : Forest h) (f g : Forest h → ℚ) :
    rho t F (fun A => f A-g A) = rho t F f-rho t F g := by
  simp only [rho,sub_eq_add_neg,sum_map_add,sum_map_neg];ring

theorem rho_mul (t : ℕ) (F : Forest h) (a : ℚ) (f : Forest h → ℚ) :
    rho t F (fun G => a*f G) = a*rho t F f := by
  simp only [rho,sum_map_mul_left];ring

theorem single_lead (t : ℕ) (F : Forest h) :
    single F (lead t) = single F (phi t W) + (t:ℚ)*single F (phi t U) := by
  rw [single,single,single,← sum_map_mul_left,← sum_map_add]
  apply congrArg Multiset.sum; apply map_congr rfl
  intro q _
  split
  · exact transport _ _
  · ring

theorem rho_W (t : ℕ) (F : Forest h) : rho t F (phi t W) = 1 := by
  rw [rho,show (↑(t+1+size F):ℚ) = (size F:ℚ)+t+1 by push_cast;ring]
  exact add_eq_of_eq_sub (moment_eq t F)

theorem rho_U (t : ℕ) (F : Forest h) : rho t F (phi t U) = if size F=0 then 1 else 0 := by
  rw [rho,show (↑(t+1+size F):ℚ) = (size F:ℚ)+t+1 by push_cast;ring]
  exact add_eq_of_eq_sub (umoment_eq t F)

theorem rho_jet (t : ℕ) (F : Forest h) (b m : Forest h → P) (leaf : Bool) (a : JetEq b m leaf F) :
    rho t F (phi t m) = eval 1 (m F) - (if leaf then single F (phi t b) else 0) := by
  have e : derivative (X^(t+1)*m F) = (↑(t+1+size F):P)*(X^t*m F) +
      X^t*((cuts F).map fun q => m q.2 + if leaf=true ∧ q.1=1 then b q.2 else 0).sum := by
    rw [derivative_mul,derivative_X_pow_succ,pow_succ,mul_assoc (X^t) X,
      show X*derivative (m F) = _ from a]
    simp only [_root_.map_add,map_natCast,map_one,Nat.cast_add,Nat.cast_one];ring
  have he := mean_deriv (X^(t+1)*m F)
  rw [e,mean_add,mean_nat,← sum_map_mul_left,mean_sum] at he
  simp only [eval_mul,eval_pow,eval_X,one_pow,one_mul,zero_pow (Nat.succ_ne_zero t),zero_mul,sub_zero] at he
  have eq : ((cuts F).map (fun q => mean (X^t*(m q.2 + if leaf=true ∧ q.1=1 then b q.2 else 0)))).sum =
      ((cuts F).map fun q => phi t m q.2).sum + (if leaf then single F (phi t b) else 0) := by
    cases leaf with
    | false => simp [phi]
    | true =>
      rw [ite_eq_left rfl,single,← sum_map_add]
      apply congrArg Multiset.sum;apply map_congr rfl
      intro q _
      simp only [true_and,phi]
      split <;> simp [mul_add]
  rw [eq,← add_assoc] at he
  exact eq_sub_of_add_eq he

theorem rho_next (t : ℕ) (F : Forest h) :
    rho t F (nextHook t) = (if size F=0 then 0 else if size F=1 then (↑(t+1:ℕ):ℚ) else 1) +
      single F (lead t) := by
  by_cases h0 : size F=0
  · have z := Multiset.card_eq_zero.mp ((cut_spec F).1.trans h0)
    simp [rho,next_zero t F h0,single,h0,z]
  · rw [rho,next_step t F (Nat.pos_of_ne_zero h0),ite_eq_right h0,single]
    simp only [sub_eq_add_neg,sum_map_add,sum_map_neg]; ring

theorem rho_elbow (t : ℕ) (F : Forest h) (ht : 0 < t) :
    rho t F (elbow t) = (if size F=0 then -((t+1:ℕ):ℚ) else if size F=1 then 0 else -1) -
      single F (lead t) := by
  by_cases h0 : size F=0
  · have z := Multiset.card_eq_zero.mp ((cut_spec F).1.trans h0)
    simp [rho,elbow,single,h0,z]
  by_cases h1 : size F=1
  · have hz : elbow t F = 0 := by
      rw [elbow,ite_eq_right h0,h1,Nat.sub_self]
      rw [repeat_right _ _ _ (i:=0) (j:=1) (by decide) rfl,mul_zero]
    rw [rho,hz,mul_zero,zero_add,ite_eq_right h0,ite_eq_left h1,zero_sub,single,← sum_map_neg]
    apply congrArg Multiset.sum;apply map_congr rfl
    intro q hq
    obtain ⟨_,eq⟩ := (cut_spec F).2 q hq
    have e : size q.2 = 0 := by omega
    have c := lead_step t q.2
    have z := Multiset.card_eq_zero.mp ((cut_spec q.2).1.trans e)
    rw [e,z] at c
    have one : lead t q.2 = 1 := mul_left_cancel₀ (show ((t+1:ℕ):ℚ) ≠ 0 by positivity)
      (by simpa using c)
    rw [elbow,ite_eq_left e,ite_eq_left (show q.1 = 1 by omega),one]
  · rw [rho,elbow_step t F ht (by omega),ite_eq_right h0,ite_eq_right h1,single]
    simp only [sub_eq_add_neg,sum_map_add,sum_map_neg];ring

/-- Formula for the next hook, including the branching-root test m=1. -/
theorem next_formula (t : ℕ) (F : Forest h) : nextHook t F =
    phi t W F - phi t PW F - phi t U F + t*(phi t saved F - phi t PU F) := by
  suffices nextHook (h:=h) t = (fun G => phi t W G - phi t PW G - phi t U G +
      t*(phi t saved G - phi t PU G)) from congrFun this F
  apply rho_inj t
  intro G
  rw [rho_next,single_lead,rho_add,rho_sub,rho_sub,rho_W,rho_U,rho_mul,rho_sub,
    rho_jet _ _ W PW true (jet_PW G),rho_jet _ _ U PU true (jet_PU G),
    rho_jet _ _ U saved false (jet_saved G),(ends G).1,(ends G).2.1,(ends G).2.2]
  simp only [Bool.false_eq_true,↓reduceIte]
  split_ifs <;> first | omega | push_cast;ring

/-- Formula for the elbow on the minimum row. -/
theorem elbow_formula (t : ℕ) (F : Forest h) (ht : 0 < t) : elbow t F =
    phi t PW F + t*phi t PU F + phi t saved F - lead t F := by
  suffices elbow (h:=h) t = (fun G => phi t PW G + t*phi t PU G + phi t saved G - lead t G)
    from congrFun this F
  apply rho_inj t
  intro G
  have er : rho t G (lead t) = if size G = 0 then ((t+1:ℕ):ℚ) else 1 := by
    rw [rho,lead_step];ring
  rw [rho_elbow _ _ ht,single_lead,rho_sub,er,rho_add,rho_add,rho_mul,
    rho_jet _ _ W PW true (jet_PW G),rho_jet _ _ U PU true (jet_PU G),
    rho_jet _ _ U saved false (jet_saved G),(ends G).1,(ends G).2.1,(ends G).2.2]
  simp only [Bool.false_eq_true,↓reduceIte]
  split_ifs <;> first | omega | push_cast;ring

theorem rim_sum (t : ℕ) (F : Forest h) (ht : 0 < t) :
    nextHook t F + elbow t F = ((t:ℚ)+1)*(phi t saved F - phi t U F) := by
  rw [next_formula,elbow_formula _ _ ht,transport]
  unfold phi moment umoment;ring
end Bonsai.Harmonic
