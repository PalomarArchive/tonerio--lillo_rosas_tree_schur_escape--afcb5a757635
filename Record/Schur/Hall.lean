module

public import Record.Broom.Support
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! The free polynomial presentation ℚ[h₁,h₂,…] of symmetric functions
(with an unused generator X₀). E_n denotes the coefficient of t^n in H(t)⁻¹,
so E_n = (-1)^n e_n. The Hall adjoint to multiplying by p_k is the derivation
sending h_n to h_(n-k). It is constructed by a univariate infinitesimal shift. -/
noncomputable section
namespace Bonsai.JT
open MvPolynomial Finset
@[simp] theorem H0 : H 0 = 1 := rfl
@[simp] theorem part_zero (f : ℕ → Sym) (n : ℕ) : part f n 0 = f n := by simp [part]

@[simp] theorem E0 : E 0 = 1 := by rw [E]

def conv (f g : ℕ → Sym) (n : ℕ) := ∑ i ∈ range (n+1), f i * g (n-i)

theorem conv_succ (f g : ℕ → Sym) (n : ℕ) : conv f g (n+1) =
    (∑ i ∈ range (n+1), f (i+1) * g (n-i)) + f 0 * g (n+1) := by
  rw [conv, sum_range_succ']; simp

theorem inverse (n : ℕ) : conv H E n = if n = 0 then 1 else 0 := by
  cases n with
  | zero => simp [conv]
  | succ n => rw [conv_succ,E,H0]; simp

theorem conv_comm (f g : ℕ → Sym) (n : ℕ) : conv f g n = conv g f n := by
  unfold conv
  rw [← sum_range_reflect (fun i => f i * g (n-i))]
  apply sum_congr rfl
  intro i hi
  rw [Nat.add_sub_cancel, show n-(n-i) = i by simp at hi; omega,mul_comm]

theorem conv_shift (f g : ℕ → Sym) (n k : ℕ) :
    conv (fun i => part f i k) g n = part (conv f g) n k := by
  by_cases h : k ≤ n
  · rw [part,ite_eq_left h]
    unfold conv
    conv => lhs; arg 1; rw [show n+1 = k+(n-k+1) by omega]
    rw [sum_range_add]
    have e : (∑ i ∈ range k, part f i k * g (n-i)) = 0 := by
      apply sum_eq_zero
      intro i hi
      simp [part,not_le_of_gt (mem_range.mp hi)]
    rw [e,zero_add]
    apply sum_congr rfl
    intro i _
    simp [part, Nat.sub_add_eq]
  · rw [part,ite_eq_right h]
    apply sum_eq_zero
    intro i hi
    simp at hi
    simp [part,show ¬k ≤ i by omega]

theorem conv_unshift (f g : ℕ → Sym) (n k : ℕ) :
    conv (fun i => part f i k) g n = conv f (fun i => part g i k) n := by
  rw [conv_shift,conv_comm f (fun i => part g i k),conv_shift]
  simp only [part,conv_comm g f]

theorem conv_cancel {f g : ℕ → Sym} (h : ∀ n, conv H f n = conv H g n) : f = g := by
  funext n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    specialize h n
    cases n with
    | zero => simpa [conv] using h
    | succ n =>
      rw [conv_succ,conv_succ,H0,one_mul,one_mul] at h
      have e : (∑ i ∈ range (n+1), H (i+1)*f (n-i)) = ∑ i ∈ range (n+1), H (i+1)*g (n-i) := by
        apply sum_congr rfl
        intro i _
        rw [ih _ (by omega)]
      exact add_left_cancel (e ▸ h)

def shift (k : ℕ) : Sym →+* Polynomial Sym :=
  eval₂Hom (Polynomial.C.comp C) fun i => Polynomial.C (X i) + Polynomial.X * Polynomial.C (part H i k)

def delta (k : ℕ) (p : Sym) : Sym :=
  Polynomial.eval 0 (Polynomial.derivative (shift k p))

theorem shift_zero (k : ℕ) (p : Sym) : Polynomial.eval 0 (shift k p) = p := by
  have he : (Polynomial.evalRingHom (0:Sym)).comp (shift k) = RingHom.id Sym := by
    apply MvPolynomial.ringHom_ext <;> intro x <;> simp [shift]
  exact DFunLike.congr_fun he p

@[simp] theorem d_C (k : ℕ) (r : ℚ) : delta k (C r) = 0 := by simp [delta,shift]
@[simp] theorem d_zero (k : ℕ) : delta k 0 = 0 := by simp [delta]
@[simp] theorem d_one (k : ℕ) : delta k 1 = 0 := by simp [delta]
@[simp] theorem d_add (k : ℕ) (p q : Sym) : delta k (p+q) = delta k p + delta k q := by simp [delta]
@[simp] theorem d_neg (k : ℕ) (p : Sym) : delta k (-p) = -delta k p := by simp [delta]

theorem d_mul (k : ℕ) (p q : Sym) : delta k (p*q) = delta k p*q + p*delta k q := by
  simp only [delta,map_mul,Polynomial.derivative_mul,Polynomial.eval_add,Polynomial.eval_mul,shift_zero]

theorem d_left (k : ℕ) (r : ℚ) (p : Sym) : delta k (C r*p) = C r * delta k p := by
  rw [d_mul,d_C,zero_mul,zero_add]

theorem d_sum {ι : Type} (k : ℕ) (s : Finset ι) (p : ι → Sym) :
    delta k (∑ i ∈ s, p i) = ∑ i ∈ s, delta k (p i) := by
  classical
  induction s using Finset.induction_on <;> simp_all

theorem d_H {k : ℕ} (hk : 0 < k) (n : ℕ) : delta k (H n) = part H n k := by
  by_cases e : n = 0
  · subst n; simp [part,hk.ne']
  · rw [H,ite_eq_right e]
    simp [delta,shift,Polynomial.derivative_mul]

theorem d_E {k : ℕ} (hk : 0 < k) (n : ℕ) : delta k (E n) = -part E n k := by
  have aux : (fun i => delta k (E i)) = fun i => -part E i k := by
    apply conv_cancel
    intro j
    have hz : delta k (conv H E j) = 0 := by rw [inverse]; split <;> simp
    have eq : conv (fun i => part H i k) E j + conv H (fun i => delta k (E i)) j = 0 := by
      simpa only [conv,d_sum,d_mul,d_H hk,sum_add_distrib] using hz
    rw [conv_unshift] at eq
    rw [eq_neg_of_add_eq_zero_right eq]
    simp [conv]
  exact congrFun aux n

theorem d_part {k : ℕ} (hk : 0 < k) (n x : ℕ) :
    delta k (part H n x) = part H n (x+k) ∧ delta k (part E n x) = -part E n (x+k) := by
  by_cases h : x ≤ n
  · simp only [part,ite_eq_left h,d_H hk,d_E hk]
    simp only [show k ≤ n-x ↔ x+k ≤ n by omega,Nat.sub_sub, and_self]
  · simp [part,h,show ¬x+k ≤ n by omega]

def eps : Sym →+* ℚ := MvPolynomial.eval (fun _ => 0)

@[simp] theorem eps_H (n : ℕ) : eps (H n) = if n = 0 then 1 else 0 := by
  simp [eps,H,apply_ite]
@[simp] theorem eps_E (n : ℕ) : eps (E n) = if n = 0 then 1 else 0 := by
  cases n with
  | zero => simp
  | succ n => rw [E]; simp

theorem eps_part (n x : ℕ) : eps (part H n x) = (if x = n then 1 else 0) ∧
    eps (part E n x) = (if x = n then 1 else 0) := by
  simp only [part,apply_ite eps,eps_H,eps_E,map_zero]
  split_ifs <;> simp <;> omega

/-- The Hall functional ⟨p_μ, -⟩ in the complete presentation. -/
def hall : List ℕ → Sym → ℚ
  | [], p => eps p
  | k::μ, p => hall μ (delta k p)

@[simp] theorem hall_zero (μ : List ℕ) : hall μ 0 = 0 := by induction μ <;> simp_all [hall]
@[simp] theorem hall_add (μ : List ℕ) (p q : Sym) : hall μ (p+q) = hall μ p + hall μ q := by
  induction μ generalizing p q <;> simp_all [hall]

theorem hall_scalar (μ : List ℕ) (r : ℚ) (p : Sym) : hall μ (C r*p) = r*hall μ p := by
  induction μ generalizing p with
  | nil => simp [hall,eps]
  | cons k μ ih => rw [hall,d_left,ih,hall]

theorem hall_sum {ι : Type} (μ : List ℕ) (s : Finset ι) (p : ι → Sym) :
    hall μ (∑ i ∈ s, p i) = ∑ i ∈ s, hall μ (p i) := by
  classical
  induction s using Finset.induction_on <;> simp_all
end Bonsai.JT
