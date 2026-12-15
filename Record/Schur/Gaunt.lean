module

public import Record.Schur.Harmonic
public import Mathlib.Algebra.Order.Field.Basic

@[expose] public section

/-! The two-index lowering identity implies nonnegative linearization. The
resolvent shrinks all low coefficients, leaving a positive multiple of Q_N. -/
noncomputable section
open Polynomial
namespace Bonsai.Harmonic

inductive Mix (n : ℕ) : P → Prop where
  | zero : Mix n 0
  | basis (k : ℕ) (h : k ≤ n) : Mix n (Q k)
  | add {p q} : Mix n p → Mix n q → Mix n (p+q)
  | scale {p} (r : ℚ) : 0 ≤ r → Mix n p → Mix n (C r*p)

variable {p q : P} {n m k : ℕ}

theorem Mix.up (h : Mix n p) (le : n ≤ m) : Mix m p := by
  induction h with
  | zero => exact .zero
  | basis k hk => exact .basis k (hk.trans le)
  | add _ _ il ir => exact .add il ir
  | scale r hr _ ih => exact .scale r hr ih

/-- The spectral ratio is computed on the rational numbers, not with truncated
polynomial division. The range used is 0 ≤ k ≤ n and N = n+2. -/
theorem ratio (le : k ≤ n) : ∃ r : ℚ, 0 ≤ r ∧ r ≤ 1 ∧
    (((n:P)+2)*(n+3)-k*(k+1))*C r = ((n:P)+2)*(n+1)-k*(k+1) := by
  let s := ((n:ℚ)+2)*(n+1)-k*(k+1)
  let t := ((n:ℚ)+2)*(n+3)-k*(k+1)
  have hk : (k:ℚ) ≤ n := by exact_mod_cast le
  have hs : 0 < s := sub_pos.mpr (mul_lt_mul_of_lt_of_le_of_nonneg_of_pos
    (by linarith : (k:ℚ) < n+2) (by linarith) (by positivity) (by positivity))
  have hst : s ≤ t := by unfold s t; nlinarith
  have ht := lt_of_lt_of_le hs hst
  refine ⟨s/t,div_nonneg hs.le ht.le,(div_le_one ht).mpr hst,?_⟩
  have e' : t * (s / t) = s := by field_simp
  simpa only [map_mul,map_add,map_sub,map_natCast,map_ofNat,map_one] using
    congrArg (C : ℚ →+* P) (show (((n:ℚ)+2)*(n+3)-k*(k+1)) * (s/t) =
      ((n:ℚ)+2)*(n+1)-k*(k+1) from e')

theorem Mix.resolve (h : Mix n p) : ∃ q : P, Mix n q ∧ q.eval 1 ≤ p.eval 1 ∧
    ((n:P)+2)*(n+3)*q - D q = ((n:P)+2)*(n+1)*p - D p := by
  induction h with
  | zero => exact ⟨0,.zero,le_rfl,by ring⟩
  | basis k hk =>
    obtain ⟨r,hr,hr',eq⟩ := ratio hk
    refine ⟨C r * Q k,.scale r hr (.basis k hk),by simpa using hr',?_⟩
    rw [D_C,eigen]
    linear_combination Q k * eq
  | @add p q _ _ il ir =>
    obtain ⟨u,hu,le,eu⟩ := il
    obtain ⟨v,hv,le',ev⟩ := ir
    refine ⟨u+v,.add hu hv,by simpa only [eval_add] using add_le_add le le',?_⟩
    rw [D_add,D_add]
    linear_combination eu + ev
  | scale r hr _ ih =>
    obtain ⟨u,hu,le,eu⟩ := ih
    refine ⟨C r*u,.scale r hr hu,by simpa using mul_le_mul_of_nonneg_left le hr,?_⟩
    rw [D_C,D_C]
    linear_combination C r * eu

/-- Legendre product linearization, sufficient also at ties and zeros. -/
theorem gaunt (a b : ℕ) : Mix (a+b) (Q a*Q b) := by
  induction a generalizing b with
  | zero => simpa using (Mix.basis (n := b) b le_rfl)
  | succ a ih =>
    cases b with
    | zero => simpa using (Mix.basis (n := a+1) (a+1) le_rfl)
    | succ b =>
      obtain ⟨q,hq,le,e⟩ := (ih b).resolve
      let p := Q (a+1)*Q (b+1)
      let n := a+b+2
      have he : D (p-q) = (n:P)*(n+1)*(p-q) := by
        unfold p n
        push_cast at e ⊢
        rw [D_sub]
        linear_combination e - pair_lower a b
      have hp : 0 ≤ eval 1 (p-q) := by
        rw [eval_sub]
        exact sub_nonneg.mpr (by simpa [p] using le)
      change Mix _ p
      rw [show a+1+(b+1) = n by unfold n; omega]
      have g := Mix.scale _ hp (Mix.basis n (n := n) le_rfl)
      rw [← eigen_unique _ n he] at g
      exact (sub_add_cancel p q) ▸ Mix.add g (hq.up (by unfold n; omega))

def Pos (p : P) := ∃ n, Mix n p

theorem pos_Q (k : ℕ) : Pos (Q k) := ⟨k,.basis _ le_rfl⟩
theorem pos_zero : Pos 0 := ⟨0,.zero⟩
theorem pos_one : Pos 1 := pos_Q 0

theorem Pos.add (h : Pos p) (g : Pos q) : Pos (p+q) := by
  obtain ⟨n,h⟩ := h
  obtain ⟨m,g⟩ := g
  exact ⟨max n m,.add (h.up (le_max_left ..)) (g.up (le_max_right ..))⟩

theorem Pos.scale (h : Pos p) {r : ℚ} (hr : 0 ≤ r) : Pos (C r*p) := by
  obtain ⟨n,h⟩ := h
  exact ⟨n,.scale _ hr h⟩

theorem Pos.mul (h : Pos p) (g : Pos q) : Pos (p*q) := by
  obtain ⟨n,h⟩ := h
  obtain ⟨m,g⟩ := g
  induction h with
  | zero => rw [zero_mul]; exact pos_zero
  | basis i _ =>
    induction g with
    | zero => rw [mul_zero]; exact pos_zero
    | basis j _ => exact ⟨_,gaunt i j⟩
    | add _ _ il ir => rw [mul_add]; exact il.add ir
    | scale r h _ ih => rw [mul_left_comm]; exact ih.scale h
  | add _ _ il ir => rw [add_mul]; exact il.add ir
  | scale r h _ ih => rw [mul_assoc]; exact ih.scale h

/-- A certified strictly positive Q_k summand. -/
def Has (k : ℕ) (p : P) := ∃ (c : ℚ) (q : P), 0 < c ∧ Pos q ∧ p = C c * Q k + q

theorem has_Q (k : ℕ) : Has k (Q k) := ⟨1,0,by norm_num,pos_zero,by simp⟩

theorem Has.pos (h : Has k p) : Pos p := by
  obtain ⟨c,q,hc,hq,rfl⟩ := h
  exact ((pos_Q _).scale hc.le).add hq

theorem Has.add (h : Has k p) (g : Pos q) : Has k (p+q) := by
  obtain ⟨c,r,hc,hr,rfl⟩ := h
  exact ⟨c,r+q,hc,hr.add g,add_assoc ..⟩

theorem Has.scale (h : Has k p) {r : ℚ} (hr : 0 < r) : Has k (C r*p) := by
  obtain ⟨c,q,hc,hq,rfl⟩ := h
  exact ⟨r*c,C r*q,mul_pos hr hc,hq.scale hr.le,by rw [map_mul,mul_add,mul_assoc]⟩

theorem Has.pair (h : Has n p) (g : Has m q) (w : Has k (Q n*Q m)) : Has k (p*q) := by
  obtain ⟨a,s,ha,hs,rfl⟩ := h
  obtain ⟨b,t,hb,ht,rfl⟩ := g
  have c := (w.scale (mul_pos ha hb)).add
    ((((pos_Q n).scale ha.le).mul ht).add (hs.mul (((pos_Q m).scale hb.le).add ht)))
  rw [map_mul] at c
  convert c using 1
  ring

theorem Has.zero_mul (h : Has 0 p) (g : Has k q) : Has k (p*q) :=
  h.pair g (by simpa using has_Q k)

theorem square1 : Q 1 * Q 1 = C (1/3:ℚ)*Q 0 + C (2/3:ℚ)*Q 2 := by
  have h := raise_Q 1
  norm_num [dY] at h
  have hc : C (1/3:ℚ)*3 = (1:P) := by
    simpa only [map_mul,map_one,map_ofNat] using congrArg (C : ℚ →+* P) (show (1/3:ℚ)*3 = 1 by norm_num)
  have hc' : C (2/3:ℚ) = 2*C (1/3:ℚ) := by
    simpa only [map_mul,map_one,map_ofNat] using congrArg (C : ℚ →+* P) (show (2/3:ℚ) = 2*(1/3:ℚ) by norm_num)
  rw [hc',Q_one,Q_zero]
  linear_combination -C (1/3:ℚ) * h - Y^2 * hc + C (1/3:ℚ) * disc

theorem pair11_0 : Has 0 (Q 1*Q 1) := by
  rw [square1]
  exact ((has_Q 0).scale (by norm_num : (0:ℚ) < 1/3)).add ((pos_Q 2).scale (by norm_num))

theorem pair11_2 : Has 2 (Q 1*Q 1) := by
  rw [square1,add_comm]
  exact ((has_Q 2).scale (by norm_num : (0:ℚ) < 2/3)).add ((pos_Q 0).scale (by norm_num))
end Bonsai.Harmonic
