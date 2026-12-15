module

public import Record.Pruning

/-! Balanced radix extraction. There is no machine arithmetic in the certificate. -/

@[expose] public section
namespace Bonsai.Digits
open Multiset

/-- `shift b i` implements the `i`-th place in radix `2^b`. -/
def shift (b i : ℕ) := 1 <<< (b*i)

theorem shift_eq (b i : ℕ) : shift b i = (2^b)^i := by
  rw [shift, Nat.shiftLeft_eq, one_mul, pow_mul]

/-- Round to nearest before taking the residue. The offset `H` centers the
signed digit interval, so extraction itself needs only natural arithmetic. -/
def read (b H N j : ℕ) := ((((2*N) >>> (b*j)) + 1) / 2 + H) % (2^b)

variable {α : Type} (u : α → ℕ) (s : α → ℤ)

def pack (B : ℕ) (A : Multiset α) : ℤ := (A.map fun x => s x * (B : ℤ)^(u x)).sum

def atDigit (A : Multiset α) (j : ℕ) : ℤ :=
  (A.map fun x => if u x = j then s x else 0).sum

private theorem split {B : ℕ} (hB : 0 < B) (A : Multiset α) (j : ℕ)
    (unit : ∀ x ∈ A, |s x| ≤ 1) :
    ∃ high low : ℤ, pack u s B A = (high*B + atDigit u s A j) * (B:ℤ)^j + low ∧
      |atDigit u s A j| ≤ (A.card:ℤ) ∧ |low| * B ≤ (A.card:ℤ) * (B:ℤ)^j := by
  have pos : 0 < (B:ℤ) := by exact_mod_cast hB
  induction A using Multiset.induction_on with
  | empty => exact ⟨0, 0, by simp [pack, atDigit]⟩
  | cons x A ih =>
    obtain ⟨q, r, e, p, v⟩ := ih (fun a ha => unit a (mem_cons_of_mem ha))
    have b := unit x (mem_cons_self _ _)
    have ex : pack u s B (x ::ₘ A) = s x * (B:ℤ)^u x + pack u s B A := by simp [pack]
    have ey : atDigit u s (x ::ₘ A) j = (if u x = j then s x else 0) + atDigit u s A j := by
      simp [atDigit]
    rw [ex, ey, card_cons, Nat.cast_add, Nat.cast_one, e]
    have l : |r| * B ≤ ((A.card:ℤ) + 1) * (B:ℤ)^j := by
      rw [add_mul, one_mul]
      exact v.trans (le_add_of_nonneg_right (by positivity))
    rcases lt_trichotomy (u x) j with h | h | h
    · rw [ite_eq_right h.ne, zero_add]
      refine ⟨q, s x * (B:ℤ)^u x + r, by ring, by omega, ?_⟩
      have le : (B:ℤ)^u x * B ≤ (B:ℤ)^j := by
        rw [← pow_succ]
        exact pow_le_pow_right₀ (by omega) h
      calc
        _ ≤ (|s x * (B:ℤ)^u x| + |r|) * B := mul_le_mul_of_nonneg_right
          (abs_add_le _ _) pos.le
        _ ≤ ((B:ℤ)^u x + |r|) * B := by
          rw [abs_mul, abs_of_nonneg (show (0:ℤ) ≤ (B:ℤ)^u x by positivity)]
          exact mul_le_mul_of_nonneg_right (add_le_add_left
            (mul_le_of_le_one_left (by positivity) b) _) pos.le
        _ ≤ _ := by rw [add_mul, add_mul, one_mul]; linarith
    · rw [ite_eq_left h, h]
      exact ⟨q, r, by ring, (abs_add_le _ _).trans (by omega), l⟩
    · rw [ite_eq_right h.ne', zero_add]
      refine ⟨s x * (B:ℤ)^(u x - (j+1)) + q, r, ?_, by omega, l⟩
      have f : (B:ℤ)^u x = (B:ℤ)^(u x - (j+1)) * ((B:ℤ)^j * B) := by
        rw [← pow_succ, ← pow_add, Nat.sub_add_cancel h]
      rw [f]
      ring

private theorem rounded {N Q : ℕ} {v r : ℤ} (hQ : 0 < Q)
    (eq : (N:ℤ) = v * Q + r) (hr : 2 * |r| < (Q:ℤ)) :
    ((((2*N/Q + 1)/2 : ℕ) : ℤ)) = v := by
  have pos : 0 < (Q:ℤ) := by exact_mod_cast hQ
  have l : 2*v - 1 ≤ (2*(N:ℤ)) / Q := by
    rw [Int.le_ediv_iff_mul_le pos]
    linarith [neg_le_abs r]
  have t : (2*(N:ℤ)) / Q < 2*v+1 := by
    rw [Int.ediv_lt_iff_lt_mul pos]
    linarith [le_abs_self r]
  push_cast
  omega

/-- Reading a digit recovers the signed sum at that place. The strict
cardinality bound supplies both the low-remainder and balanced-digit bounds. -/
theorem sound {b H N : ℕ} (bh : 2^b = 2*H) (A : Multiset α)
    (unit : ∀ x ∈ A, |s x| ≤ 1) (small : A.card < H)
    (eval : (N:ℤ) = pack u s (2^b) A) (j : ℕ) :
    (read b H N j : ℤ) = (H:ℤ) + atDigit u s A j := by
  obtain ⟨q, r, eq, p, v⟩ := split u s (show 0 < 2^b by positivity) A j unit
  let Q := (2^b)^j
  have hQ : 0 < Q := by unfold Q; positivity
  have hp : (0:ℤ) < Q := by exact_mod_cast hQ
  have a : (A.card:ℤ) < (H:ℤ) := by exact_mod_cast small
  have rsmall : 2*|r| < (Q:ℤ) := by
    have bound : |r| * ((2*H:ℕ):ℤ) ≤ A.card * (Q:ℤ) := by
      rw [← bh]
      simpa only [Q, Nat.cast_pow] using v
    have h := bound.trans_lt (mul_lt_mul_of_pos_right a hp)
    apply lt_of_mul_lt_mul_right _ (show (0:ℤ) ≤ H by positivity)
    push_cast at h
    linarith
  have rr : (((2*N/Q+1)/2 : ℕ) : ℤ) = q * ((2^b:ℕ):ℤ) + atDigit u s A j := by
    apply rounded hQ _ rsmall
    rw [eval, eq]
    simp only [Q, Nat.cast_pow]
  rw [read, Nat.shiftRight_eq_div_pow, pow_mul]
  change (((((2*N/Q + 1)/2 + H) % (2^b) : ℕ) : ℤ)) = _
  rw [Int.natCast_emod, Int.natCast_add, rr, add_assoc, add_comm (q * _),
    Int.add_mul_emod_self_right, add_comm]
  obtain ⟨_, _⟩ := abs_le.mp p
  apply Int.emod_eq_of_lt
  · omega
  · rw [bh]
    omega

end Bonsai.Digits
