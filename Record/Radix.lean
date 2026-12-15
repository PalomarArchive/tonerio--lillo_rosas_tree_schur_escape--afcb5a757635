module

public import Record.Table

/-!
There are at most `25! * 6^25` signed terms. Use a 152-bit digit and
read it in two stages, first selecting a block, then a place in that block.
The small functions below use bit operations only for arithmetic on `ℕ`.
-/

@[expose] public section
namespace Bonsai.Radix
open Multiset

def B : ℕ := 2^152

def H : ℕ := 2^151

theorem twice : 2^152 = 2*H := by rfl

def mask (k v : ℕ) := v &&& ((1 <<< k) - 1)

theorem mask_eq (k v : ℕ) : mask k v = v % 2^k := by
  rw [mask, Nat.shiftLeft_eq, one_mul, Nat.and_two_pow_sub_one_eq_mod]

/-- Normalize a small index before using it repeatedly as a block address. -/
def atIndex (f : ℕ → ℕ) (k : ℕ) : ℕ :=
  Nat.casesOn (motive := fun _ => ℕ) k (f 0) (fun i => f (i+1))

theorem atIndex_eq (f : ℕ → ℕ) (k : ℕ) : atIndex f k = f k := by cases k <;> rfl

def block (N c : ℕ) := mask (152*676+1) ((N <<< 1) >>> (152*676*c))

def get (N c i : ℕ) :=
  let x := mask 153 ((block N c) >>> (152*i))
  mask 152 (((x+1) >>> 1) + H)

def extract (N c i : ℕ) := atIndex (fun t => atIndex (get N t) i) c

private theorem clip (x n k i : ℕ) (hi : i+k ≤ n) :
    ((x % 2^n) >>> i) % 2^k = (x >>> i) % 2^k := by
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  have div : 2^k ∣ 2^(n-i) := pow_dvd_pow _ (by omega)
  have b : 2^n = 2^i * 2^(n-i) := by rw [← pow_add, Nat.add_sub_of_le (by omega)]
  rw [b, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ div]

private theorem step (v h m : ℕ) :
    ((v % (2*m)+1)/2 + h) % m = ((v+1)/2+h) % m := by
  conv_lhs => rw [← Nat.mod_add_mod, ← Nat.mod_mul_right_div_self, Nat.mod_add_mod]
  rw [Nat.mod_mul_right_div_self, Nat.mod_add_mod]

theorem extract_eq (N c i : ℕ) (hi : i < 676) :
    extract N c i = Digits.read 152 H N (676*c+i) := by
  rw [extract, atIndex_eq, atIndex_eq, get]
  rw [mask_eq, mask_eq, block, mask_eq, clip _ _ _ _ (by omega), Nat.shiftLeft_eq,
    show 2^1 = 2 by rfl, mul_comm N 2, ← Nat.shiftRight_add,
    Nat.shiftRight_eq_div_pow _ 1, show 2^153 = 2*2^152 by rfl, step]
  rw [Digits.read, mul_add, mul_assoc 152 676 c]

variable {h d : ℕ}

/-- A single arithmetical value determines *all* signed coefficients indexed
by the indicated weight. The use of a degree hypothesis in `recover` below
allows a code that is injective only over the desired fibres. -/
def Encodes (F : Forest h) (w : Degrees d) (N : ℕ) : Prop :=
  (N : ℤ) = Digits.pack (fun m => code w m.1) Prod.snd B (marks d F)

theorem recover {F : Forest h} {w : Degrees d} {N : ℕ}
    (rep : Encodes F w N) (hf : size F ≤ 25) (hd : 0 < d) (hd' : d ≤ 3)
    {c i : ℕ} (hi : i < 676) (f : Degrees d → ℚ)
    (desc : ∀ s, degree s = size F → f s = if code w s = 676*c+i then 1 else 0) :
    total F f = (extract N c i : ℚ) - H := by
  have bound : (marks d F).card < H := by
    refine (marks_bound F hd).trans_lt ?_
    apply lt_of_le_of_lt (Nat.mul_le_mul (Nat.factorial_le hf)
      ((Nat.pow_le_pow_left (show 2*d ≤ 6 by omega) (size F)).trans
        (Nat.pow_le_pow_right (by decide : 0 < 6) hf)))
    decide
  have e := Digits.sound (fun m : Mark d => code w m.1) Prod.snd twice (marks d F)
    (fun m hm => (marks_spec F m hm).2) bound rep (676*c+i)
  have r := congrArg (Int.cast : ℤ → ℚ) e
  simp only [Int.cast_natCast, Int.cast_add, Digits.atDigit, Int.cast_multiset_sum, map_map,
    Function.comp_def] at r
  rw [extract_eq N c i hi, r, add_sub_cancel_left, total]
  apply congrArg Multiset.sum
  apply map_congr rfl
  intro m hm
  rw [desc m.1 (marks_spec F m hm).1]
  split <;> simp

end Bonsai.Radix
