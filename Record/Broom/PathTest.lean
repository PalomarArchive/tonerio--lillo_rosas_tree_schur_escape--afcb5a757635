module

public import Record.Broom.Paths

/-! Calibration: the path has commutative record function `h_n`. -/

@[expose] public section
namespace Bonsai.Stem
open Moves

private theorem height {l : List ℕ} (p : ∀ a ∈ l, 0 < a) : column l 0 = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.forall_mem_cons] at p
    have h := ih p.2
    unfold column at h ⊢
    simp [p.1,h]

theorem path_test (n : ℕ) (l : List ℕ) (p : PartitionOf n l) :
    schur (path n) l = if l.length ≤ 1 then 1 else 0 := by
  change spectrum (path n) (rank l) (arms _ l) (legs _ l) = _
  rw [path_spectrum]
  rcases l with _|⟨a,_|⟨b,l⟩⟩
  · have e : n = 0 := p.1.symm
    simp [e, rank, diagonal, line]
  · have ha := p.2.2 a List.mem_cons_self
    have e : n = a := by simpa using p.1.symm
    rw [show rank [a] = 1 by simp [rank,diagonal,ha], line]
    simp [legs, column, arms, row, e, ha, Nat.sub_add_cancel ha]
  · have ha := p.2.2 a List.mem_cons_self
    have r : rank (a::b::l) = diagonal 1 (b::l)+1 := by simp [rank,diagonal,ha]
    rw [r]
    cases e : diagonal 1 (b::l) with
    | zero =>
      have hc := height p.2.2
      simp [line, legs, hc]
    | succ d => simp [line]

end Bonsai.Stem
