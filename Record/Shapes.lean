module

public import Record.Definitions

/-! Direct coverage of partitions given only as decreasing lists.
Indices for `row` and `column` start at zero; coordinates omit the diagonal. -/

@[expose] public section
namespace Bonsai

def arms (d : ℕ) (l : List ℕ) (i : Fin d) := row l i - (i.val + 1)

def legs (d : ℕ) (l : List ℕ) (i : Fin d) := column l i - (i.val + 1)

namespace Shapes
variable {l : List ℕ} {n : ℕ}

theorem down (p : PartitionOf n l) : row l 2 ≤ row l 1 := by
  rcases l with _ | ⟨x,_ | ⟨y,_ | ⟨z,t⟩⟩⟩
  · exact le_rfl
  · exact le_rfl
  · exact Nat.zero_le _
  · exact (List.pairwise_cons.mp (List.pairwise_cons.mp p.2.1).2).1 z List.mem_cons_self

theorem tail_bound (p : l.Pairwise (· ≥ ·)) (t : ℕ) (m : row l 0 ≤ t) :
    ∀ a ∈ l, a ≤ t := by
  cases l with
  | nil => simp
  | cons a l =>
    change a ≤ t at m
    rw [List.forall_mem_cons]
    exact ⟨m, fun b hb => le_trans ((List.pairwise_cons.mp p).1 b hb) m⟩

private theorem ones (pos : ∀ a ∈ l, 0 < a) (bd : ∀ a ∈ l, a ≤ 1) :
    column l 0 = l.sum := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.forall_mem_cons] at pos bd
    have e := ih pos.2 bd.2
    have h : x = 1 := by omega
    unfold column at e ⊢
    simp [h, e, Nat.add_comm]

private theorem twos (pos : ∀ a ∈ l, 0 < a) (bd : ∀ a ∈ l, a ≤ 2) :
    column l 0 + column l 1 = l.sum ∧ column l 1 ≤ column l 0 := by
  induction l with
  | nil => exact ⟨rfl,le_rfl⟩
  | cons x l ih =>
    rw [List.forall_mem_cons] at pos bd
    have e := ih pos.2 bd.2
    have h : x = 1 ∨ x = 2 := by omega
    unfold column at e ⊢
    rcases h with rfl|rfl <;> simp <;> omega

theorem hook (p : PartitionOf n l) (n₀ : 0 < n) (small : row l 1 ≤ 1) :
    rank l = 1 ∧ arms 1 l 0 + legs 1 l 0 + 1 = n := by
  cases l with
  | nil => have := p.1; simp at this; omega
  | cons x l =>
    obtain ⟨s, pairs, pos⟩ := p
    rw [List.forall_mem_cons] at pos
    rw [List.sum_cons] at s
    change row l 0 ≤ 1 at small
    have tail := tail_bound (List.pairwise_cons.mp pairs).2 _ small
    have col := ones pos.2 tail
    have z : diagonal 1 l = 0 := by
      cases l with
      | nil => rfl
      | cons y t =>
        have := tail y List.mem_cons_self
        simp [diagonal, show ¬1 < y by omega]
    constructor
    · simp [rank, diagonal, pos.1, z]
    · change (x-1) + (column (x::l) 0 - 1) + 1 = n
      unfold column at col ⊢
      simp [pos.1, col]
      omega

theorem square (p : PartitionOf n l) (notHook : 2 ≤ row l 1) (small : row l 2 ≤ 2) :
    let a := arms 2 l 0
    let b := legs 2 l 0
    let c := arms 2 l 1
    let d := legs 2 l 1
    rank l = 2 ∧ c < a ∧ d < b ∧ a+b+c+d+2 = n := by
  rcases l with _|⟨x,_|⟨y,t⟩⟩
  · exact absurd notHook (by decide)
  · change 2 ≤ 0 at notHook; omega
  obtain ⟨s,pairs,pos⟩ := p
  rw [List.forall_mem_cons, List.forall_mem_cons] at pos
  rw [List.sum_cons, List.sum_cons] at s
  change 2 ≤ y at notHook
  change row t 0 ≤ 2 at small
  rw [List.pairwise_cons, List.pairwise_cons] at pairs
  have hxy : y ≤ x := pairs.1 _ List.mem_cons_self
  have tail := tail_bound pairs.2.2 _ small
  have col := twos pos.2.2 tail
  have z : diagonal 2 t = 0 := by
    cases t with
    | nil => rfl
    | cons a t =>
      have := tail a List.mem_cons_self
      simp [diagonal, show ¬2 < a by omega]
  have gx : 1 < x := by omega
  have gy : 1 < y := notHook
  refine ⟨by simp [rank, diagonal, pos.1, gy, z], ?_⟩
  change y-2 < x-1 ∧ column (x::y::t) 1 - 2 < column (x::y::t) 0 - 1 ∧
    x-1+(column (x::y::t) 0-1)+(y-2)+(column (x::y::t) 1-2)+2 = n
  unfold column at col ⊢
  simp only [List.countP_cons, pos.1, pos.2.1, gx, gy, decide_true, ite_true]
  omega

end Shapes
end Bonsai
