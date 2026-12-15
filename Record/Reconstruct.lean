module

public import Record.Broom.Coordinates

/-! Inverting Frobenius coordinates. Add an outer hook to a smaller
partition, shifting its rows one place right and completing the first column. -/

@[expose] public section
namespace Bonsai.Moves
variable {d h : ℕ}

def frame (a b : ℕ) (l : List ℕ) := (a+1) :: (l.map (·+1) ++ List.replicate (b-l.length) 1)

private theorem diagonal_lift (l : List ℕ) (k i : ℕ) :
    diagonal (i+1) (l.map (·+1) ++ List.replicate k 1) = diagonal i l := by
  induction l generalizing i with
  | nil => cases k <;> simp [diagonal, List.replicate_succ]
  | cons x l ih => simp [diagonal, ih]

private theorem column_lift (l : List ℕ) (k i : ℕ) :
    column (l.map (·+1) ++ List.replicate k 1) (i+1) = column l i := by
  induction l with
  | nil => simp [column]
  | cons x l ih => unfold column at ih ⊢; simp [List.countP_cons,ih]

private theorem length_col (l : List ℕ) (pos : ∀ x ∈ l, 0 < x) : column l 0 = l.length := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.forall_mem_cons] at pos
    have h := ih pos.2
    unfold column at h ⊢
    simp [pos.1,h]

private theorem pairwise_frame (a b : ℕ) (l : List ℕ) (pairs : l.Pairwise (· ≥ ·))
    (bd : row l 0 ≤ a) : (frame a b l).Pairwise (· ≥ ·) := by
  have h := Shapes.tail_bound pairs a bd
  rw [frame, List.pairwise_cons, List.pairwise_append]
  constructor
  · intro c hc
    rcases List.mem_append.mp hc with mem|mem
    · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp mem
      exact Nat.succ_le_succ (h x hx)
    · obtain ⟨_,rfl⟩ := List.mem_replicate.mp mem; omega
  refine ⟨?_,by simp,?_⟩
  · rw [List.pairwise_map]
    exact pairs.imp fun h => Nat.succ_le_succ h
  · intro c hc y hy
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hc
    obtain ⟨_,rfl⟩ := List.mem_replicate.mp hy
    omega

theorem realize (a b : Vec d) (ha : StrictAnti a) (hb : StrictAnti b) :
    ∃ l, PartitionOf (weight a b) l ∧ rank l = d ∧
      (∀ i : Fin d, row l i = a i + i.val + 1) ∧
      (∀ i : Fin d, column l i = b i + i.val + 1) := by
  induction d with
  | zero => exact ⟨[], by simp [PartitionOf, weight], rfl, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ d ih =>
    obtain ⟨l,p,r,x,y⟩ := ih (a ∘ Fin.succ) (b ∘ Fin.succ)
      (ha.comp_strictMono (Fin.strictMono_succ)) (hb.comp_strictMono (Fin.strictMono_succ))
    have bd : row l 0 ≤ a 0 ∧ l.length ≤ b 0 := by
      by_cases hd : 0 < d
      · let i : Fin d := ⟨0,hd⟩
        have u := x i
        have v := y i
        rw [length_col _ p.2.2] at v
        have s := ha (Fin.succ_pos i)
        have t := hb (Fin.succ_pos i)
        simp only [Function.comp_apply, i] at u v s t
        omega
      · have z : weight (a ∘ Fin.succ) (b ∘ Fin.succ) = 0 := by
          cases d with
          | zero => simp [weight]
          | succ d => omega
        have q := List.length_le_sum_of_one_le l p.2.2
        rw [p.1,z] at q
        have e := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero q)
        simp [e,row]
    have pos : ∀ v ∈ frame (a 0) (b 0) l, 0 < v := by
      simp [frame]
      rintro w (⟨v,_,rfl⟩|⟨_,rfl⟩) <;> omega
    have rank' : rank (frame (a 0) (b 0) l) = d+1 := by
      unfold rank at *
      rw [frame, diagonal, ite_eq_left (Nat.succ_pos _), diagonal_lift l _ 0,r]
    refine ⟨frame (a 0) (b 0) l, ⟨?_,pairwise_frame _ _ _ p.2.1 bd.1,pos⟩,rank',?_,?_⟩
    · have len : (l.map (·+1)).sum = l.sum + l.length := by
        rw [List.sum_map_add]
        simp
      have sz := p.1
      simp only [weight, Function.comp_def] at sz
      rw [frame, List.sum_cons, List.sum_append, len, List.sum_replicate, smul_eq_mul,
        mul_one, weight, Fin.sum_univ_succ, Fin.sum_univ_succ b]
      omega
    · intro i
      cases i using Fin.cases with
      | zero => rfl
      | succ i =>
        have hi := x i
        have lt : i.val < l.length := by
          by_contra e
          simp [row, List.getElem?_eq_none (le_of_not_gt e)] at hi
        simp only [frame, row, Fin.val_succ, List.getElem?_cons_succ,
          List.getElem?_append_left (by simpa using lt : i.val < (l.map (·+1)).length),
          List.getElem?_map, List.getElem?_eq_getElem lt, Option.map_some, Option.getD_some]
        simp only [row, List.getElem?_eq_getElem lt, Option.getD_some, Function.comp_apply] at hi
        omega
    · intro i
      cases i using Fin.cases with
      | zero => rw [Fin.val_zero, length_col _ pos, frame, List.length_cons, List.length_append,
          List.length_map, List.length_replicate]; omega
      | succ i =>
        have g : i.val+1 < a 0+1 := by
          have hi := x i
          have q := Shapes.tail_bound p.2.1 (a 0) bd.1 _
            (by
              have e := diag_row l i.val 0 (show i.val < rank l by omega)
              exact row_mem l i.val (by omega))
          omega
        have hy := y i
        rw [Fin.val_succ, frame]
        have add (t : List ℕ) : column ((a 0+1)::t) (i.val+1) = column t (i.val+1)+1 := by
          simp [column,g]
        rw [add, column_lift, hy, Function.comp_apply]
        omega

theorem characterization (F : Forest h) : SchurPositive F ↔
    ∀ d, ∀ a b : Vec d, StrictAnti a → StrictAnti b → 0 ≤ spectrum F d a b := by
  constructor
  · intro ok d a b ha hb
    by_cases e : weight a b = size F
    · obtain ⟨l,p,r,x,y⟩ := realize a b ha hb
      rw [e] at p
      have v := ok l p
      have ar : arms d l = a := by funext i; rw [arms, x]; omega
      have le : legs d l = b := by funext i; rw [legs, y]; omega
      change 0 ≤ spectrum F (rank l) (arms _ l) (legs _ l) at v
      rwa [r, ar, le] at v
    · rw [wrong_size _ _ _ e]
  · intro ok l p
    have ⟨a,b⟩ := sorted p
    exact ok _ _ _ a b

end Bonsai.Moves
