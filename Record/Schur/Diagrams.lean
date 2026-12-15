module

public import Record.Schur.Packets
public import Mathlib.Data.Finset.Sort

@[expose] public section

/-! Straightening: every injective shifted tuple yields one partition of its
excess, including when the resulting row diagram needs trailing zeroes. -/
noncomputable section
namespace Bonsai.JT
open Matrix Finset
open scoped Classical
variable {n N : ℕ} {l r : List ℕ}

theorem length_bound (p : PartitionOf n l) : l.length ≤ n := by
  rw [← p.1]
  have pos := p.2.2
  clear p
  induction l with
  | nil => simp
  | cons a l ih =>
    have h := ih (fun x hx => pos x (List.mem_cons_of_mem _ hx))
    have ha := pos a (by simp)
    rw [List.length_cons,List.sum_cons]; omega

theorem row_le_sum (l : List ℕ) (i : ℕ) : row l i ≤ l.sum := by
  induction l generalizing i with
  | nil => simp [row]
  | cons a l ih =>
    cases i with
    | zero => simp [row]
    | succ i => rw [List.sum_cons,show row (a::l) (i+1) = row l i by simp [row]]; exact (ih i).trans (by omega)

theorem row_zero (ge : l.length ≤ n) : row l n = 0 := by
  simp [row,List.getElem?_eq_none ge]

def beta (N : ℕ) (l : List ℕ) : State N := fun i => row l i.rev + i.val

theorem beta_mono (p : PartitionOf n l) (N : ℕ) : StrictMono (beta N l) := by
  intro i j h
  have e := row_mono p.2.1 (i := j.rev.val) (j := i.rev.val) (Fin.rev_lt_rev.mpr h).le
  exact Nat.add_lt_add_of_le_of_lt e h

theorem pad_rows (l : List ℕ) (bd : l.length ≤ N) : (rows l N).det = schurPoly l := by
  induction N,bd using Nat.le_induction with
  | base => rfl
  | succ N hn ih =>
    rw [Matrix.det_succ_row _ (Fin.last N),sum_eq_single (Fin.last N)]
    · have e : (rows l (N+1)).submatrix (Fin.last N).succAbove (Fin.last N).succAbove = rows l N := by
        rw [Fin.succAbove_last]; rfl
      rw [e,ih,add_comm,← two_mul,pow_mul]
      simp [rows,part,row_zero hn]
    · intro j _ hj
      have g := (Fin.ne_iff_vne _ _).mp hj
      rw [Fin.val_last] at g
      simp [rows,part,row_zero hn, show ¬N ≤ j.val by omega]
    · simp

theorem beta_wedge (l : List ℕ) (bd : l.length ≤ N) : wedge (beta N l) = schurPoly l := by
  have e : (kernel (beta N l) (base N)).submatrix Fin.revPerm Fin.revPerm = rows l N := by
    apply Matrix.ext
    intro i j
    simp only [submatrix_apply,kernel,rows,Matrix.of_apply,beta,base,Fin.revPerm_apply,Fin.rev_rev,part]
    simp only [Fin.val_rev]
    split_ifs <;> first | rfl | congr 1; omega
  rw [wedge,bracket,← Matrix.det_submatrix_equiv_self Fin.revPerm,e,pad_rows _ bd]

theorem unique_rows (p : PartitionOf n l) (q : PartitionOf n r)
    (eq : ∀ i, row l i = row r i) : l = r := by
  apply List.ext_getElem?
  intro i
  have e := eq i
  unfold row at e
  cases hl : l[i]? <;> cases hr : r[i]? <;> rw [hl,hr] at e <;> simp at e ⊢
  · exact (q.2.2 _ (List.mem_of_getElem? hr)).ne e
  · exact (p.2.2 _ (List.mem_of_getElem? hl)).ne' e
  · exact e

theorem beta_unique (p : PartitionOf n l) (q : PartitionOf n r) (bd : n ≤ N)
    (e : univ.image (beta N l) = univ.image (beta N r)) : l = r := by
  have hc : (univ.image (beta N r)).card = N := by
    rw [card_image_of_injective _ (beta_mono q N).injective]; simp
  have he : beta N l = beta N r :=
    (orderEmbOfFin_unique hc (fun i => e ▸ mem_image_of_mem (beta N l) (mem_univ i))
      (beta_mono p N)).trans
    (orderEmbOfFin_unique hc (fun i => mem_image_of_mem _ (mem_univ i)) (beta_mono q N)).symm
  apply unique_rows p q
  intro i
  by_cases h : i < N
  · have g := congrFun he (Fin.rev ⟨i,h⟩)
    simpa [beta] using g
  · rw [row_zero ((length_bound p).trans (by omega)),row_zero ((length_bound q).trans (by omega))]

theorem partitions_finite (n : ℕ) : Set.Finite {l | PartitionOf n l} := by
  apply Set.Finite.of_injOn (f := fun l => univ.image (beta n l))
    (t := (↑(range (n+n)).powerset : Set (Finset ℕ)))
  · intro l p
    change PartitionOf n l at p
    change _ ∈ (range (n+n)).powerset
    apply mem_powerset.mpr
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    rw [mem_range,beta]
    exact Nat.add_lt_add_of_le_of_lt ((row_le_sum l _).trans p.1.le) i.isLt
  · exact fun _ p _ q => beta_unique p q le_rfl
  · exact Finset.finite_toSet _

def diagrams (n : ℕ) : Finset (List ℕ) :=
  if h : Set.Finite {l | PartitionOf n l} then h.toFinset else ∅
@[simp] theorem mem_diagrams : l ∈ diagrams n ↔ PartitionOf n l := by simp [diagrams, partitions_finite]

theorem spaced {v : State N} (h : StrictMono v) {i j : Fin N} (le : i ≤ j) :
    v i + j.val ≤ v j + i.val := by
  obtain ⟨a,ha⟩ := i
  obtain ⟨b,hb⟩ := j
  change a ≤ b at le
  induction b,le using Nat.le_induction with
  | base => exact le_rfl
  | succ b leb ih =>
    have lt := h (show (⟨b,by omega⟩:Fin N) < ⟨b+1,hb⟩ by exact Nat.lt_succ_self _)
    specialize ih (by omega)
    simp only at ih ⊢
    omega

theorem start_le {v : State N} (h : StrictMono v) (i : Fin N) : i.val ≤ v i := by
  have e := spaced h (i := ⟨0,Nat.zero_lt_of_lt i.isLt⟩) (j := i) (Nat.zero_le _)
  simp only at e
  omega

def trim (l : List ℕ) := l.filter fun x => 0 < x

theorem trim_sum (l : List ℕ) : (trim l).sum = l.sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases a <;> simp_all [trim]

theorem trim_row (p : l.Pairwise (· ≥ ·)) (i : ℕ) : row (trim l) i = row l i := by
  induction l generalizing i with
  | nil => rfl
  | cons a l ih =>
    by_cases h : 0 < a
    · rw [show trim (a::l) = a :: trim l by simp [trim,h]]
      cases i with
      | zero => rfl
      | succ i => simpa [row] using ih (List.pairwise_cons.mp p).2 i
    · have he : row (a::l) i = 0 := by
        have e := row_mono p (Nat.zero_le i)
        rw [show row (a::l) 0 = a by rfl] at e; omega
      have hn : trim (a::l) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro x hx
        have g : a ≥ x := (List.mem_cons.mp hx).elim (by rintro rfl; exact le_rfl) ((List.pairwise_cons.mp p).1 _)
        simp only [decide_eq_true_eq];omega
      rw [hn,he]; simp [row]

theorem of_mono {v : State N} (h : StrictMono v)
    (weight : (∑ i, v i) = (∑ i, base N i) + n) :
    ∃ l ∈ diagrams n, beta N l = v := by
  let f : Fin N → ℕ := fun i => v i.rev - i.rev.val
  let s := List.ofFn f
  have p : s.Pairwise (· ≥ ·) := by
    apply List.pairwise_ofFn.mpr
    intro i j lt
    have w := spaced h (Fin.rev_lt_rev.mpr lt).le
    unfold f; omega
  refine ⟨trim s,mem_diagrams.mpr ⟨?_,p.filter _,?_⟩,?_⟩
  · rw [trim_sum,List.sum_ofFn]
    have e : (∑ i, f i) = ∑ i, (v i - i.val) :=
      Equiv.sum_comp Fin.revPerm (fun i : Fin N => v i - i.val)
    rw [e]
    have he : (∑ i, (v i - i.val)) + (∑ i, base N i) = ∑ i, v i := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun i _ => Nat.sub_add_cancel (start_le h i)
    omega
  · intro a ha
    exact of_decide_eq_true (List.mem_filter.mp ha).2
  · funext i
    rw [beta,trim_row p]
    have hh : row s i.rev = f i.rev := by
      simp only [row,s,List.getElem?_ofFn,dite_eq_left i.rev.isLt]; rfl
    rw [hh]; simp only [f,Fin.rev_rev]; exact Nat.sub_add_cancel (start_le h i)

theorem sort_state {w : State N} (hw : Function.Injective w)
    (weight : (∑ i, w i) = (∑ i, base N i) + n) :
    ∃ l ∈ diagrams n, univ.image (beta N l) = univ.image w := by
  let s := univ.image w
  have hc : s.card = N := by rw [show s = _ from rfl,card_image_of_injective _ hw]; simp
  let e := s.orderEmbOfFin hc
  have hs : univ.image (fun i => e i) = s := by
    apply eq_of_subset_of_card_le
    · intro a ha
      obtain ⟨i,_,rfl⟩ := mem_image.mp ha
      exact s.orderEmbOfFin_mem hc i
    · rw [hc,card_image_of_injective _ e.injective];simp
  have eq : ∑ i, e i = ∑ i, w i := by
    have sub := congrArg (fun t : Finset ℕ => ∑ i ∈ t, i) hs
    simpa only [s,sum_image e.injective.injOn,sum_image hw.injOn] using sub
  obtain ⟨l,hl,he⟩ := of_mono e.strictMono (eq.trans weight)
  exact ⟨l,hl,by rw [he];exact hs⟩
end Bonsai.JT
