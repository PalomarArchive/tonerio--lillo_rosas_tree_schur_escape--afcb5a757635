module

public import Record.Schur.Ideal

@[expose] public section

/-! Every forest has a nonzero all-singleton inventory. The first nonzero
truncated derivative of an arbitrary partner therefore exists. -/
noncomputable section
namespace Bonsai.Face
open JT MvPolynomial Multiset
open scoped Classical
variable {h : ℕ}

theorem has_leaf (F : Forest h) (pos : 0 < size F) : ∃ G, (1,G) ∈ cuts F := by
  induction h with
  | zero => simp [size] at pos
  | succ h ih =>
    induction F using Multiset.induction_on with
    | empty => simp at pos
    | cons t F _ =>
      let A : Forest h := t
      have e : ∃ S, (1,S) ∈ cuts (root A) := by
        rw [cuts_root]
        rcases Nat.eq_zero_or_pos (size A) with z|p
        · exact ⟨0,mem_cons.mpr (.inl (by rw [z]))⟩
        · obtain ⟨G,hg⟩ := ih A p
          exact ⟨root G,mem_cons.mpr (.inr (mem_map.mpr ⟨(1,G),hg,rfl⟩))⟩
      obtain ⟨S,hs⟩ := e
      rw [← singleton_add,cuts_add]
      exact ⟨S+F,mem_add.mpr (.inl (mem_map.mpr ⟨(1,S),hs,rfl⟩))⟩

theorem all_singletons (F : Forest h) : List.replicate (size F) 1 ∈ words (size F) F := by
  induction F using WellFounded.induction (measure (size (h:=h))).wf with
  | h F ih =>
    cases en : size F with
    | zero => simp [words]
    | succ n =>
      obtain ⟨G,hG⟩ := has_leaf F (by omega)
      have he : 1+size G = size F := ((cut_spec F).2 (1,G) hG).2
      have g : size G=n := by omega
      have z := ih G (show size G < size F by omega)
      rw [g] at z
      rw [words,List.replicate_succ]
      apply mem_bind.mpr
      refine ⟨(1,G),hG,?_⟩
      simp only [Nat.sub_self,Nat.sub_zero,Nat.div_self (Nat.factorial_pos _),one_smul]
      exact mem_map.mpr ⟨_,z,rfl⟩

theorem eps_diff (p : Sym) (k : ℕ) : eps (diff k p) = hall (List.replicate k 1) p := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih => rw [diff,ih,List.replicate_succ,hall]

theorem diff_multiset {ι : Type} (r : ℕ) (s : Multiset ι) (f : ι → Sym) :
    diff r (s.map f).sum = (s.map fun i => diff r (f i)).sum := by
  induction s using Multiset.induction_on <;> simp_all

theorem last_positive (F : Forest h) : 0 < eps (diff (size F) (record F)) := by
  let μ := List.replicate (size F) 1
  have pos : ∀ i ∈ μ, 0 < i := by simp [μ]
  let c := fun ν => eps (diff (size F) (powerWord ν))
  have he (ν : List ℕ) : c ν = if μ.Perm ν then centralizer μ else 0 := by
    unfold c;rw [eps_diff,hall_powers pos]
  have nn (s : Multiset (List ℕ)) : 0 ≤ (s.map c).sum := by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      rw [map_cons,sum_cons,he]
      exact add_nonneg (by split; exact (centralizer_pos pos).le;exact le_rfl) ih
  have pp : 0 < ((words (size F) F).map c).sum := by
    obtain ⟨s,h⟩ := exists_cons_of_mem (all_singletons F)
    rw [h,map_cons,sum_cons,he,ite_eq_left (List.Perm.refl μ)]
    exact add_pos_of_pos_of_nonneg (centralizer_pos pos) (nn _)
  rw [record,diff_scalar,diff_multiset,_root_.map_mul,map_multiset_sum,Multiset.map_map]
  have hec (x : ℚ) : eps (C x) = x := by simp [eps]
  rw [hec]
  exact mul_pos (by positivity) pp

/-- A true face-zero (not an identically zero polynomial on that face)
forbids the occurrence of F inside ANY Schur-positive forest. -/
theorem face_zero_blocker (d : ℕ) {F : Forest h} (zero : point d (record F) = 0)
    (live : cut d (record F) ≠ 0) (G : Forest h) : ¬ SchurPositive (F+G) := by
  have ex : ∃ r, cut d (diff r (record G)) ≠ 0 := by
    refine ⟨size G,fun e => (last_positive G).ne' ?_⟩
    rw [← eps_cut d,e,_root_.map_zero]
  let r := Nat.find ex
  have hr : cut d (diff r (record G)) ≠ 0 := Nat.find_spec ex
  have hc : cut d (diff r (record (F+G))) = cut d (record F)*cut d (diff r (record G)) := by
    rw [record_mul]
    exact first_product _ _ _ (fun j hj => not_ne_iff.mp (Nat.find_min ex hj))
  intro ok
  have z : point d (diff r (record (F+G))) = 0 := by
    rw [← point_cut d, hc, _root_.map_mul,point_cut,zero,zero_mul]
  have hv := (good_record ok d r).2 z
  rw [hc] at hv
  exact (mul_ne_zero live hr) hv
end Bonsai.Face
