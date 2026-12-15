module

public import Record.Schur.Spike

@[expose] public section

/-! An internal unbranched stretch can be a universal obstruction in the
opposite direction from an initial stem. No sign assumption on any partner. -/
namespace Bonsai.Twig
open Alphabet JT Harmonic HookProduct Face Stem Literal
variable {h d b : ℕ}

theorem unmaskable {F : Forest h} (t : ℕ) (dt : t+1 ≤ d)
    (ne : lead t F ≠ 0) (atSite : HasTwig d F b) (reach : b+t < d)
    (G : Forest (h+(t+1))) : ¬SchurPositive (plant (t+1) F + G) := by
  have hit : point d (record (plant (t+1) F)) = 0 := zero_twig (atSite.planted t) reach
  apply face_zero_blocker d hit _ G
  apply cut_live _ (t:=t) (by rw [plant_size];omega) dt (fun l p small =>
    first_row F l (by omega) (by rwa [plant_size] at p) small)
  rw [coef,plant_size,Nat.add_sub_cancel_left]
  exact fun z => ne (by rw [lead,z,mul_zero])

theorem binary_twig {A B : Forest h} (s : ℕ) (atSite : HasTwig d (root A+root B) b)
    (reach : b+s < d) (G : Forest ((h+1)+(s+1))) :
    ¬SchurPositive (plant (s+1) (root A+root B) + G) := by
  exact unmaskable s (by omega) (initial_binary s A B).ne' atSite reach G

/-- The branch continues to an arbitrary forest A, not necessarily to a leaf.
The r+1 vertices on that arm dominate the s+1 initial vertices and the other
whole arm. This forces a face zero regardless of parity, order or other trees. -/
theorem long_arm_blocker (s r : ℕ) (A : Forest h) (B : Forest (h+r))
    (gt : s+1+size (root B) ≤ r+1) (G : Forest ((h+r+1)+(s+1))) :
    ¬SchurPositive (plant (s+1) (root (plant r A) + root B) + G) := by
  have spot : HasTwig (r+1) (root (plant r A) + root B) (0+size (root B)) :=
    .side (root B) (.hole A (r+1) le_rfl)
  exact binary_twig s spot (by omega) G

theorem root_twig {F : Forest (h+1)} (br : 2 ≤ F.card) (ns : F ≠ F.card • leaf h)
    (atSite : HasTwig d F b) (reach : b < d) (G : Forest (h+2)) : ¬ SchurPositive (root F+G) := by
  have ne : lead 0 F ≠ 0 := by
    rw [lead_root,Ne,mean_criterion]
    exact fun e => ns ((e.resolve_left (by omega)).2)
  exact unmaskable 0 (by omega) ne atSite reach G

/-- In literal labeling language. -/
theorem long_arm_literal (s r : ℕ) (A : Forest h) (B : Forest (h+r))
    (gt : s+1+size (root B) ≤ r+1) (G : Forest ((h+r+1)+(s+1)))
    {V : Type} [LinearOrder V] [Fintype V] {a : V → V → Prop}
    (M : Realizes a Finset.univ (plant (s+1) (root (plant r A) + root B) + G)) :
    ¬ Positive a := fun p => long_arm_blocker s r A B gt G ((literal_iff M).mp p)
end Bonsai.Twig
