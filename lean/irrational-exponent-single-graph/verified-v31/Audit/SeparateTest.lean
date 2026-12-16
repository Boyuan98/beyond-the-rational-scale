module

public import Audit.SeparateAffine
public import Audit.SeparateValid

/-! The two-level conditions and the distinction according to orbit coincidence are first-order in all the common parameters. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Separation
open Finset Level Freedom OrbitRows
open scoped Classical
variable {k n d N : ℕ} {R S K F : Type} [CommRing R] [CommRing S] [Field K] [Field F] [Algebra F K]

def constFrame (x : Columns k R) : Slice.Frame k R := fun v => x v.1 v.2.2

theorem accept_visible (a : Param k n → R) (b : Pair k R) (z : Input k R) (e : Bool) :
    QE.Visible (fun w : QE.Env R => Accept (w.φ ∘ a) (w.φ ∘ b) (w.φ ∘ z) e) := by
  apply (Slice.visible a (constFrame (out b z e)) (target b e) (fun _ => 0)).iff
  intro w
  have h : Slice.atLine (w.φ ∘ constFrame (out b z e)) (w.φ ∘ (fun _ => 0)) =
      out (w.φ ∘ b) (w.φ ∘ z) e := by
    rw [←out_map]
    funext j i
    simp [Slice.atLine,send,constFrame]
  have ht : Slice.imageOf (w.φ ∘ constFrame (out b z e)) (w.φ ∘ (fun _ => 0)) =
      read (out (w.φ ∘ b) (w.φ ∘ z) e) := by
    funext j
    simp only [Slice.imageOf,read,h]
  rw [Slice.Lands,ht,Slice.Affine,h]
  exact Iff.rfl

variable [NeZero k]

theorem collision_visible (b : Pair k R) (z : Input k R) :
    QE.Visible (fun w : QE.Env R => Collision (w.φ ∘ b) (w.φ ∘ z)) := by
  apply (QE.any fun t => parallel_visible (offset (out b z false) t) (out b z true)).iff
  intro w
  simp only [Collision,offset_map,out_map]

def flag (c : Bool) (P : Prop) := if c then P else ¬P

def Fits (a : Param k n → K) (b : Pair k K) (c : Bool) (z : Input k K) :=
  (∀ e, Accept a b z e) ∧ flag c (Collision b z)

def part (n : ℕ) (π : Fin d → Coord k) (c : Bool) :
    QE.Relation (Param k n ⊕ Shared k) (Fin d) :=
  fun _ _ _ v y => ∃ z, Fits (v ∘ Sum.inl) (v ∘ Sum.inr) c z ∧ z ∘ π=y

theorem parametric (n : ℕ) (π : Fin d → Coord k) (c : Bool) :
    QE.Parametric (part n π c) := by
  intro R _ v y
  let a := v ∘ Sum.inl
  let b := v ∘ Sum.inr
  let P : QE.Family R (Coord k) := fun _ _ _ g z => Fits (g ∘ a) (g ∘ b) c z ∧ z ∘ π=g ∘ y
  have hp : QE.Definable P := by
    intro S _ g z
    have ha := QE.all fun e => accept_visible (g ∘ a) (g ∘ b) z e
    have hb : QE.Visible fun w : QE.Env S =>
        flag c (Collision (w.φ ∘ (g ∘ b)) (w.φ ∘ z)) := by
      cases c
      · exact (collision_visible _ _).not
      exact collision_visible _ _
    have he := QE.all fun i => QE.atom (z (π i)-g (y i))
    apply ((ha.and hb).and he).iff
    intro w
    exact and_congr Iff.rfl (by simp [funext_iff,sub_eq_zero])
  exact hp.some

end Turaudit.Separation
