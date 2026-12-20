module

public import Audit.GeoLower

/-! Use the actual number of selected points on a selected line, allowing additional incidences. Either orientation of the plane admits a rich line. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.GeoMix
open SimpleGraph Finset PG Module
open scoped Classical
open LeafSupply Pairing Transport
variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
    {G : SimpleGraph W} {P L S : Finset W} {r : Reps K V ↥P ↥L}
    {h N : ℝ} {q : ℕ}

def onCount {A B : Type*} [Fintype A] (r : Reps K V A B) (i : B) :=
  (univ.filter fun x => onLine r x i).card

theorem Realizes.neighbours (hh : Realizes G P L r) (l : ↥L) :
    (near G P l.val).card ≤ onCount r l := by
  let f : ↥(near G P l.val) → ↥P := fun x => ⟨x.val,(near_iff.mp x.property).1⟩
  have h₁ : Function.Injective f := fun _ _ he =>
    Subtype.ext (congrArg (fun y : ↥P => y.val) he)
  have h₂ : univ.image f ⊆ univ.filter (fun x => onLine r x l) := by
    intro x hx
    obtain ⟨y,_,rfl⟩ := on_image.mp hx
    exact on_filter.mpr ⟨mem_univ _,hh _ _ (near_iff.mp y.property).2.symm⟩
  have hu := card_le_card h₂
  rw [card_image_iff.mpr h₁.injOn,card_univ,Fintype.card_coe] at hu
  exact hu

variable [Fintype K]

def Marked (R : Relation) (P L : Finset W) (r : Reps K V ↥P ↥L) :=
  (∀ l : ↥L, R (Fintype.card K) P.card L.card (onCount r l)) ∨
  (∀ x : ↥P, R (Fintype.card K) L.card P.card (onCount r.dual x))

theorem rich {R : Relation} (hh : Realizes G P L r) (hr : Marked R P L r)
    (hn : 0<N) (hp : 0<h) (hm : Density G N h P L) :
    ∃ t : ℕ, h/2 ≤ (t:ℝ) ∧ (R (Fintype.card K) P.card L.card t ∨
      R (Fintype.card K) L.card P.card t) := by
  obtain ⟨⟨x,hx,h₁⟩,⟨l,hl,h₂⟩⟩ := hm.both hn
  rcases hr with hr|hr
  · exact ⟨_,(show h/2 ≤ 3*h/4 by linarith).trans (h₂.trans
      (Nat.cast_le.mpr (hh.neighbours ⟨l,hl⟩))),.inl (hr ⟨l,hl⟩)⟩
  · exact ⟨_,(show h/2 ≤ 3*h/4 by linarith).trans (h₁.trans
      (Nat.cast_le.mpr (hh.dual.neighbours ⟨x,hx⟩))),.inr (hr ⟨x,hx⟩)⟩

end Turaudit.GeoMix
