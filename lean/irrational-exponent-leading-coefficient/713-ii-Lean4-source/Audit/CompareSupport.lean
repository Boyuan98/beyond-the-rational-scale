module

public import Audit.CompareCost

/-! Name every right index in a batch only once, retaining repeated arguments in their individual positions. A failed antecedent uses a tautology while retaining all four old names. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Compare
open Finset Catalog
open scoped Classical
variable {U Z I : Type} {f : Labels U Z} {b : Bool} {p q : U × U} {x y : U}
    {S : Finset (Atom U)} {n m k : ℕ} {w : World U} {P Q R : World U → Prop}
variable {A E P₀ L : Type} {V : Finset U} {t : Wire.Forest ↥V E P₀ L} {M : Model}

def args (a : Atom U) : Fin 4 → U := ![a.2.1.1,a.2.1.2,a.2.2.1,a.2.2.2]

def support (S : Finset (Atom U)) := univ.image (fun i : ↥S × Fin 4 => args i.1.val i.2)

def Named (S : Finset (Atom U)) (V : Finset U) := ∀ i : ↥S, ∀ j, args i.val j∈V

theorem named (S : Finset (Atom U)) : Named S (support S) :=
  fun i j => Transport.on_image.mpr ⟨(i,j),mem_univ _,rfl⟩

theorem Named.more {V' : Finset U} (h : Named S V) (hv : V ⊆ V') : Named S V' :=
  fun i j => hv (h i j)

theorem support_cost (S : Finset (Atom U)) : (support S).card ≤ S.card*4 := by
  unfold support
  exact card_image_le.trans_eq (by
    rw [card_univ,Fintype.card_prod,Fintype.card_coe,Fintype.card_fin])

def arg (h : Named S V) (i : ↥S) (j : Fin 4) : ↥V := ⟨args i.val j,h i j⟩

def packed (f : Labels U Z) (h : Named S V) (t : Wire.Forest ↥V E P₀ L)
    (hi : Function.Injective (ForestFill.slot t)) (hr : Wire.Rooted t) :
    Script (↥S) (↥V) E P₀ L where
  kind i := i.val.1
  arg i := if f i.val.1 i.val.2.1=f i.val.1 i.val.2.2 then arg h i else fun _ => arg h i 0
  tree := t
  apart := hi
  rooted := hr

theorem packed_agree (h : Named S V) (hi : Function.Injective (ForestFill.slot t))
    (hr : Wire.Rooted t) : agree f (packed f h t hi hr) Subtype.val := by
  intro i
  unfold packed
  dsimp only
  split
  · exact ‹_›
  · rfl

theorem packed_within [Fintype E] [Fintype P₀] [Fintype L]
    (h : Named S V) (hi : Function.Injective (ForestFill.slot t)) (hr : Wire.Rooted t)
    (hs : S.card≤m) (hv : V.card≤m) (he : Fintype.card E≤m)
    (hp : Fintype.card P₀≤m) (hl : Fintype.card L≤m) :
    within (packed f h t hi hr) m := by
  unfold within
  rw [Fintype.card_coe,Fintype.card_coe]
  exact ⟨hs,hv,he,hp,hl⟩

end Turaudit.Compare
