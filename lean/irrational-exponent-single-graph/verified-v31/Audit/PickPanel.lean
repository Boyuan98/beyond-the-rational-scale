module

public import Audit.PickFinish

/-! For prescribing alternate witnesses the complete cycle group is kept separately from the smaller oriented set. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Pick
open Finset SimpleGraph Cubic Rect Steps High Pairing
open scoped Classical
variable {W : Type*} [Fintype W] {D : Board W W} {G : SimpleGraph W} {A : Finset (W × W)}
    {Γ : Finset (Square W)} {L : W → W → Finset (W × W)}
    {B g q K n : ℕ} {v i : W} {hn : R0.Legal n}
variable {T U : Finset (Square W)} {c z : W}

structure Corner (D : Board W W) (v z i c : W) : Prop where
  selected : z ∈ D.sel v
  rows : z≠v
  points : c≠i
  first : i ∈ D.N v
  second : c ∈ D.N v
  both : z ∈ short D i c

structure Panel (D : Board W W) (Γ : Finset (Square W)) : Prop where
  legal : ∀ v z i c, ((v,z),i,c) ∈ Γ → Corner D v z i c
  swap : ∀ v z i c, ((v,z),i,c) ∈ Γ → ((v,z),c,i) ∈ Γ
  expand : ∀ v z i c, ((v,z),i,c) ∈ Γ →
    ∀ y ∈ D.sel v, i ∈ D.N y → c ∈ D.N y → ((v,y),i,c) ∈ Γ

theorem Corner.at_other (h : Corner D v z i c) : i ∈ D.N z ∧ c ∈ D.N z := by
  have hh := h.both
  unfold short at hh
  split at hh
  · exact (mem_filter.mp hh).2
  · simp at hh

theorem Corner.at_line (h : Corner D v z i c) : z ∈ localRows D v i :=
  mem_filter.mpr ⟨h.selected,h.at_other.1⟩

def height (D : Board W W) (a : W × W) := (localRows D a.1 a.2).card
def place (t : Square W) := (t.1.1,t.2.1)
def item (t : Square W) := (t.2.2,t.1.2)
def turn (t : Square W) : Square W := (t.1,t.2.2,t.2.1)
def orientSet (D : Board W W) (Γ : Finset (Square W)) :=
  Γ.filter fun t => height D (place (turn t)) ≤ height D (place t)

omit [Fintype W] in
theorem twice (t : Square W) : turn (turn t) = t := rfl

theorem half (h : Panel D Γ) : Γ.card ≤ 2*(orientSet D Γ).card := by
  let S := orientSet D Γ
  have hs : Γ ⊆ S ∪ S.image turn := by
    rintro ⟨⟨v,z⟩,i,c⟩ hx
    let t : Square W := ((v,z),i,c)
    rcases le_total (height D (place (turn t))) (height D (place t)) with hd|hd
    · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨hx,hd⟩))
    · exact mem_union.mpr (Or.inr (mem_image.mpr
        ⟨turn t,mem_filter.mpr ⟨h.swap _ _ _ _ hx,hd⟩,rfl⟩))
  rw [two_mul]
  exact (card_le_card hs).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left card_image_le _))

theorem height_pos (h : Panel D Γ) (t : Square W) (ht : t ∈ Γ) :
    0 < height D (place t) :=
  card_pos.mpr ⟨_,(h.legal _ _ _ _ ht).at_line⟩

end Turaudit.Pick
