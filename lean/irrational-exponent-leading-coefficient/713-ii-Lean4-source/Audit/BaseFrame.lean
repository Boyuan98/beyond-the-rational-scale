module

public import Audit.BaseTail
public import Audit.BaseBalance

/-! Regroup by the ordered frame, counting steps and distinct witnesses separately. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Subcritical
open Finset SimpleGraph Rect Cubic CycleGroup Turaudit.Small Filter PowScale
open scoped Classical
variable {W : Type*} [Fintype W] {H : Reln W} {G : SimpleGraph W}
    {x y w A : W} {a j K n R q L p : ℕ} {hn : R0.Legal n}
variable {t u : Record W} {S : Finset (Record W)} {all : Bool} {τ : Slot → Slot}
variable {B : Low.Frame W} {e : Single W}

def atFrame (S : Finset (Record W)) (B : Low.Frame W) :=
  locations (FinCount.slice S Prod.snd B) Prod.fst

omit [Fintype W] in
theorem in_frame : e ∈ atFrame S B ↔ (e,B) ∈ S := by
  constructor
  · intro he
    obtain ⟨⟨f,A⟩,hf,hg⟩ := occurs.mp he
    obtain ⟨ht,hb⟩ := FinCount.mem.mp hf
    exact (show (f,A)=(e,B) from Prod.ext hg hb) ▸ ht
  · exact fun he => occurs.mpr ⟨(e,B),FinCount.mem.mpr ⟨he,rfl⟩,rfl⟩

omit [Fintype W] in
theorem frame_size (S : Finset (Record W)) (B : Low.Frame W) :
    (atFrame S B).card = (FinCount.slice S Prod.snd B).card := by
  apply card_image_of_injOn
  exact fun _ ht _ hu he => Prod.ext he ((FinCount.mem.mp ht).2.trans (FinCount.mem.mp hu).2.symm)

theorem sum_frames (S : Finset (Record W)) :
    S.card = ∑ B : Low.Frame W, (atFrame S B).card := by
  simp_rw [frame_size]
  exact FinCount.split (fun _ _ => mem_univ _)

theorem sum_witnesses (h : Data G H j R) (hs : ∀ t ∈ S, actions H j t) :
    (∑ B : Low.Frame W, (witnesses (atFrame S B)).card) ≤ Fintype.card W*(poolCap j R)^3 := by
  rw [← Pairing.card_choices,← card_univ]
  apply FinCount.upper (f:=Prod.snd) (fun _ _ => mem_univ _)
  intro w _
  let A := lines H j w
  have hw : (A ×ˢ A ×ˢ A).card ≤ (poolCap j R)^3 := by
    rw [card_product,card_product,pow_succ' _ 2,sq]
    exact Nat.mul_le_mul (h.pool _) (Nat.mul_le_mul (h.pool _) (h.pool _))
  apply le_trans _ hw
  apply card_le_card_of_injOn (fun t => (t.1 none,t.1 (some false),t.1 (some true)))
  · rintro ⟨B,i⟩ ht
    obtain ⟨ht',hw'⟩ := FinCount.mem.mp ht
    obtain ⟨_,hh⟩ := Pairing.mem_choices.mp ht'
    obtain ⟨e,he,hg⟩ := occurs.mp hh
    have hk : e.w=w := hg.trans hw'
    have hl (a) : B a ∈ A := by
      apply in_lines.mpr
      rw [← hk]
      exact (in_menu.mp (hs _ (in_frame.mp he) a)).1
    exact mem_product.mpr ⟨hl _,mem_product.mpr ⟨hl _,hl _⟩⟩
  · intro t ht u hu he
    apply Prod.ext _ ((FinCount.mem.mp ht).2.trans (FinCount.mem.mp hu).2.symm)
    obtain ⟨h₀,h₁⟩ := Prod.mk.inj he
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj h₁
    funext a
    rcases a with _|(_|_) <;> assumption

end Turaudit.Subcritical
