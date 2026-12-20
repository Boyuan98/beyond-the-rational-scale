module

public import Audit.HighBase

/-! Count a common row by a complete oriented four-cycle and the remaining witness, without conditioning the cycle family on earlier colour choices. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.High
open Finset SimpleGraph Pairing Cubic Rect
open scoped Classical
variable {W : Type*} {D : Board W W} {T U : Finset (Edge W W)}
    {Γ : Finset (Square W)} {L : W → W → Finset (W × W)} {B H : ℕ}

def flags (D : Board W W) (U : Finset (Edge W W)) :=
  choices (U.image stamp) (through D)

theorem many_flags (D : Board W W) (hb : ∀ e ∈ U, busy D H e) :
    (U.image stamp).card * (H+1) ≤ (flags D U).card := by
  apply Low.choices_ge _ _ le_rfl
  intro a ha
  obtain ⟨e,he,rfl⟩ := mem_image.mp ha
  exact Nat.succ_le_of_lt (busy_gt (hb _ he))

theorem count_flags [Fintype W] (h : Source D T Γ L B) (hl : ∀ e ∈ T, Legal D e)
    (hu : U ⊆ T) : (flags D U).card ≤ Γ.card * D.d := by
  apply FinCount.upper (f:=fun q => square q.1 q.2)
  · rintro ⟨a,z⟩ hq
    obtain ⟨ha,hz⟩ := mem_choices.mp hq
    obtain ⟨e,he,rfl⟩ := mem_image.mp ha
    exact h.cycles _ (hu he) _ hz
  · rintro ⟨⟨v,z⟩,i,c⟩ _
    rcases (FinCount.slice (flags D U) (fun q => square q.1 q.2) ((v,z),i,c)).eq_empty_or_nonempty
      with he|⟨⟨⟨v',a,j,b⟩,z'⟩,hp⟩
    · rw [he,card_empty]
      exact Nat.zero_le _
    obtain ⟨hm,hq⟩ := FinCount.mem.mp hp
    have hz := (mem_filter.mp (mem_choices.mp hm).2).1
    simp only [square,Prod.mk.injEq] at hq
    obtain ⟨⟨rfl,rfl⟩,rfl,rfl⟩ := hq
    apply le_trans _ (D.width_sel _ _ hz)
    apply card_le_card_of_injOn (fun q => q.1.2.2.1)
    · rintro ⟨⟨w,d,k,l⟩,x⟩ hh
      obtain ⟨h₁,h₂⟩ := FinCount.mem.mp hh
      simp only [square,Prod.mk.injEq] at h₂
      obtain ⟨⟨rfl,rfl⟩,rfl,rfl⟩ := h₂
      obtain ⟨hs,hs'⟩ := mem_choices.mp h₁
      obtain ⟨e,he,hse⟩ := mem_image.mp hs
      refine mem_inter.mpr ⟨?_,(mem_filter.mp hs').2.2.1⟩
      have hh : (stamp e).2.2.1 ∈ D.N (stamp e).1 := (hl _ (hu he)).wit true
      rw [hse] at hh
      exact hh
    · rintro ⟨⟨w,d,k,l⟩,x⟩ hx ⟨⟨w',d',k',l'⟩,x'⟩ hy (he : k=k')
      have h₃ := (FinCount.mem.mp hx).2.trans (FinCount.mem.mp hy).2.symm
      simp only [square,Prod.mk.injEq] at h₃
      obtain ⟨⟨rfl,rfl⟩,rfl,rfl⟩ := h₃
      rw [he]

end Turaudit.High
