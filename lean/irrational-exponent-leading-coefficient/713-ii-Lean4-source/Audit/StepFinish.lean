module

public import Audit.StepGlobal

/-! All three dyadic refinements and the common subsequence are taken here. The input is a sufficiently large single set of pre-pairing steps at each host. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Steps
open Finset SimpleGraph Pairing Cubic Rect High Filter PowScale
open scoped Classical
theorem polynomial {W : Type*} [Fintype W] (S : Finset (Step W)) :
    S.card ≤ (Fintype.card W)^8 := by
  let key (u : Step W) := (u.q.v,u.q.z,u.q.A,u.q.B,u.i,u.c,u.x,u.y)
  apply le_trans _ (show (univ : Finset (W × W × W × W × W × W × W × W)).card =
      (Fintype.card W)^8 by simp;ring).le
  apply card_le_card_of_injOn key (fun _ _ => mem_univ _)
  rintro ⟨⟨_,_,_,_⟩,_,_,_,_⟩ _ ⟨⟨_,_,_,_⟩,_,_,_,_⟩ _ he
  simp only [key,Prod.mk.injEq] at he
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := he
  rfl

variable {X : ℕ → Type*} [∀ i, Fintype (X i)] {b : Base}
    {D : ∀ i, Board (X i) (X i)} {Γ : ∀ i, Finset (Square (X i))}
    {L : ∀ i, X i → X i → Finset (X i × X i)} {S : ∀ i, Finset (Step (X i))}
    {B g K P d w : ℕ → ℕ} {r s κ e G t a : ℝ}

variable {E Y : ℕ → Type*} [∀ i, Fintype (E i)] [∀ i, Fintype (Y i)] {n m R : ℕ → ℕ}
    {hn : ∀ i, R0.Legal (n i)} {F : ∀ i, E i → Y i → Prop}
    {J : ∀ i, SimpleGraph (X i)}

theorem impossible (h : Initial b D Γ L B g r s κ e G)
    (hv : Physical hn F J D b m R) (hs : Samples hn F J D L S K)
    (hk : UpperRate b K (Large.cap r κ e))
    (hc : LowerRate b (fun i => (S i).card) (Large.steps κ e)) : False := by
  choose U P d w hh using fun i => levels (S i)
  have hx : UpperRate b (fun i => Fintype.card (X i)) 2 := ⟨hv.size⟩
  have hm : UpperRate b (fun i => (S i).card) ((8:ℕ)* (2:ℝ)) :=
    (hx.pow 8).sub (Eventually.of_forall fun _ => polynomial _)
  have hc' : LowerRate b (fun i => (U i).card) (Large.steps κ e) :=
    hc.div (Eventually.of_forall fun i => (hh i).2.2.2.2.2) (hm.bins.pow 3) (by simp)
  have hs' := hs.restrict (U:=U) (Eventually.of_forall (fun i => (hh i).1))
  have hl : ∀ᶠ i in atTop, Levels (U i) (P i) (d i) (w i) :=
    Eventually.of_forall fun i => (hh i).2.2.2.2.1
  obtain ⟨hP,hd⟩ := bound_pd h hc' (hs'.use.mono (fun _ hi _ hu => (hi _ hu).1)) hl
  obtain ⟨φ,hφ,t,c,ht,hd'⟩ := extract₂ hP hd
    (Eventually.of_forall (fun i => (hh i).2.1)) (Eventually.of_forall (fun i => (hh i).2.2.1))
  have ha : Rate (b.sub hφ) (d ∘ φ) (r-(r-c)) := by rwa [sub_sub_cancel]
  exact leveled (h.subseq hφ) (hv.subseq hφ) (hs'.subseq hφ) (hk.subseq hφ) (hc'.subseq hφ)
    (w:=w ∘ φ) (hφ.tendsto_atTop.eventually hl) ht ha

end Turaudit.Steps
