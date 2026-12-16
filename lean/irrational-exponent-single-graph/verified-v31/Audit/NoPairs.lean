module

public import Audit.LoopBlock

/-! The closing contradiction of §14. The assumed data concern
the original pair set, before the critical four-way deletion. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Pairing
open Finset Darts Filter SimpleGraph PowScale
open scoped Classical

def Guarded {X I W : Type*} (D : Board X I) (S : Finset (Edge X I))
    (G : SimpleGraph W) (K l : ℕ) : Prop :=
  ∃ (a : ℕ) (ha : R0.Legal a), a+1=l ∧
    ∃ (f : X ⊕ I → W) (C : Paint X I) (red : W → Prop),
      Panel D.N G f S ∧ ∀ E ∈ S, Painted C E ∧ Red f red E ∧ Guard ha G K f red E

theorem Guarded.separate {X I W : Type*} {D : Board X I} {S : Finset (Edge X I)}
    {G : SimpleGraph W} {K l : ℕ} (h : Guarded D S G K l) :
    ∀ e ∈ S, separated e := by
  obtain ⟨_,_,_,_,_,_,_,h⟩ := h
  exact fun _ he => (h _ he).1.sep

theorem Guarded.excludes {X I W : Type*} [Fintype X] {D : Board X I} {S : Finset (Edge X I)}
    {G : SimpleGraph W} {K l : ℕ} (h : Guarded D S G K l)
    (hs : ∀ e ∈ S, Legal D e) : ¬ Loop table S l := by
  obtain ⟨_,ha,rfl,_,_,_,hu,h⟩ := h
  exact no_loop ha hu (fun _ he => (h _ he).1) (fun _ he => (hs _ he).on)
    (fun _ he => (h _ he).2.1) (fun _ he => (h _ he).2.2)

theorem impossible {X I W : ℕ → Type*} [∀ n, Fintype (X n)] [∀ n, Fintype (I n)]
    (b : Base) (D : ∀ n, Board (X n) (I n)) (T : ∀ n, Finset (Edge (X n) (I n)))
    (H : ∀ n, SimpleGraph (W n)) (K g m budget : ℕ → ℕ)
    {r s κ e G : ℝ} (h : WalkData b D T K g r s κ e G) (hl : Length b m)
    (hc : ∀ᶠ n in atTop, Guarded (D n) (T n) (H n) (budget n) (2*(m n+1))) : False := by
  have hw := paired_walk b D T K g m h hl (hc.mono fun _ hh => hh.separate)
  obtain ⟨n,⟨hg,hs⟩,he⟩ := ((hc.and h.legal).and hw).exists
  exact hg.excludes hs he

end Turaudit.Pairing
