module

public import Audit.LoopHit

/-! Actual blocking sets. Of the two witnesses on the closing edge,
only the deleted witness is permitted to be both red and blocked. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Pairing
open Finset SimpleGraph Glue
open scoped Classical
variable {X I W U V : Type*} {n : ℕ} {E : Fin (n+1) → Edge X I}
    {S : Finset (Edge X I)} {C : Paint X I} {N : X → Finset I}
    {G : SimpleGraph W} {f : X ⊕ I → W} {red : W → Prop} {K : ℕ}

structure Stops (B : Block U V) (G : SimpleGraph W) (K : ℕ)
    (t : Fin 3 → W) (A : Finset W) : Prop where
  size : A.card ≤ K
  out : ∀ i, t i ∉ A
  hits : ∀ g : (Inc.graph B.inc).Copy G, (∀ i, g (.inl (B.tag i)) = t i) → ∃ z, g z ∈ A

theorem not_available {B : Block U V} {t : Fin 3 → W} :
    ¬Available B G K t ↔ ∃ A, Stops B G K t A := by
  constructor
  · intro h
    unfold Available at h
    push Not at h
    obtain ⟨A,ha,ho,hh⟩ := h
    exact ⟨A,ha,ho,hh⟩
  · rintro ⟨A,hA⟩ h
    obtain ⟨g,hg,hf⟩ := h A hA.size hA.out
    obtain ⟨z,hz⟩ := hA.hits g hg
    exact hf z hz

structure Red (f : X ⊕ I → W) (red : W → Prop) (e : Edge X I) : Prop where
  z : red (f (.inl e.z))
  row : ∀ a b, red (f (.inl (e.row a b)))
  base : ∀ a, red (f (.inr (bases e a)))
  wit : ∀ b, red (f (.inr (e.wit b)))

def Guard (hn : R0.Legal n) (G : SimpleGraph W) (K : ℕ)
    (f : X ⊕ I → W) (red : W → Prop) (e : Edge X I) : Prop :=
  ∃ A, Stops (small hn) G K (terminal f e false) A ∧
    ∀ w ∈ A, red w → w=f (.inr (e.wit false))

theorem copy_red (hn : R0.Legal n) (hu : Panel N G f S) (hc : ∀ e ∈ S, Painted C e)
    (hs : ∀ e ∈ S, StepOn N e) (h : Trip S E) (hr : ∀ e ∈ S, Red f red e) :
    ∀ z, red (ordinary hn hu hc hs h z) := by
  rintro ((⟨b,i⟩|i)|(a|j))
  · exact (hr _ (h.inside i)).row _ _
  · exact (hr _ (h.inside i)).z
  · exact (hr _ (h.inside 0)).base _
  · exact (hr _ (h.inside j.val.2)).wit _

theorem copy_avoids (hn : R0.Legal n) (hu : Panel N G f S) (hc : ∀ e ∈ S, Painted C e)
    (hs : ∀ e ∈ S, StepOn N e) (h : Trip S E) :
    ∀ z, ordinary hn hu hc hs h z ≠ f (.inr (wits E (omitted n))) := by
  intro z he
  have eq := hu.inj (live h z) (.wit (h.inside (Fin.last n)) false) he
  rcases z with p|j
  · exact Sum.inl_ne_inr eq
  · exact omitted_free hc h j (Sum.inr.inj eq)

theorem no_loop (hn : R0.Legal n) (hu : Panel N G f S) (hc : ∀ e ∈ S, Painted C e)
    (hs : ∀ e ∈ S, StepOn N e) (hr : ∀ e ∈ S, Red f red e)
    (hg : ∀ e ∈ S, Guard hn G K f red e) : ¬ Darts.Loop table S (n+1) := by
  intro hl
  obtain ⟨e,h⟩ := Darts.start_left hn hl
  obtain ⟨A,ha,hb⟩ := hg _ (h.inside (Fin.last n))
  obtain ⟨z,hz⟩ := ha.hits (ordinary hn hu hc hs h) (ordered hn hu hc hs h)
  exact copy_avoids hn hu hc hs h z (hb _ hz (copy_red hn hu hc hs h hr z))

end Turaudit.Pairing
