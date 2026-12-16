module

public import Audit.RichConcentrate

/-! Separate the three reversed point roles using four colours. The bases are fixed and already outside the blocking set. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Rich
open Finset SimpleGraph Cubic
open scoped Classical
variable {W : Type*} {T U : Finset (Tri W)} {n K : ℕ} {hn : R0.Legal n}
    {G : SimpleGraph W} {v u : Tri W}

abbrev Tint := Option (Option Bool)
def atRole (u : Tri W) : Option Bool → W
  | none => label u
  | some b => pt b u

theorem roles_inj (h : distinct u) : Function.Injective (atRole u) := by
  obtain ⟨hx,hy,hz⟩ := h
  rintro (_|(_|_)) (_|(_|_)) <;>
    simp [atRole,pt,label,hx,hy,hz,hx.symm,hy.symm,hz.symm]

theorem uses (u : Tri W) (i : Option Bool) : ∃ k, atRole u i = vec u k := by
  rcases i with _|(_|_)
  · exact ⟨2,rfl⟩
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩

def witnesses [Fintype W] (G : SimpleGraph W) (u : Tri W) :=
  univ.filter fun x => ∀ i, G.Adj (vec u i) x

structure Root (hn : R0.Legal n) (G : SimpleGraph W) (K : ℕ) (z : W) (u : Tri W) : Prop where
  diff : distinct u
  independent : ∀ i j, ¬G.Adj (vec u i) (vec u j)
  fail : ¬Glue.Available (Glue.small hn) G K (vec u)
  clear : z ∉ block hn G K u
  base : G.Adj (label u) z

structure Frame [Fintype W] (hn : R0.Legal n) (G : SimpleGraph W) (K : ℕ) (v u : Tri W) : Prop where
  diff : distinct u
  fail : ¬Glue.Available (Glue.small hn) G K (vec u)
  enough : demand n K ≤ (witnesses G u).card
  bases : ∀ i, G.Adj (atRole u i) (Low.list3 v i)
  apart : ∀ i j, atRole u i ≠ Low.list3 v j
  clear : ∀ i, Low.list3 v i ∉ block hn G K u

structure Paint (hn : R0.Legal n) (G : SimpleGraph W) (K : ℕ) (χ : W → Tint) (u : Tri W) : Prop where
  colour : ∀ i, χ (atRole u i)=some i
  blue : ∀ x ∈ block hn G K u, χ x=none

def shade (u : Tri W) (x : W) : Tint :=
  if h : ∃ i, atRole u i=x then some h.choose else none

variable [Fintype W]

theorem request (h : Frame hn G K v u) :
    FinCount.localRequest (fun χ => Paint hn G K χ u) (K+3) := by
  let F := block hn G K u
  have hs := controlled h.fail
  refine ⟨F ∪ univ.image (atRole u),shade u,
    (card_union_le _ _).trans (Nat.add_le_add hs.size (card_image_le.trans (by simp))),?_⟩
  intro χ hc
  constructor
  · intro i
    have hh : ∃ j, atRole u j=atRole u i := ⟨i,rfl⟩
    rw [hc _ (mem_union_right _ (mem_image_of_mem _ (mem_univ _))),
      shade,dite_eq_left hh,roles_inj h.diff hh.choose_spec]
  · intro x hx
    have hh : ¬∃ j, atRole u j=x := by
      rintro ⟨j,rfl⟩
      obtain ⟨k,he⟩ := uses u j
      exact hs.out k (he ▸ hx)
    rw [hc _ (mem_union_left _ hx),shade,dite_eq_right hh]

theorem colour (h : ∀ u ∈ T, Frame hn G K v u) :
    ∃ (χ : W → Tint) (U : Finset (Tri W)), U ⊆ T ∧ T.card ≤ U.card*4^(K+3) ∧
      ∀ u ∈ U, Frame hn G K v u ∧ Paint hn G K χ u := by
  obtain ⟨χ,hχ⟩ := FinCount.colour T (fun u χ => Paint hn G K χ u)
    (fun _ hu => request (h _ hu))
  rw [show Fintype.card Tint=4 by simp [Tint]] at hχ
  exact ⟨χ,_,filter_subset _ _,hχ,fun _ hu => ⟨h _ (mem_filter.mp hu).1,(mem_filter.mp hu).2⟩⟩

end Turaudit.Rich
