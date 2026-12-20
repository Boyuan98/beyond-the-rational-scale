module

public import Audit.RichPaint

/-! Attach the concentration lemma to the actual reversed base rows and use the whole set of common neighbours for the later fresh extension. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Rich
open Finset SimpleGraph Cubic
open scoped Classical
variable {W : Type*} [Fintype W] {T : Finset (Tri W)} {n K d r p P s M : ℕ}
    {hn : R0.Legal n} {G : SimpleGraph W} {L : W × W → Finset W} {x y z : W} {u : Tri W}

theorem Supply.witnesses (h : Supply G L T r p) (hu : u ∈ T) :
    r ≤ (witnesses G u).card := by
  apply (h.rich u hu).trans
  apply card_le_card
  intro i hi
  have hx := h.adj u hu false i (joint_mem hi false)
  have hy := h.adj u hu true i (joint_mem hi true)
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  intro j
  fin_cases j
  · exact hx.1
  · exact hy.1
  · exact hx.2

theorem Root.frame (h : Root hn G K z u) (ha : G.Adj (pt false u) x) (hb : G.Adj (pt true u) y)
    (hx : x ∉ block hn G K u) (hy : y ∉ block hn G K u)
    (hr : demand n K ≤ (witnesses G u).card) : Frame hn G K (z,x,y) u := by
  have hm : ∀ a, G.Adj (atRole u a) (Low.list3 (z,x,y) a) := by
    rintro (_|(_|_))
    · exact h.base
    · exact ha
    · exact hb
  refine ⟨h.diff,h.fail,hr,hm,?_,?_⟩
  · intro i j he
    obtain ⟨k,hk⟩ := uses u i
    obtain ⟨l,hl⟩ := uses u j
    have ht := hm j
    rw [← he,hk,hl] at ht
    exact h.independent _ _ ht
  · rintro (_|(_|_))
    · exact h.clear
    · exact hx
    · exact hy

theorem concentrated (h : Groups T P d) (hc : Supply G L T (2*r) p)
    (ht : 0 < T.card) (hs : 0 < s) (hm : 0 < M)
    (hj : 4*P*s ≤ T.card) (hc' : M*d*p ≤ s*(2*r)) (hk : K+2 ≤ r) (hq : demand n K ≤ 2*r)
    (hr : ∀ u ∈ T, Root hn G K z u) :
    ∃ (v : Tri W) (χ : W → Tint) (U : Finset (Tri W)), distinct v ∧ U ⊆ T ∧
      T.card*M^2 ≤ 32*P^2*(U.card*4^(K+3)) ∧ Groups U M d ∧
      ∀ u ∈ U, Frame hn G K v u ∧ Paint hn G K χ u := by
  let F := fun u => insert z (block hn G K u)
  have hh : ∀ u ∈ T, (F u).card < r := by
    intro u hu
    have he := (controlled (hr _ hu).fail).size
    exact (card_insert_le _ _).trans_lt (by omega)
  obtain ⟨x,y,U,hu,hn',hxy,hl,hg,hf⟩ := concentrate h hc ht hs (by omega) hm hj hc' F hh
  have hc₁ : ∀ t ∈ U, Frame hn G K (z,x,y) t := by
    intro t ht
    obtain ⟨ha,hb,hx,hy⟩ := hf t ht
    exact (hr _ (hu ht)).frame ha hb (fun h => hx (mem_insert_of_mem h))
      (fun h => hy (mem_insert_of_mem h)) (hq.trans (hc.witnesses (hu ht)))
  obtain ⟨χ,D,hd,he,hp⟩ := colour hc₁
  obtain ⟨u,ht⟩ := hn'
  obtain ⟨_,_,hx,hy⟩ := hf u ht
  exact ⟨_,χ,D,⟨fun h => hx (mem_insert.mpr (Or.inl h.symm)),
    fun h => hy (mem_insert.mpr (Or.inl h.symm)),hxy⟩,hd.trans hu,
    hl.trans (Nat.mul_le_mul_left _ he),hg.sub hd,hp⟩

end Turaudit.Rich
