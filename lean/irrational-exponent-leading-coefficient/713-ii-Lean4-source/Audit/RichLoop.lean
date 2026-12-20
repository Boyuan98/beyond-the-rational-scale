module

public import Audit.RichSlots

/-! Every loop in the reversed table supplies all transversals except the last one on the first arm. The last arm itself determines the blocking set. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Rich
open Finset SimpleGraph Cubic
open scoped Classical
variable {W : Type*} [Fintype W] {T : Finset (Tri W)} {S : Finset (Pair W)} {n K : ℕ}
    {hn : R0.Legal n} {G : SimpleGraph W} {χ : W → Tint} {v : Tri W}

theorem no_loop (hv : distinct v) (hs : S ⊆ clean T)
    (hp : ∀ u ∈ T, Frame hn G K v u ∧ Paint hn G K χ u) :
    ¬Darts.Loop (table T) S (n+1) := by
  intro hl
  obtain ⟨E,hc⟩ := Darts.start_left hn hl
  have ha (i : Fin (n+1)) (a : Bool) := member (mem_filter.mp (hs (hc.inside i))).1 a
  have ht : ∀ a i, slot (loom E) a i ∈ T := by
    intro a i
    rw [read_slot hs hc a i]
    exact ha i a
  have hh := hp (target (loom E)) (ht _ _)
  have hb := controlled hh.1.fail
  let F := block hn G K (target (loom E))
  have h₁ : ∀ p, loom E p ∉ F := by
    intro p h
    obtain ⟨u,hu,j,hj⟩ := in_role hs hc p
    have hm := hh.2.blue _ h
    rw [hj,(hp u hu).2.colour] at hm
    contradiction
  have h₂ : ∀ p i, loom E p ≠ Low.list3 v i := by
    intro p i
    obtain ⟨u,hu,j,hj⟩ := in_role hs hc p
    rw [hj]
    exact (hp u hu).1.apart j i
  have h₃ : ∀ p i, R0.inc p (.base i) → G.Adj (loom E p) (Low.list3 v i) := by
    rintro (⟨a,i⟩|i) j h
    · change some (R0.side i)=j at h
      subst j
      exact (hp _ (ha i a)).1.bases (some (R0.side i))
    · change none=j at h
      subst j
      exact (hp _ (ha i false)).1.bases none
  have : Nonempty W := ⟨v.1⟩
  let L (j : R0.Link n) := witnesses G (slot (loom E) j.val.1 j.val.2)
  obtain ⟨g,hg,hw⟩ := fresh_lists (reserved F v (loom E)) L (fun j =>
    (reserve_budget (v:=v) (f:=loom E) hb.size).trans_le
      (hp _ (ht j.val.1 j.val.2)).1.enough)
  exact obstructed_roles hb (loom_inj hs hc (fun _ hu => (hp _ hu).2)) hv hh.1.clear h₁ h₂ h₃ hg
    (fun j => (hw j).2) (fun j => (mem_filter.mp (hw j).1).2)

end Turaudit.Rich
