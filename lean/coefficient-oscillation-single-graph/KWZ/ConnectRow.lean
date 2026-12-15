import KWZ.FamilyGraph
import Mathlib.Data.Set.Card

/-! # Reachability through blocks after removing at most one vertex -/
namespace KWZ.Family
open SimpleGraph
variable {m : ℕ} {s : Set (Vertex m)}

abbrev pt (p : Point m) : Vertex m := .inl p
abbrev wit (r : Bool) (b : Block m) (c : Bool) : Vertex m := .inr (r,b,c)

def Hit (z : ↥(sᶜ)) (v : Vertex m) : Prop :=
  ∀ hv : v ∈ sᶜ, ((H m).induce sᶜ).Reachable z ⟨v,hv⟩

lemma survive (hs : s.Subsingleton) {x y : Vertex m} (h : x ≠ y) :
    x ∈ sᶜ ∨ y ∈ sᶜ := by
  by_cases hx : x ∈ s
  · exact .inr (fun hy => h (hs hx hy))
  · exact .inl hx

variable {z : ↥(sᶜ)}

lemma Hit.step {x y : Vertex m} (hx : Hit z x) (hu : x ∈ sᶜ)
    (ha : (H m).Adj x y) : Hit z y := by
  intro hy
  have he : ((H m).induce sᶜ).Adj ⟨x,hu⟩ ⟨y,hy⟩ := ha
  exact (hx hu).trans he.reachable

lemma Hit.block {p q : Point m} (hp : Hit z (pt p)) (hs : s.Subsingleton)
    (hv : pt p ∈ sᶜ) (r : Bool) (b : Block m)
    (ha : belongs p (r,b,false)) (hb : belongs q (r,b,false)) : Hit z (pt q) := by
  have h : ∃ c, wit r b c ∈ sᶜ := by
    rcases survive hs (show wit r b false ≠ wit r b true by simp [wit]) with h|h
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
  obtain ⟨c,hc⟩ := h
  have he : Hit z (wit r b c) := hp.step hv ha
  exact he.step hc hb

def Intact (s : Set (Vertex m)) (r : Bool) := ∀ i, pt (row r i) ∈ sᶜ

lemma intact_exists (hs : s.Subsingleton) : ∃ r, Intact s r := by
  by_cases h : Intact s false
  · exact ⟨false,h⟩
  unfold Intact at h
  push Not at h
  obtain ⟨i,hi⟩ := h
  refine ⟨true,fun j => ?_⟩
  exact (survive hs (show pt (row false i) ≠ pt (row true j) by simp [pt,row])).resolve_left hi

lemma along_row (hs : s.Subsingleton) {r : Bool} (hr : Intact s r) (i : Fin (m+1)) :
    Hit z (pt (row r 0)) ↔ Hit z (pt (row r i)) := by
  induction i using Fin.induction with
  | zero => exact Iff.rfl
  | succ i ih =>
    refine ih.trans ⟨fun h => ?_,fun h => ?_⟩
    · exact h.block hs (hr _) r (.inl i) (Or.inl rfl) (Or.inr (.inl rfl))
    · exact h.block hs (hr _) r (.inl i) (Or.inr (.inl rfl)) (Or.inl rfl)

lemma entire_row (hs : s.Subsingleton) {r : Bool} (hr : Intact s r) {i : Fin m}
    (hi : pt (shared i) ∈ sᶜ) (hz : Hit z (pt (shared i))) (j : Fin (m+1)) :
    Hit z (pt (row r j)) := by
  have hb : Hit z (pt (row r i.castSucc)) :=
    hz.block hs hi r (.inl i) (Or.inr (.inr rfl)) (Or.inl rfl)
  exact (along_row hs hr j).mp ((along_row hs hr i.castSucc).mpr hb)

end KWZ.Family
