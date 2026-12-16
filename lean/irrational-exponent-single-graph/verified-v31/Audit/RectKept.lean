module

public import Audit.RectBadBases

/-! After the two exceptional sets are removed, the seven original roles are injective and all bases avoid the preselected block. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Rect
open Finset SimpleGraph
open scoped Classical
variable {W U V : Type*} [Fintype W] {J : Reln W} {A K B H D : ℕ}
  {M : Glue.Block U V} {G : SimpleGraph W} {t : Record W}

def kept (M : Glue.Block U V) (G : SimpleGraph W) (K : ℕ) (J : Reln W) (A B : ℕ) :=
  (records M G K J A).filter fun t =>
    (∀ a b, ¬collision J B t a b) ∧ (∀ a, ¬spoil M G K t a)

theorem discard (hH : ∀ i, deg (rev J) i ≤ H) (hD : ∀ x, deg J x ≤ D) :
    (records M G K J A).card ≤ (kept M G K J A B).card +
    9*((edges J + excess J B)*(H*D^3)) + 3*((order (rev J)*H^3)*(D^2*(K+2))) := by
  let R := records M G K J A
  let X (ab : Option Bool × Option Bool) := R.filter fun t => collision J B t ab.1 ab.2
  let Y (a : Option Bool) := R.filter fun t => spoil M G K t a
  have hX : (univ.biUnion X).card ≤ 9*((edges J + excess J B)*(H*D^3)) := by
    simpa using Low.many X (fun ab => bad_row (M:=M) (G:=G) (K:=K) (A:=A) (B:=B) hH hD
      ab.1 ab.2 (fun _ ht => mem_filter.mp ht))
  have hY : (univ.biUnion Y).card ≤ 3*((order (rev J)*H^3)*(D^2*(K+2))) := by
    simpa using Low.many Y (fun a => bad_base (M:=M) (G:=G) (K:=K) (A:=A) hH hD
      a (fun _ ht => mem_filter.mp ht))
  have h : R ⊆ kept M G K J A B ∪ univ.biUnion X ∪ univ.biUnion Y := by
    intro t ht
    by_cases hy : ∀ a, ¬spoil M G K t a
    · apply mem_union_left
      by_cases hx : ∀ a b, ¬collision J B t a b
      · exact mem_union_left _ (mem_filter.mpr ⟨ht,hx,hy⟩)
      push Not at hx
      obtain ⟨a,b,hb⟩ := hx
      exact mem_union_right _ (mem_biUnion.mpr ⟨(a,b),mem_univ _,mem_filter.mpr ⟨ht,hb⟩⟩)
    · push Not at hy
      obtain ⟨a,ha⟩ := hy
      exact mem_union_right _ (mem_biUnion.mpr ⟨a,mem_univ _,mem_filter.mpr ⟨ht,ha⟩⟩)
  exact ((card_le_card h).trans (card_union_le _ _)).trans
    (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add_left hX _)) hY)

theorem selected (ht : t ∈ kept M G K J A B) :
    Low.Selects (thin J B) (thin (rev J) A) t.2 t.1 := by
  obtain ⟨hr,hc,_⟩ := mem_filter.mp ht
  exact ⟨fun a => (Pairing.mem_choices.mp ((in_records.mp hr).1 a)).2,
    fun a b h => Classical.byContradiction fun he => hc a b ⟨h,he⟩⟩

theorem physical (hg : Inside G J) (ht : t ∈ kept M G K J A B) :
    Low.attached G t.2 t.1 ∧ Function.Injective (Low.assign t.2 t.1) ∧
    ∃ S, Pairing.Stops M G K (Low.ends t.1) S ∧ ∀ a, t.2 a ∉ S := by
  have h := selected ht
  obtain ⟨hr,_,hs⟩ := mem_filter.mp ht
  have hm := incidence hr
  refine ⟨fun a => ⟨(hg.adj _ _ (hm a).2.1).symm,(hg.adj _ _ (hm a).2.2).symm⟩,
    ?_,_,hits (in_records.mp hr).2,fun a ha => hs a (.inl ha)⟩
  apply Wire.sum_inj
  · intro a b ht
    exact Classical.byContradiction fun hab => ((in_thin _).mp (h.pair a b hab)).2.1 ht
  · rintro (_|a) (_|b) he
    · rfl
    · exact False.elim ((hm b).1 he)
    · exact False.elim ((hm a).1 he.symm)
    · exact congrArg some (Classical.byContradiction fun hn => hs a (.inr ⟨b,hn,he⟩))
  · rintro a (_|b)
    · exact hg.ne (hm a).2.1 (hm a).2.1
    · exact hg.ne (hm a).2.1 (hm b).2.2

end Turaudit.Rect
