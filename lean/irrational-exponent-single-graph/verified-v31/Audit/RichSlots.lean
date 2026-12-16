module

public import Audit.RichGraph
public import Audit.LoopStart

/-! Read the loop in its prescribed orientation, preserving the ordered terminal triple. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Rich
open Finset SimpleGraph Cubic
open scoped Classical
variable {W : Type*} {T : Finset (Tri W)} {S : Finset (Pair W)} {n K : ℕ} {hn : R0.Legal n}
    {G : SimpleGraph W} {χ : W → Tint} {E : Fin (n+1) → Pair W}

def loom (E : Fin (n+1) → Pair W) : R0.Pt n → W
  | .row a i => pt (R0.side i) (arm (E i) a)
  | .z i => edge (E i)

theorem read_slot (hs : S ⊆ clean T) (hc : Darts.Chain (table T) S E R0.side)
    (a : Bool) (i : Fin (n+1)) : slot (loom E) a i = arm (E i) a := by
  have he := (mem_filter.mp (hs (hc.inside i))).1
  have hf : loc (!R0.side i) (E i)=loc (R0.side (R0.after i)) (E (R0.after i)) :=
    hc.follow i
  have hj : pt (!R0.side i) (arm (E i) a) =
      pt (R0.side (R0.after i)) (arm (E (R0.after i)) a) := by
    cases a
    · exact congrArg Prod.fst hf
    · exact congrArg Prod.snd hf
  apply ext (b:=R0.side i)
  · cases h : R0.side i <;> simp [slot,loom,pt,h]
  · rw [hj]
    cases h : R0.side i <;> simp [slot,loom,pt,h]
  · rw [shared he a]
    unfold slot
    split <;> rfl

theorem in_role (hs : S ⊆ clean T) (hc : Darts.Chain (table T) S E R0.side)
    (p : R0.Pt n) : ∃ u ∈ T, ∃ i, loom E p = atRole u i := by
  rcases p with ⟨a,i⟩ | i
  · exact ⟨_,member (mem_filter.mp (hs (hc.inside i))).1 a,some (R0.side i),rfl⟩
  · exact ⟨_,member (mem_filter.mp (hs (hc.inside i))).1 false,none,rfl⟩

theorem loom_inj (hs : S ⊆ clean T) (hc : Darts.Chain (table T) S E R0.side)
    (hp : ∀ u ∈ T, Paint hn G K χ u) : Function.Injective (loom E) := by
  have hne (a : Bool) (i j : Fin (n+1)) : loom E (.row a i) ≠ loom E (.z j) := by
    have h₁ := (hp _ (member (mem_filter.mp (hs (hc.inside i))).1 a)).colour (some (R0.side i))
    have h₂ := (hp _ (member (mem_filter.mp (hs (hc.inside j))).1 false)).colour none
    change χ (loom E (.row a i)) = _ at h₁
    change χ (loom E (.z j)) = _ at h₂
    intro h
    rw [h,h₂] at h₁
    cases Option.some.inj h₁
  rintro (⟨a,i⟩|i) (⟨b,j⟩|j) he
  · by_cases hij : i=j
    · subst j
      rw [separates (mem_filter.mp (hs (hc.inside i))).2 (R0.side i) (a₁:=a) (a₂:=b) he]
    · have ht : Disjoint (tags (loc (R0.side i) (E i))) (tags (loc (R0.side j) (E j))) :=
        hc.tags i j hij
      exact False.elim (Finset.disjoint_left.mp ht (point_tag _ a _)
        (by change loom E (.row a i) ∈ _; rw [he]; exact point_tag _ b _))
  · exact False.elim (hne a i j he)
  · exact False.elim (hne b j i he.symm)
  · by_cases hij : i=j
    · rw [hij]
    · have ht : Disjoint ({loom E (.z i)} : Finset W) {loom E (.z j)} := hc.labels i j hij
      exact False.elim (Finset.disjoint_left.mp ht (mem_singleton_self _) (mem_singleton.mpr he))

end Turaudit.Rich
