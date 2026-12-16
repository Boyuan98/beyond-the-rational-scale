module

public import Audit.SmallCap

/-! It suffices to charge each of the three possible internal repetitions and each possible prescribed label to the same budget before any deletions. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Small
open Finset SimpleGraph Pairing Filter PowScale Real Topology
open scoped Classical
variable {W E : Type*} {S T : Finset E} {p : E → Twin W} {q Q n m : ℕ}
    {A : Option Bool → W} {v : W} {b : Bool} {s : W × W} {ρ : ℝ}
variable {L : Finset (Single W)} {U : Finset (Twin W)} {D B R H K F g : ℕ} {k : Bool}

def collide (S : Finset E) (p : E → Twin W) (f : Single W → W) :=
  S.filter fun t => f (p t).1=f (p t).2

structure Costs (S : Finset E) (p : E → Twin W) (q : ℕ) : Prop extends Tests S p q where
  rows : ∀ b, (collide S p (fun e => e.r b)).card ≤ q
  wits : (collide S p Low.Step.w).card ≤ q

theorem Tests.sub (h : Tests S p q) (hs : T ⊆ S) : Tests T p q :=
  ⟨fun b => (h.centre b).sub hs,fun b k => (h.wit b k).sub hs,fun b k => (h.next b k).sub hs⟩

theorem Cap.total [Fintype W] (hg : Cap W m g) (h : Shut L m)
    (hi : ∀ t ∈ S, p t ∈ FinCount.twins L Low.Step.z)
    (hc : Costs S p q) : S.card ≤ (g+3)*q := by
  let T := S.filter (fun t => Low.clean (p t))
  have hT : T ⊆ S := filter_subset _ _
  have he : Legal L T p := by
    exact ⟨fun t ht => mem_filter.mpr ⟨hi _ (hT ht),(mem_filter.mp ht).2⟩⟩
  have hu := hg.bound h he (hc.toTests.sub hT)
  have hx : S \ T ⊆ collide S p Low.Step.w ∪
      collide S p (fun e => e.r false) ∪ collide S p (fun e => e.r true) := by
    intro e ht
    obtain ⟨hs,hn⟩ := mem_sdiff.mp ht
    by_contra hh
    simp only [mem_union,collide,mem_filter,hs,true_and,not_or] at hh
    exact hn (mem_filter.mpr ⟨hs,hh.1.1,by rintro (_|_);exact hh.1.2;exact hh.2⟩)
  have hv := FinCount.three_loss hx hc.wits (hc.rows false) (hc.rows true)
  have hz := card_sdiff_add_card_eq_card hT
  rw [add_mul]
  omega

end Turaudit.Small
