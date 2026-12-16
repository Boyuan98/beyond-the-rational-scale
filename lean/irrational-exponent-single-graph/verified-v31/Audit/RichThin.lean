module

public import Audit.RichBlocks

/-! Thin the two ordered supports by averaging over deterministic blocks. Density survives without a sampling convention for repeated first entries. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Rich
open Finset SimpleGraph Cubic
open scoped Classical
variable {W : Type*} {T : Finset (Tri W)} {P d A : ℕ}

theorem thin (h : Groups T P d) (hl : A ≤ P) (ha : 0<A) :
    ∃ U ⊆ T, Groups U A d ∧ T.card*A^2 ≤ 4*P^2*U.card := by
  let L := fun b => labels (side T b) A
  let f := fun (u : Tri W) (b : Bool) => bin (side T b) A (pt b u)
  have hn (b : Bool) : (L b).Nonempty := ⟨0,mem_range.mpr (Nat.succ_pos _)⟩
  have hm : ∀ u ∈ T, (f u false,f u true) ∈ L false ×ˢ L true :=
    fun u hu => mem_product.mpr ⟨part_label A (mem_image_of_mem _ hu),part_label A (mem_image_of_mem _ hu)⟩
  obtain ⟨c,_,hc⟩ := FinCount.average hm ((hn false).product (hn true))
  let U := FinCount.slice T (fun u => (f u false,f u true)) c
  have hu : U ⊆ T := fun _ h => (FinCount.mem.mp h).1
  have hp (b : Bool) : (L b).card*A ≤ 2*P := by
    apply (label_size _ _).trans
    rw [two_mul]
    exact Nat.add_le_add (h.size _) hl
  have hs (b : Bool) : (side U b).card ≤ A := by
    let i := if b then c.2 else c.1
    apply le_trans _ (part_size ha (side T b) i)
    apply card_le_card
    intro x hx
    obtain ⟨u,h₁,rfl⟩ := mem_image.mp hx
    obtain ⟨ht,he⟩ := FinCount.mem.mp h₁
    refine FinCount.mem.mpr ⟨mem_image_of_mem _ ht,?_⟩
    unfold i
    cases b
    · exact (Prod.mk.inj he).1
    · exact (Prod.mk.inj he).2
  refine ⟨U,hu,⟨hs,(h.sub hu).choices⟩,?_⟩
  rw [card_product] at hc
  calc
    _ ≤ (L false).card*(L true).card*U.card*A^2 := Nat.mul_le_mul_right _ hc
    _ = ((L false).card*A)*((L true).card*A)*U.card := by ring
    _ ≤ (2*P)*(2*P)*U.card := Nat.mul_le_mul_right _ (Nat.mul_le_mul (hp _) (hp _))
    _ = _ := by ring

end Turaudit.Rich
