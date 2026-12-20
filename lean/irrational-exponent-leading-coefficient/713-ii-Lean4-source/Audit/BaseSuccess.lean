module

public import Audit.BaseDRC

/-! Convert support counts to counts in the ordered product of menu entries, keeping every multiplicity. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Subcritical
open Finset SimpleGraph Rect Cubic CycleGroup Pairing Filter PowScale
open scoped Classical
variable {Ω W : Type*} [Fintype Ω] {n K R U p : ℕ} {hn : R0.Legal n}
    {G : SimpleGraph W} {x y : Ω → W} {A X : Finset W}

def avail (hn : R0.Legal n) (G : SimpleGraph W) (K : ℕ) (x : Ω → W) :=
  (univ : Finset (Tri Ω)).filter fun t => Glue.Available (Glue.small hn) G K (vec (Pick.rowTriple x t))

theorem row_cost (h : Glue.Incidences G x y R) (B : Finset (Tri W)) :
    ((univ : Finset (Tri Ω)).filter fun t => Pick.rowTriple x t ∈ B).card ≤ B.card*R^3 := by
  apply FinCount.upper (f:=Pick.rowTriple x) (fun _ ht => (mem_filter.mp ht).2)
  rintro ⟨r,s,t⟩ _
  let V := fun w => univ.filter fun a => x a=w
  apply le_trans _ (show (V r ×ˢ V s ×ˢ V t).card ≤ R^3 by
    simp only [card_product,pow_succ,pow_zero,one_mul,mul_assoc]
    exact Nat.mul_le_mul (h.atom _) (Nat.mul_le_mul (h.atom _) (h.atom _)))
  apply card_le_card
  intro u hu
  obtain ⟨h₁,he⟩ := Prod.mk.inj (FinCount.mem.mp hu).2
  obtain ⟨h₂,h₃⟩ := Prod.mk.inj he
  exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,h₁⟩,mem_product.mpr
    ⟨mem_filter.mpr ⟨mem_univ _,h₂⟩,mem_filter.mpr ⟨mem_univ _,h₃⟩⟩⟩

theorem avail_count (h : Glue.Incidences G x y R) (ha : univ.image y ⊆ A)
    (hs : (univ.image x).card ≤ R) (hn : R0.Legal n) (K U : ℕ) :
    (avail hn G K x).card ≤ R*U*Fintype.card Ω^2+
      (candidate hn G K U A (univ.image x)).card*R^3 := by
  let B := candidate hn G K U A (univ.image x)
  let E := uncommon G x U A ×ˢ (univ : Finset (Ω × Ω))
  let T := (univ : Finset (Tri Ω)).filter fun t => Pick.rowTriple x t ∈ B
  have ht : avail hn G K x ⊆ E ∪ T := by
    intro u hu
    rcases lt_or_ge (Pairs.onPool G A (x u.1)).card U with hh|hh
    · exact mem_union_left _ (mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,hh⟩,mem_univ _⟩)
    · have hw (w) := mem_image_of_mem x (mem_univ w)
      exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,mem_filter.mpr
        ⟨mem_product.mpr ⟨hw _,mem_product.mpr ⟨hw _,hw _⟩⟩,hh,(mem_filter.mp hu).2⟩⟩)
  apply (card_le_card ht).trans ((card_union_le _ _).trans (Nat.add_le_add _ (row_cost h B)))
  rw [show E.card = (uncommon G x U A).card * Fintype.card Ω^2 by simp [E,sq]]
  exact Nat.mul_le_mul_right _ (few_uncommon h ha hs)

end Turaudit.Subcritical
