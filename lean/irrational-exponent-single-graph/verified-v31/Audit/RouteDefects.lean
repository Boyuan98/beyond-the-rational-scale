module

public import Audit.RouteMiss

/-! Charge four types of missing entries, including the two pullbacks along different ordered-coordinate maps. Injectivity is checked separately on each coordinate and only on the common domain. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Routing
open Selector Finset Transport Matching Boards Real Filter
open scoped Classical
variable {V : Type*} {A Z S : Finset V} {E F Y : Finset (V × V)} {N θ : ℝ}
    {C : Comp V} {i : Bool} {D : Finset (Finset (V × V))} {U : Bool → V → V} {T : V → V}
    {x y z : V}
variable {L : Type*}
variable {P : Bool → Labels.Partial V L}

def blank (S : Finset V) (Q : Labels.Partial V L) (f g : V → V) :=
  (S ×ˢ S).filter fun p => ¬Q.good (f p.1) (g p.2)

theorem blank_mem {Q : Labels.Partial V L} {f g : V → V}
    (hx : x∈S) (hy : y∈S) (h : ¬Q.good (f x) (g y)) : (x,y)∈blank S Q f g :=
  on_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,h⟩

theorem blank_count [Fintype V] (Q : Labels.Partial V L) {f g : V → V}
    (hf : Set.InjOn f S) (hg : Set.InjOn g S) : (blank S Q f g).card ≤ (holes Q).card := by
  apply card_le_card_of_injOn (fun p => (f p.1,g p.2))
  · intro p hp
    exact no_tag.mpr (on_filter.mp hp).2
  · intro p hp q hq he
    obtain ⟨hp,hp'⟩ := mem_product.mp (on_filter.mp hp).1
    obtain ⟨hq,hq'⟩ := mem_product.mp (on_filter.mp hq).1
    exact Prod.ext (hf hp hq (Prod.mk.inj he).1) (hg hp' hq' (Prod.mk.inj he).2)

def misses (S : Finset V) (P : Bool → Labels.Partial V L) (U : Bool → V → V) (T : V → V) :=
  (univ.biUnion fun i => blank S (P i) id id) ∪
    (univ.biUnion fun i => blank S (P true) (U i) (T ∘ U i))

theorem misses_tag (i : Bool) (hx : x∈S) (hy : y∈S) (h : ¬(P i).good x y) :
    (x,y) ∈ misses S P U T :=
  mem_union_left _ (mem_biUnion.mpr ⟨i,mem_univ _,blank_mem hx hy h⟩)

theorem misses_switch (i : Bool) (hx : x∈S) (hy : y∈S)
    (h : ¬(P true).good (U i x) (T (U i y))) : (x,y) ∈ misses S P U T :=
  mem_union_right _ (mem_biUnion.mpr ⟨i,mem_univ _,blank_mem hx hy h⟩)

theorem bool_bound {X : Type*} [DecidableEq X] (F : Bool → Finset X) {b : ℝ}
    (h : ∀ i, ((F i).card:ℝ) ≤ b) : ((univ.biUnion F).card:ℝ) ≤ 2*b := by
  have hu := choice_le (R:=univ) (F:=F) (fun i _ => h i)
  rw [Pairing.card_choices,card_univ,Fintype.card_bool,Nat.cast_ofNat] at hu
  exact (Nat.cast_le.mpr card_biUnion_le).trans hu

theorem Maps.defects [Fintype V] (h : Maps C S U T)
    (hp : ∀ i, ((holes (P i)).card:ℝ) ≤ 2*needSize N fullCut) :
    ((misses S P U T).card:ℝ) ≤ 8*needSize N fullCut := by
  let F := fun i => blank S (P i) id id
  let G := fun i => blank S (P true) (U i) (T ∘ U i)
  have h₁ := bool_bound F (fun i => (Nat.cast_le.mpr
    (blank_count (S:=S) (P i) (Set.injOn_id _) (Set.injOn_id _))).trans (hp i))
  have h₂ := bool_bound G (fun i => (Nat.cast_le.mpr
    (blank_count (P true) (h.inj i) (h.comp i))).trans (hp true))
  have he : ((misses S P U T).card:ℝ) ≤ ((univ.biUnion F).card:ℝ)+((univ.biUnion G).card:ℝ) := by
    exact_mod_cast card_union_le (univ.biUnion F) (univ.biUnion G)
  apply (he.trans (add_le_add h₁ h₂)).trans
  exact le_of_eq (by ring)

end Turaudit.Routing
