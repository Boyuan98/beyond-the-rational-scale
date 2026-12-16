module

public import Audit.RouteRows

/-! Build the exact routes consumed by the active and inactive selector proofs. Retain injectivity and disjointness needed for choosing the three explicit switch indices later. -/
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
variable {B : Finset V}

structure Proper (B : Finset V) (R : Routes (↥B) V L C) : Prop where
  base : ∀ x, R.base x=x.val
  distinct : ∀ i, Function.Injective (R.U i)
  extra : ∀ i x, R.U i x ∉ B

def make (h : Maps C S U T) (ht : ∀ i, Tagged C i (P i))
    (hb : B ⊆ kept S (misses S P U T)) (hh : S.card ≤ 2*B.card) (hp : 0<B.card) :
    Routes (↥B) V L C :=
  let hs := hb.trans subset_kept
  { base := Subtype.val
    U := pull B U
    T := T
    diff := fun i x y => h.shift i _ (hs x.property) _ (hs y.property)
    ratio := fun i j x y => h.ratio i j _ (hs x.property) _ (hs y.property)
    distinct := fun x => h.ne _ (hs x.property)
    K := fun i => restrict B (P i)
    marks := few_marks hb hh
    tag := fun i _ _ _ _ h₁ h₂ he => ht i _ _ _ _ h₁ h₂ he
    S := S.card
    large := by rw [Fintype.card_coe]; omega
    sparse := few_bad hb (ht true) }

theorem proper (h : Maps C S U T) (ht : ∀ i, Tagged C i (P i))
    (hb : B ⊆ kept S (misses S P U T)) (hh : S.card ≤ 2*B.card) (hp : 0<B.card) :
    Proper B (make h ht hb hh hp) := by
  have hs : B ⊆ S := hb.trans subset_kept
  exact ⟨fun _ => rfl,fun i x y he => Subtype.ext (h.inj i (hs x.property) (hs y.property) he),
    fun i x he => h.fresh i _ (hs x.property) (hs he)⟩

theorem Large.routes [Fintype V] (h : Large N) (h₁ : low N/2 ≤ (Fintype.card V:ℝ))
    (h₂ : (Fintype.card V:ℝ) ≤ high N) (hc : Complete C N) :
    ∃ (B : Finset V) (R : Routes (↥B) V (Palette N) C),
      Proper B R ∧ finalSize N ≤ (B.card:ℝ) := by
  obtain ⟨S,U,T,ht,hs⟩ := h.maps h₁ h₂ hc
  choose Q hq he using h.partial_tags h₂ hc
  have hd := ht.defects he
  have hf := h.final hs hd
  have hh := half (h.missing hs hd)
  let B := kept S (misses S Q U T)
  have hp : 0<B.card := by
    exact_mod_cast (show 0<finalSize N from rpow_pos_of_pos h.pos _).trans_le hf
  exact ⟨B,_,proper ht hq (Subset.refl B) hh hp,hf⟩

end Turaudit.Routing
