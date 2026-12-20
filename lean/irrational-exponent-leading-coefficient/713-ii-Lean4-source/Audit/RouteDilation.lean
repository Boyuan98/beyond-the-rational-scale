module

public import Audit.RouteMaps

/-! Select disjoint domain and range of a dilation by two-colouring its endpoints. Maintain a large, separate reservoir of right indices. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Routing
open Selector Finset Transport Matching Boards Real Filter
open scoped Classical
variable {V : Type*} {A Z S : Finset V} {E F Y : Finset (V × V)} {N θ : ℝ}
    {C : Comp V} {i : Bool} {D : Finset (Finset (V × V))} {U : Bool → V → V} {T : V → V}
    {x y z : V}

structure Dilation (C : Comp V) (A Z : Finset V) (T : V → V) : Prop where
  free : Disjoint A Z
  moved : ∀ a∈A, T a∉A
  outside : ∀ a∈A, T a∉Z
  inj : Set.InjOn T A
  agree : ∀ x∈A, ∀ y∈A, C true x (T x) y (T y)

def unused [Fintype V] (E : Finset (V × V)) := univ \ (dom E ∪ ran E)

theorem to_dilation [Fintype V] (he : Independent E) (hc : Compatible C true E)
    (hd : Disjoint (dom E) (ran E)) :
    Dilation C (dom E) (unused E) (lookup E) := by
  have hr (x) (hx : x∈dom E) : lookup E x ∈ ran E :=
    on_image.mpr ⟨_,reads hx,rfl⟩
  exact ⟨disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp hy).2 (mem_union_left _ hx),
    fun a ha hu => disjoint_left.mp hd hu (hr a ha),
    fun a ha hu => (mem_sdiff.mp hu).2 (mem_union_right _ (hr a ha)),
    inj he,fun _ hx _ hy => read_pair hc hx hy⟩

theorem unused_size [Fintype V] (E : Finset (V × V)) :
    Fintype.card V ≤ (unused E).card + 2*E.card := by
  have hu := Nat.sub_le_iff_le_add.mp (le_card_sdiff (dom E ∪ ran E) univ)
  rw [card_univ] at hu
  exact hu.trans (Nat.add_le_add_left ((card_union_le _ _).trans
    ((Nat.add_le_add card_image_le card_image_le).trans_eq (two_mul _).symm)) _)

theorem dilation [Fintype V] {n : ℕ} (hc : Matching.Supply C true N θ)
    (he : needSize N θ ≤ ((univ : Finset V).offDiag.card:ℝ))
    (hm : 4*(n:ℝ) ≤ matchSize N θ) :
    ∃ A Z T, Dilation C A Z T ∧ A.card=n ∧ Fintype.card V ≤ Z.card + 2*n := by
  have ho : off (univ : Finset V).offDiag := fun _ hp => (mem_offDiag.mp hp).2.2
  obtain ⟨Y,hy,hb,hi,hq⟩ := hc _ ho he
  obtain ⟨F,hf,hs,hd⟩ := colour_split (E:=Y) (fun p hp => ho p (hy hp))
  have h₁ : 4*n ≤ Y.card := by exact_mod_cast hm.trans hb
  have h₂ : n≤F.card := by omega
  obtain ⟨J,hj,hj'⟩ := exists_subset_card_eq h₂
  have hh := hj.trans hf
  have hu : Disjoint (dom J) (ran J) :=
    hd.mono (image_mono _ hj) (image_mono _ hj)
  have hf' : Compatible C true J := fun _ hx _ hy => hq _ (hh hx) _ (hh hy)
  exact ⟨_,_,_,to_dilation (hi.sub hh) hf' hu,(size_dom (hi.sub hh)).trans hj',
    hj' ▸ unused_size J⟩

end Turaudit.Routing
