module

public import Audit.Private
public import Audit.HostPlace

/-! The replacement conclusion needed in §9.4 is for every bounded set
of exclusions, after a pair of private choices is fixed. A path's new
vertices are indexed by Z, excluding the protected ends and colours. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Sample
open Finset Function
open scoped Classical
variable {I U Q Z : Type*} [Fintype I] [Fintype U] [Fintype Z]

def valid (K : ℕ) (P : (Z → Q) → Prop) :=
  ∀ S : Finset Q, S.card ≤ K → ∃ g : Z → Q, P g ∧ Injective g ∧ ∀ z, g z ∉ S

omit [Fintype Z] in
theorem trim (K : ℕ) (P : (Z → Q) → Prop) (F : Finset Q)
    (supply : ∀ S : Finset Q, S.card ≤ K → Disjoint S F →
      ∃ g : Z → Q, P g ∧ Injective g ∧ ∀ z, g z ∉ S ∪ F) : valid K P := by
  intro S hs
  obtain ⟨g,h,hi,hf⟩ := supply (S \ F) (card_le_card sdiff_subset |>.trans hs)
    sdiff_disjoint
  exact ⟨g,h,hi,fun z hz => hf z (by
    by_cases he : g z ∈ F
    · exact mem_union_right _ he
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hz,he⟩))⟩

theorem place [Nonempty Q] (K : ℕ) (R : Finset Q) (P : U → (Z → Q) → Prop)
    (size : R.card + Fintype.card U * Fintype.card Z ≤ K)
    (supply : ∀ u, valid K (P u)) :
    ∃ g : U → Z → Q, (∀ u, P u (g u)) ∧ Injective (uncurry g) ∧ ∀ u z, g u z ∉ R := by
  let foot := fun (_u : U) (g : Z → Q) => univ.image g
  let good := fun u g => P u g ∧ Injective g
  have local' : ∀ u ∈ (univ : Finset U), ∀ S : Finset Q, S.card ≤ K →
      ∃ g : Z → Q, good u g ∧ (foot u g).card ≤ Fintype.card Z ∧ Disjoint (foot u g) S := by
    intro u _ S hs
    obtain ⟨g,h,hi,hf⟩ := supply u S hs
    refine ⟨g,⟨h,hi⟩,card_image_le.trans (by rw [card_univ]),disjoint_left.mpr ?_⟩
    intro x hx hxs
    obtain ⟨z,_,rfl⟩ := mem_image.mp hx
    exact hf z hxs
  obtain ⟨g,hh,hd⟩ := Fresh.choose_disjoint univ R good foot (Fintype.card Z) K
    (by rw [card_univ]; exact size) local'
  have hm : ∀ u z, g u z ∈ foot u (g u) := fun u z => mem_image_of_mem _ (mem_univ z)
  refine ⟨g,fun u => (hh u (mem_univ _)).1.1,?_,
    fun u z => disjoint_left.mp (hh u (mem_univ _)).2.2 (hm u z)⟩
  rintro ⟨u,z⟩ ⟨v,w⟩ h
  by_cases e : u=v
  · subst v
    exact Prod.ext rfl ((hh u (mem_univ _)).1.2 h)
  change g u z = g v w at h
  exact False.elim (disjoint_left.mp (hd u (mem_univ _) v (mem_univ _) e)
    (hm u z) (show g u z ∈ foot v (g v) from h.symm ▸ (hm v w)))

variable {X : I → Type*} [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]

theorem realize [Nonempty Q] (K : ℕ) (R : Finset Q) (a b : U → I) (ne : ∀ u, a u ≠ b u)
    (c : ∀ i, X i → Bool → Q) (key : ∀ i b, Injective (fun y => c i y b))
    (apart : ∀ i y, Injective (c i y))
    (P : U → (Bool → Q) → (Bool → Q) → (Z → Q) → Prop)
    (size : R.card+Fintype.card I*2 + Fintype.card U * Fintype.card Z ≤ K)
    (many : ∀ i, budget I U * (4+2*R.card) ≤ Fintype.card (X i))
    (rare : ∀ u, small (budget I U) (fun z : X (a u) × X (b u) =>
      ¬ valid K (P u (c (a u) z.1) (c (b u) z.2)))) :
    ∃ (f : ∀ i, X i) (g : U → Z → Q),
      (∀ u, P u (c (a u) (f (a u))) (c (b u) (f (b u))) (g u)) ∧
      let w := Sum.elim (fun p : I × Bool => c p.1 (f p.1) p.2) (uncurry g)
      Injective w ∧ ∀ i, w i ∉ R := by
  obtain ⟨f,hi,hf,h⟩ := private_ok c key R a b ne
    (fun u y z => valid K (P u y z)) apart many rare
  let y := fun p : I × Bool => c p.1 (f p.1) p.2
  let S := R ∪ univ.image y
  have hS : S.card ≤ R.card+Fintype.card I*2 :=
    (card_union_le _ _).trans (Nat.add_le_add_left
      (card_image_le.trans (by simp [Fintype.card_prod])) _)
  obtain ⟨g,hg,hinj,hr⟩ := place K S _ ((Nat.add_le_add_right hS _).trans size) h
  refine ⟨f,g,hg,Wire.sum_inj hi hinj ?_,?_⟩
  · rintro p ⟨u,z⟩ e
    apply hr u z
    exact mem_union_right _ (mem_image.mpr ⟨p,mem_univ _,e⟩)
  · rintro (⟨i,d⟩|⟨u,z⟩)
    · exact hf i d
    · exact fun e => hr u z (mem_union_left _ e)

end Turaudit.Sample
