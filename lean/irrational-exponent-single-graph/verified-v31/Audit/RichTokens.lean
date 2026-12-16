module

public import Audit.RichBase

/-! Replace random row selection by finite incidences. A point chooses s triples and r actual rows per triple, labelled by the opposite pair. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Rich
open Finset SimpleGraph Cubic
open scoped Classical
variable {W : Type*} {T U : Finset (Tri W)} {P d r p s : ℕ}
    {G : SimpleGraph W} {L : W × W → Finset W}

abbrev Token (W : Type*) := (W × W) × W

def tokens (T : Finset (Tri W)) (L : W × W → Finset W) (b : Bool) :=
  Pairing.choices (menu T (!b)) L

theorem tokens_size (h : Groups T P d) (hs : Supply G L T r p) (b : Bool) :
    (tokens T L b).card ≤ P*d*p := by
  apply le_trans _ (Nat.mul_le_mul_right _ (h.menu_size (!b)))
  apply Pairing.choices_le
  intro q hq
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hq
  exact hs.bound _ hu _

structure Plan (G : SimpleGraph W) (A : Finset (Token W)) (x : W) (s r : ℕ)
    (H : Finset (Token W)) : Prop where
  inside : H ⊆ A
  adj : ∀ t ∈ H, G.Adj x t.2
  size : H.card = s*r
  row : ∀ i, (H.filter fun t => t.2=i).card ≤ s

theorem rows (hs : Supply G L T r p) (b : Bool) (x : W)
    (hh : s ≤ (atPoint T b x).card) :
    ∃ H, Plan G (tokens T L b) x s r H := by
  obtain ⟨E,hE,he⟩ := exists_subset_card_eq hh
  have ht : ∀ u ∈ E, u ∈ T ∧ pt b u=x := fun _ hu => FinCount.mem.mp (hE hu)
  have he' : ∀ u, ∃ S : Finset W, u ∈ E → S ⊆ joint L u ∧ S.card = r := by
    intro u
    by_cases hu : u ∈ E
    · obtain ⟨S,hS,hR⟩ := exists_subset_card_eq (hs.rich u (ht u hu).1)
      exact ⟨S,fun _ => ⟨hS,hR⟩⟩
    · exact ⟨∅,fun hc => (hu hc).elim⟩
  choose S hS using he'
  let f := fun t : Tri W × W => (proj (!b) t.1,t.2)
  let D := Pairing.choices E S
  have hd : ∀ t ∈ D, t.1 ∈ E ∧ t.2 ∈ joint L t.1 := by
    intro t ht
    obtain ⟨he,hi⟩ := Pairing.mem_choices.mp ht
    exact ⟨he,(hS _ he).1 hi⟩
  have hinj : Set.InjOn f D := by
    intro u hu v hv h
    have hx := (ht _ (hd _ hu).1).2.trans (ht _ (hd _ hv).1).2.symm
    exact Prod.ext (proj_ext hx (Prod.mk.inj h).1) (Prod.mk.inj h).2
  refine ⟨D.image f,⟨?_,?_,?_,?_⟩⟩
  · intro t hh
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hh
    exact Pairing.mem_choices.mpr ⟨mem_image_of_mem _ (ht _ (hd _ hu).1).1,joint_mem (hd _ hu).2 _⟩
  · intro t hh
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hh
    obtain ⟨h₁,h₂⟩ := ht _ (hd _ hu).1
    rw [← h₂]
    exact (hs.adj _ h₁ b _ (joint_mem (hd _ hu).2 b)).1
  · rw [card_image_of_injOn hinj,Pairing.card_choices,
      sum_congr rfl (show ∀ u ∈ E,(S u).card=r from fun u h => (hS u h).2)]
    simp [he]
  · intro i
    apply le_trans _ (show (E.image (proj (!b))).card ≤ s from card_image_le.trans he.le)
    apply card_le_card_of_injOn Prod.fst
    · intro t ht
      obtain ⟨u,hu,rfl⟩ := mem_image.mp (mem_filter.mp ht).1
      exact mem_image_of_mem _ (hd _ hu).1
    · exact fun _ hu _ hv h => Prod.ext h ((mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm)

end Turaudit.Rich
