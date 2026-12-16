module

public import Audit.RichTokens
public import Audit.RichBlocks

/-! Split the points at each marked row into small blocks. Each eligible point belongs to exactly sr blocks, with at most s per prescribed row. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Rich
open Finset SimpleGraph Cubic
open scoped Classical
variable {W : Type*} {T : Finset (Tri W)} {P d r p s M : ℕ}
    {G : SimpleGraph W} {L : W × W → Finset W}

abbrev Place (W : Type*) := Token W × ℕ
def base (a : Place W) := a.1.2

structure Cover (G : SimpleGraph W) (T : Finset (Tri W)) (b : Bool) (P M s r : ℕ) where
  labels : Finset (Place W)
  people : Place W → Finset W
  atPt : W → Finset (Place W)
  count : labels.card*M ≤ 2*P*(s*r)
  size : ∀ a, (people a).card ≤ M
  localSize : ∀ x ∈ side T b, s ≤ (atPoint T b x).card → (atPt x).card=s*r
  single : ∀ x i, ((atPt x).filter fun a => base a=i).card ≤ s
  use : ∀ x ∈ side T b, ∀ a ∈ atPt x, a ∈ labels ∧ x ∈ people a ∧ G.Adj x (base a)

theorem choose_all (hs : Supply G L T r p) (b : Bool) (s : ℕ) :
    ∃ A : W → Finset (Token W), ∀ x,
      A x ⊆ tokens T L b ∧ (∀ t ∈ A x, G.Adj x t.2) ∧ (A x).card ≤ s*r ∧
      (s ≤ (atPoint T b x).card → (A x).card=s*r) ∧
      ∀ i, ((A x).filter fun t => t.2=i).card ≤ s := by
  refine Classical.axiomOfChoice (r:=fun (x : W) (A : Finset (Token W)) =>
    A ⊆ tokens T L b ∧ (∀ t ∈ A, G.Adj x t.2) ∧ A.card ≤ s*r ∧
      (s ≤ (atPoint T b x).card → A.card=s*r) ∧
      ∀ i, (A.filter fun t => t.2=i).card ≤ s) ?_
  intro x
  by_cases he : s ≤ (atPoint T b x).card
  · obtain ⟨H,hH⟩ := rows hs b x he
    exact ⟨H,hH.inside,hH.adj,hH.size.le,fun _ => hH.size,hH.row⟩
  · exact ⟨∅,by simp [he]⟩

theorem cover (hg : Groups T P d) (hs : Supply G L T r p) (b : Bool)
    (hm : 0 < M) (hcap : M*d*p ≤ s*r) :
    Nonempty (Cover G T b P M s r) := by
  obtain ⟨A,hA⟩ := choose_all hs b s
  let Z := tokens T L b
  let F := fun t => (side T b).filter fun x => t ∈ A x
  let g := fun x (t : Token W) => (t,bin (F t) M x)
  have hi : ∀ x, Function.Injective (g x) := fun _ _ _ h => (Prod.mk.inj h).1
  refine ⟨⟨chunks Z F M,fun t => part (F t.1) M t.2,fun x => (A x).image (g x),
    ?_,fun _ => part_size hm _ _,?_,?_,?_⟩⟩
  · apply (chunks_size _ _ _).trans
    have hz : Z.card*M ≤ P*(s*r) := by
      exact (Nat.mul_le_mul_right M (tokens_size hg hs b)).trans
        ((le_of_eq (by ring : P*d*p*M=P*(M*d*p))).trans (Nat.mul_le_mul_left P hcap))
    have hh : (∑ t ∈ Z, (F t).card) ≤ P*(s*r) := by
      unfold F
      rw [Count.exchange Z (side T b) (fun x t => t ∈ A x)]
      apply le_trans _ (Nat.mul_le_mul_right _ (hg.size b))
      apply sum_le_card_nsmul
      intro x _
      exact (card_le_card (show Z.filter (fun t => t ∈ A x) ⊆ A x from
        fun _ h => (mem_filter.mp h).2)).trans (hA x).2.2.1
    rw [two_mul,add_mul]
    exact Nat.add_le_add hh hz
  · intro x _ he
    rw [card_image_of_injective _ (hi x)]
    exact (hA x).2.2.2.1 he
  · intro x i
    apply le_trans _ ((hA x).2.2.2.2 i)
    apply card_le_card_of_injOn Prod.fst
    · intro a ha
      obtain ⟨ha,hb⟩ := mem_filter.mp ha
      obtain ⟨t,ht,rfl⟩ := mem_image.mp ha
      exact mem_filter.mpr ⟨ht,hb⟩
    · intro a ha u hu he
      obtain ⟨t,_,rfl⟩ := mem_image.mp (mem_filter.mp ha).1
      obtain ⟨t',_,rfl⟩ := mem_image.mp (mem_filter.mp hu).1
      exact congrArg (g x) (show t=t' from he)
  · intro x hx a ha
    obtain ⟨t,ht,rfl⟩ := mem_image.mp ha
    have hh : x ∈ F t := mem_filter.mpr ⟨hx,ht⟩
    exact ⟨Pairing.mem_choices.mpr ⟨(hA x).1 ht,part_label M hh⟩,
      FinCount.mem.mpr ⟨hh,rfl⟩,(hA x).2.1 _ ht⟩

end Turaudit.Rich
