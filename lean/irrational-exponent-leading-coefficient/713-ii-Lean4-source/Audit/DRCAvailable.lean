module

public import Audit.DRCBound

/-! A deficient ordered triple must have all of its common right pairs incident with a set of at most b vertices. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Pairs
open Finset SimpleGraph Cubic Glue
open scoped Classical
variable {W U V : Type*} [Fintype U] [Fintype V]
    {M : Block U V} {G : SimpleGraph W} {b d K : ℕ} {Q : Finset (W × W)}
    {S : Finset W} {R : W → (W × W) → Prop}

structure Atoms (Q : Finset (W × W)) (d : ℕ) : Prop where
  left : ∀ w, (Q.filter fun q => q.1=w).card ≤ d
  right : ∀ w, (Q.filter fun q => q.2=w).card ≤ d

theorem touch_fee {X : Type*} (A : Finset X) (f : X → W) (S : Finset W)
    (hm : ∀ w, (A.filter fun a => f a=w).card ≤ d) :
    (A.filter fun a => f a ∈ S).card ≤ S.card*d := by
  apply FinCount.upper (f:=f) (fun _ h => (mem_filter.mp h).2)
  intro w _
  apply le_trans _ (hm w)
  apply card_le_card
  intro x hx
  obtain ⟨hf,he⟩ := FinCount.mem.mp hx
  exact mem_filter.mpr ⟨(mem_filter.mp hf).1,he⟩

theorem Atoms.fresh (ha : Atoms Q d) (A : Finset W) (hA : A.card ≤ b)
    {T : Finset (W × W)} (ht : T ⊆ Q) (hh : 2*b*d < T.card) :
    ∃ q ∈ T, q.1 ∉ A ∧ q.2 ∉ A := by
  let U' := Q.filter fun q => q.1 ∈ A
  let V' := Q.filter fun q => q.2 ∈ A
  have hu : (U' ∪ V').card ≤ 2*b*d := by
    have hl := touch_fee Q Prod.fst A ha.left
    have hr := touch_fee Q Prod.snd A ha.right
    rw [two_mul,add_mul]
    exact (card_union_le _ _).trans (Nat.add_le_add
      (hl.trans (Nat.mul_le_mul_right _ hA)) (hr.trans (Nat.mul_le_mul_right _ hA)))
  have hx : ¬T ⊆ U' ∪ V' := fun h => hh.not_ge ((card_le_card h).trans hu)
  obtain ⟨q,hq,hn⟩ := not_subset.mp hx
  exact ⟨q,hq,fun h => hn (mem_union_left _ (mem_filter.mpr ⟨ht hq,h⟩)),
    fun h => hn (mem_union_right _ (mem_filter.mpr ⟨ht hq,h⟩))⟩

def extend (M : Block U V) (G : SimpleGraph W) (b : ℕ) (p : Tri W) :=
  distinct p → Available (triple M) G b (vec p)

theorem common_fee (ha : Atoms Q d)
    (hb : b+Fintype.card (vertices (triple M)) ≤ K)
    (h : ∀ x ∈ S, ∀ q ∈ Q, R x q → Available M G K ![x,q.1,q.2])
    (p : Tri W) (hp : p ∈ fails S (extend M G b)) :
    (Q.filter (right R p)).card ≤ 2*b*d := by
  by_contra! hh
  obtain ⟨hv,hn⟩ := mem_filter.mp hp
  apply hn
  intro hd
  apply common_pair hb (vec_inj hd)
  intro A hA _
  obtain ⟨q,hq,hx,hy⟩ := ha.fresh A hA (filter_subset _ _) hh
  obtain ⟨hq',h₁,h₂,h₃⟩ := mem_filter.mp hq
  refine ⟨fun a => if a then q.2 else q.1,?_,?_⟩
  · rintro (_|_) <;> assumption
  · intro i
    apply h _ (vec_in _ hv i) q hq'
    fin_cases i <;> assumption

omit [Fintype U] [Fintype V] in
theorem all_good {Z : Finset W} (h : ∀ p ∈ full Z, extend M G b p)
    (t : Fin 3 → W) (ht : Function.Injective t) (hm : ∀ i, t i ∈ Z) :
    Available (triple M) G b t := by
  let p := (t 0,t 1,t 2)
  have he : vec p = t := by funext i;fin_cases i <;> rfl
  rw [← he]
  exact h p ((in_full _).mpr ⟨hm _,hm _,hm _⟩)
    ⟨ht.ne (by decide),ht.ne (by decide),ht.ne (by decide)⟩

end Turaudit.Pairs
