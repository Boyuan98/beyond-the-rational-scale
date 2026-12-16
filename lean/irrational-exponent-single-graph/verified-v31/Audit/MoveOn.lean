module

public import Audit.ColouredPool
public import Audit.Reduction

/-! Derive all four fibre bounds of the elementary pairing argument
from codegrees of actual point pairs and of the witness with a base. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Low
open Finset Pairing SimpleGraph FinCount
open scoped Classical
variable {W : Type*} [Fintype W] (G : SimpleGraph W) (k : ℕ)

def cn (x y : W) := (G.commonNeighbors x y).toFinset

theorem cn_count (x y : W) : (cn G x y).card = cod G x y := by
  rw [cn,Set.toFinset_card]
  rfl

theorem cn_mem {x y z : W} : z ∈ cn G x y ↔ G.Adj x z ∧ G.Adj y z := by
  rw [cn,Set.mem_toFinset,G.mem_commonNeighbors]

def few (x y : W) := if cod G x y ≤ k then cn G x y else ∅

theorem few_size (x y : W) : (few G k x y).card ≤ k := by
  unfold few
  split
  · rwa [cn_count]
  · simp

theorem few_mem {x y z : W} :
    z ∈ few G k x y ↔ G.Adj x z ∧ G.Adj y z ∧ cod G x y ≤ k := by
  unfold few
  split <;> simp_all [cn_mem]

structure Selects (P Q : W → W → Finset W) (A : Frame W) (e : Move W) : Prop where
  bases : ∀ a, point e a ∈ Q e.w (A a)
  pair : ∀ a b, a≠b → e.w ∈ P (point e a) (point e b)

abbrev On := Selects (few G k) (few G k)

variable {G k} {A : Frame W} {T : Finset (Move W)}

omit [Fintype W] in
theorem move_eq {e f : Move W} {a b c : Option Bool} (hw : e.w=f.w)
    (ha : point e a=point f a) (hb : point e b=point f b) (hc : point e c=point f c)
    (hall : ∀ j, j=a ∨ j=b ∨ j=c) : e=f := by
  have h : ∀ j, point e j=point f j := by
    intro j
    rcases hall j with rfl|rfl|rfl <;> assumption
  have hr : e.r=f.r := funext fun j => h (some j)
  have hz : e.z=f.z := h none
  cases e
  cases f
  congr

variable {P Q : W → W → Finset W} {j : ℕ}
    (hp : ∀ x y, (P x y).card ≤ j) (hq : ∀ x y, (Q x y).card ≤ k)
include hp hq
omit [Fintype W] in
theorem pair_card (ht : ∀ e ∈ T, Selects P Q A e)
    (a b c : Option Bool) (hab : a≠b) (hall : ∀ j, j=a ∨ j=b ∨ j=c)
    (x y : W) {S : Finset (Move W)}
    (hs : ∀ e ∈ S, e ∈ T ∧ point e a=x ∧ point e b=y) : S.card ≤ j*k := by
  apply le_trans _ (Nat.mul_le_mul_right _ (hp x y))
  apply upper (f:=Step.w)
  · intro e he
    obtain ⟨h,hx,hy⟩ := hs _ he
    rw [← hx,← hy]
    exact (ht e h).pair _ _ hab
  intro i _
  apply le_trans _ (hq i (A c))
  apply card_le_card_of_injOn (fun e => point e c)
  · intro e he
    obtain ⟨h,hi⟩ := mem.mp he
    rw [← hi]
    exact (ht e (hs _ h).1).bases _
  · intro e he f hf hu
    obtain ⟨h,hi⟩ := mem.mp he
    obtain ⟨h',hi'⟩ := mem.mp hf
    obtain ⟨_,hx,hy⟩ := hs e h
    obtain ⟨_,hx',hy'⟩ := hs f h'
    exact move_eq (hi.trans hi'.symm) (hx.trans hx'.symm) (hy.trans hy'.symm) hu hall

omit hp [Fintype W] in
theorem witness_card (ht : ∀ e ∈ T, Selects P Q A e)
    (a b c : Option Bool) (hall : ∀ j, j=a ∨ j=b ∨ j=c)
    (x i : W) {S : Finset (Move W)}
    (hs : ∀ e ∈ S, e ∈ T ∧ point e a=x ∧ e.w=i) : S.card ≤ k^2 := by
  rw [sq]
  apply le_trans _ (Nat.mul_le_mul (hq i (A b)) (hq i (A c)))
  rw [← card_product]
  apply card_le_card_of_injOn (fun e => (point e b,point e c))
  · intro e he
    obtain ⟨h,_,hi⟩ := hs _ he
    rw [← hi]
    exact mem_product.mpr ⟨(ht _ h).bases _,(ht _ h).bases _⟩
  · intro e he f hf hu
    obtain ⟨_,hx,hi⟩ := hs e he
    obtain ⟨_,hx',hi'⟩ := hs f hf
    exact move_eq (hi.trans hi'.symm) (hx.trans hx'.symm)
      (Prod.mk.inj hu).1 (Prod.mk.inj hu).2 hall

omit [Fintype W] in
theorem on_thin (hle : j ≤ k) (ht : ∀ e ∈ T, Selects P Q A e) : Thin T (j*k) (k^2) := by
  have hlim : j*k ≤ k^2 := by rw [sq];exact Nat.mul_le_mul_right _ hle
  refine ⟨hlim,?_,?_,?_,?_⟩
  · intro b x z
    apply pair_card hp hq ht (some b) none (some (!b)) (by simp)
      (by rintro (_|(_|_)) <;> cases b <;> simp) x z
    exact fun _ he => mem_filter.mp he
  · intro b x y
    apply le_trans _ hlim
    apply pair_card hp hq ht (some b) (some (!b)) none (by cases b <;> simp)
      (by rintro (_|(_|_)) <;> cases b <;> simp) x y
    exact fun _ he => mem_filter.mp he
  · intro b x i
    apply witness_card hq ht (some b) (some (!b)) none
      (by rintro (_|(_|_)) <;> cases b <;> simp) x i
    exact fun _ he => mem_filter.mp he
  · intro z i
    apply witness_card hq ht none (some false) (some true)
      (by rintro (_|(_|_)) <;> simp) z i
    exact fun _ he => mem_filter.mp he

omit hp hq in
theorem on_sparse (ht : ∀ e ∈ T, On G k A e) : Sparse T (k^2) := by
  have hs := on_thin (few_size G k) (few_size G k) le_rfl ht
  rw [← sq] at hs
  exact hs

end Turaudit.Low
