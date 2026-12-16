module

public import Audit.DartLoop
public import Audit.R0

/-! Rotate by exactly one step if necessary. This matters because the
two terminal positions of the missing transversal have a prescribed order. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Darts
open Finset R0
open scoped Classical
variable {U E L M : Type*} {n : ℕ} (D : Table U E L M) (S : Finset E)

theorem after_step (i : Fin (n+1)) :
    i.val+1=(after i).val ∨ (i.val+1=n+1 ∧ (after i).val=0) := by
  unfold after
  split
  · exact .inl rfl
  · exact .inr ⟨by omega,rfl⟩

theorem after_inj : Function.Injective (after (n:=n)) := by
  intro i j hij
  have hi := after_step i
  have hj := after_step j
  rw [hij] at hi
  exact Fin.ext (by omega)

theorem opposite (hn : Legal n) (i : Fin (n+1)) : (!side i) = side (after i) := by
  have h := alt hn i
  cases hi : side i <;> cases hj : side (after i) <;> simp_all

structure Chain (e : Fin (n+1) → E) (b : Fin (n+1) → Bool) : Prop where
  inside : ∀ i, e i ∈ S
  flip : ∀ i, (!b i)=b (after i)
  follow : ∀ i, D.loc (!b i) (e i)=D.loc (b (after i)) (e (after i))
  labels : ∀ i j, i≠j → Disjoint (D.lab (e i)) (D.lab (e j))
  tags : ∀ i j, i≠j → Disjoint (D.tag (D.loc (b i) (e i))) (D.tag (D.loc (b j) (e j)))

variable {D S}

theorem Chain.rotate {e : Fin (n+1) → E} {b : Fin (n+1) → Bool}
    (h : Chain D S e b) : Chain D S (e ∘ after) (b ∘ after) :=
  ⟨fun _ => h.inside _,fun _ => h.flip _,fun _ => h.follow _,
    fun _ _ hij => h.labels _ _ (after_inj.ne hij),fun _ _ hij => h.tags _ _ (after_inj.ne hij)⟩

theorem Chain.start {e : Fin (n+1) → E} {b : Fin (n+1) → Bool}
    (h : Chain D S e b) (hn : Legal n) (h₀ : b 0=false) : b=side := by
  funext i
  induction i using Fin.induction with
  | zero => exact h₀
  | succ i ih =>
    have hh : (!b i.castSucc)=b i.succ := by rw [h.flip,after_succ]
    rw [← hh,ih,opposite hn,after_succ]

theorem start_left (hn : Legal n) (h : Loop D S (n+1)) :
    ∃ e : Fin (n+1) → E, Chain D S e side := by
  obtain ⟨e,b,he,hf,hl,ht⟩ := h
  have hc : Chain D S e b := ⟨he,fun i => (hf i _ (after_step i)).1,
    fun i => (hf i _ (after_step i)).2,hl,ht⟩
  cases h₀ : b 0 with
  | false => exact ⟨e,(hc.start hn h₀) ▸ hc⟩
  | true =>
    have hf₀ : (b ∘ after) 0 = false := by rw [Function.comp_apply,← hc.flip,h₀];rfl
    have hr := hc.rotate
    exact ⟨e ∘ after,(hr.start hn hf₀) ▸ hr⟩

theorem constant_along {A : Type*} (f : Fin (n+1) → A)
    (hf : ∀ i, f i = f (after i)) : ∀ i, f i=f 0 := by
  intro i
  induction i using Fin.induction with
  | zero => rfl
  | succ i ih =>
    rw [← after_succ,← hf,ih]

end Turaudit.Darts
