module

public import Audit.Fresh
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Prod

/-! Finite union bound for position choices. Events may overlap. Only the
two distinct endpoints of each binary event have to be independent. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Sample
open Finset Function
open scoped Classical

variable {I J Ω : Type*} [Fintype I] [Fintype J] [Fintype Ω]

def small (m : ℕ) (P : Ω → Prop) := m * Fintype.card {x // P x} ≤ Fintype.card Ω

theorem union [Nonempty Ω] (P : J → Ω → Prop)
    (h : ∀ j, small (Fintype.card J+1) (P j)) : ∃ x, ∀ j, ¬ P j x := by
  by_contra! hn
  let B := fun j => univ.filter (P j)
  have cover : univ ⊆ univ.biUnion B := fun x _ => by
    obtain ⟨j,hj⟩ := hn x
    exact mem_biUnion.mpr ⟨j,mem_univ _,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
  have h1 : (Fintype.card J+1)*Fintype.card Ω ≤ Fintype.card J*Fintype.card Ω := by
    calc
      _ ≤ (Fintype.card J+1)*∑ j, (B j).card :=
        Nat.mul_le_mul_left _ ((by rw [← card_univ];exact card_le_card cover : Fintype.card Ω ≤
          (univ.biUnion B).card).trans card_biUnion_le)
      _ = ∑ j, (Fintype.card J+1)*(B j).card := mul_sum _ _ _
      _ ≤ ∑ _j : J, Fintype.card Ω := by
        refine sum_le_sum (fun j _ => ?_)
        simpa only [small,Fintype.card_subtype,B] using h j
      _ = _ := by simp
  rw [add_mul,one_mul] at h1
  exact (not_le_of_gt (Nat.lt_add_of_pos_right Fintype.card_pos)) h1

variable {X : I → Type*} [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)] {m : ℕ}

theorem unary (i : I) (P : X i → Prop) (h : small m P) :
    small m (fun f : ∀ k, X k => P (f i)) := by
  let S := {f : ∀ k, X k // P (f i)}
  let e : S × X i → (∀ k, X k) × {x // P x} :=
    fun z => (update z.1.val i z.2,⟨z.1.val i,z.1.property⟩)
  have hi : Injective e := by
    rintro ⟨f,a⟩ ⟨g,b⟩ he
    have h1 : update f.val i a = update g.val i b := congrArg Prod.fst he
    have h2 : f.val i = g.val i := congrArg (fun z => z.2.val) he
    refine Prod.ext (Subtype.ext ?_) ?_
    · funext k
      by_cases hk : k=i
      · subst k; exact h2
      simpa [hk] using congrFun h1 k
    · simpa using congrFun h1 i
  have hc := Fintype.card_le_of_injective e hi
  rw [Fintype.card_prod,Fintype.card_prod] at hc
  unfold small at h ⊢
  apply le_of_mul_le_mul_right _ (Fintype.card_pos (α:=X i))
  rw [mul_assoc]
  apply (Nat.mul_le_mul_left m hc).trans
  rw [mul_left_comm]
  exact Nat.mul_le_mul_left _ h

theorem binary (i j : I) (hne : i ≠ j) (P : X i × X j → Prop) (h : small m P) :
    small m (fun f : ∀ k, X k => P (f i,f j)) := by
  let S := {f : ∀ k, X k // P (f i,f j)}
  let e : S × (X i × X j) → (∀ k, X k) × {x // P x} :=
    fun z => (update (update z.1.val i z.2.1) j z.2.2,
      ⟨(z.1.val i,z.1.val j),z.1.property⟩)
  have hi : Injective e := by
    rintro ⟨f,a,b⟩ ⟨g,c,d⟩ he
    have h1 : update (update f.val i a) j b =
        update (update g.val i c) j d := congrArg Prod.fst he
    have h2 : (f.val i,f.val j) = (g.val i,g.val j) := congrArg (fun z => z.2.val) he
    refine Prod.ext (Subtype.ext ?_) (Prod.ext ?_ ?_)
    · funext k
      by_cases hk : k=i
      · subst k; exact congrArg Prod.fst h2
      by_cases hk' : k=j
      · subst k; exact congrArg Prod.snd h2
      simpa [hk,hk'] using congrFun h1 k
    · simpa [hne] using congrFun h1 i
    · simpa using congrFun h1 j
  have hc := Fintype.card_le_of_injective e hi
  rw [Fintype.card_prod,Fintype.card_prod (α := (∀ k, X k))] at hc
  unfold small at h ⊢
  apply le_of_mul_le_mul_right _ (Fintype.card_pos (α:=X i × X j))
  rw [mul_assoc]
  apply (Nat.mul_le_mul_left m hc).trans
  rw [mul_left_comm]
  exact Nat.mul_le_mul_left _ h

theorem simultaneous (P : ∀ i, X i → Prop) (a b : J → I) (ne : ∀ j, a j ≠ b j)
    (Q : ∀ j, X (a j) × X (b j) → Prop)
    (hp : ∀ i, small (Fintype.card (I ⊕ J)+1) (P i))
    (hq : ∀ j, small (Fintype.card (I ⊕ J)+1) (Q j)) :
    ∃ f : ∀ i, X i, (∀ i, ¬ P i (f i)) ∧ ∀ j, ¬ Q j (f (a j),f (b j)) := by
  let bad : (I ⊕ J) → (∀ i, X i) → Prop :=
    Sum.elim (fun i f => P i (f i)) (fun j f => Q j (f (a j),f (b j)))
  have all : ∀ j, small (Fintype.card (I ⊕ J)+1) (bad j) := by
    rintro (i|j)
    · exact unary i (P i) (hp i)
    · exact binary _ _ (ne j) (Q j) (hq j)
  obtain ⟨f,hf⟩ := union bad all
  exact ⟨f,fun i => hf (.inl i),fun j => hf (.inr j)⟩

end Turaudit.Sample
