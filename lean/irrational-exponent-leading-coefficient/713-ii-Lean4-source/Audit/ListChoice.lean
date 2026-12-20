module

public import Audit.Consistency
public import Mathlib.FieldTheory.Finite.Basic

/-! The two finite combinatorial arguments behind §5.2:
a plateau of maxima and one parameter separating all candidate pairs. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Select
open Finset
open scoped Classical

theorem plateau {d : ℕ} (f : ℕ → ℕ) (h0 : f 0 ≤ d)
    (hd : 0 < f d) (hmono : ∀ i, i < d → f (i+1) ≤ f i) :
    ∃ i, i < d ∧ f i = f (i+1) := by
  by_contra! hn
  have h : ∀ i, i ≤ d → f i + i ≤ d := by
    intro i
    induction i with
    | zero => simpa
    | succ i ih =>
      intro hi
      have := ih (by omega)
      specialize hn i (by omega)
      have := hmono i (by omega)
      omega
  have := h d le_rfl
  omega

variable {E : Type*} [Field E]

def projection (t : E) (z : E × E) := z.1 + t*z.2

theorem separate (T : Finset E) (D : Finset (E × E)) (h : D.card^2 < T.card) :
    ∃ t ∈ T, Set.InjOn (projection t) D := by
  let bad := fun z : (E × E) × (E × E) => (z.2.1-z.1.1)/(z.1.2-z.2.2)
  have hb : ((D ×ˢ D).image bad).card < T.card :=
    lt_of_le_of_lt card_image_le (by rw [card_product,← sq]; exact h)
  obtain ⟨t,ht,hnt⟩ := exists_mem_notMem_of_card_lt_card hb
  refine ⟨t,ht,?_⟩
  intro x hx y hy he
  unfold projection at he
  by_cases h : x.2=y.2
  · rw [h] at he
    exact Prod.ext (add_right_cancel he) h
  · apply False.elim
    apply hnt
    refine mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,?_⟩
    change (y.1-x.1)/(x.2-y.2) = t
    rw [div_eq_iff (sub_ne_zero.mpr h)]
    linear_combination -he

theorem partners (D : Finset (E × E)) (S T : Finset E)
    (hs : S ⊆ D.image Prod.fst) (ht : D.card^2 < T.card)
    (hmap : ∀ t ∈ T, ∃ V : Finset E, D.image (projection t) ⊆ V ∧ V.card ≤ S.card)
    {a : E} (ha : a ∈ S) :
    ∃! b, (a,b) ∈ D := by
  obtain ⟨t,hT,hi⟩ := separate T D ht
  obtain ⟨V,hV,hv⟩ := hmap t hT
  have hc : (D.image Prod.fst).card = D.card := by
    apply le_antisymm card_image_le
    rw [← card_image_iff.mpr hi]
    exact (card_le_card hV).trans (hv.trans (card_le_card hs))
  obtain ⟨⟨a',b⟩,hab,he⟩ := mem_image.mp (hs ha)
  change a'=a at he
  subst a'
  refine ⟨b,hab,?_⟩
  exact fun y hy => congrArg Prod.snd ((card_image_iff.mp hc) hy hab rfl)

theorem integer_set (E : Type*) [Field E] {d p : ℕ} [CharP E p] (hp : d^4 < p) :
    ∃ T : Finset E, d^4 < T.card ∧ ∀ t ∈ T, ∃ i : ℕ, i ≤ d^4 ∧ (i:E)=t := by
  let D := range (d^4+1)
  let f := fun i : ℕ => (i:E)
  have hinj : Set.InjOn f D := by
    intro i hi j hj h
    have hi' : i < d^4+1 := mem_range.mp hi
    have hj' : j < d^4+1 := mem_range.mp hj
    change (i:E) = (j:E) at h
    rcases le_total i j with hle|hle
    · have h0 : ((j-i:ℕ):E)=0 := by rw [Nat.cast_sub hle,h,sub_self]
      have hd := (CharP.cast_eq_zero_iff E p (j-i)).mp h0
      by_contra! hne
      have := Nat.le_of_dvd (by omega : 0 < j-i) hd
      omega
    · have h0 : ((i-j:ℕ):E)=0 := by rw [Nat.cast_sub hle,h,sub_self]
      have hd := (CharP.cast_eq_zero_iff E p (i-j)).mp h0
      by_contra! hne
      have := Nat.le_of_dvd (by omega : 0 < i-j) hd
      omega
  refine ⟨D.image f,?_,?_⟩
  · rw [card_image_iff.mpr hinj,card_range];omega
  · intro t ht
    obtain ⟨i,hi,he⟩ := mem_image.mp ht
    exact ⟨i,Nat.le_of_lt_succ (mem_range.mp hi),he⟩

end Turaudit.Select
