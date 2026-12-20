module

public import Audit.FibreBox

/-! A minimal set of varying coordinates replaces a choice of irreducible curve. Pinning even one further active coordinate gives a finite set. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Fibre
open Finset Freedom OrbitRows Slice
open scoped Classical
variable {k : ℕ} {K : Type} {P : (Fin k → K) → Prop}
    {J : Finset (Fin k)} {c : Fin k → K}

def Active (P : (Fin k → K) → Prop) (J : Finset (Fin k)) (c : Fin k → K) :=
  {x | Box P J c x}.Infinite ∧ ∀ j∈J, ∀ z : K,
    {x | Box P J c x ∧ x j=z}.Finite

theorem minimal (L : Finset (Fin k)) (c : Fin k → K) (h : {x | Box P L c x}.Infinite) :
    ∃ (J : Finset (Fin k)) (a : Fin k → K), J.card≤L.card ∧ 0<J.card ∧ Active P J a := by
  let Q (n : ℕ) := ∃ (J : Finset (Fin k)) (a : Fin k → K),
    J.card=n ∧ {x | Box P J a x}.Infinite
  have hq : ∃ n, Q n := ⟨_,L,c,rfl,h⟩
  obtain ⟨J,a,he,hi⟩ := Nat.find_spec hq
  refine ⟨J,a,he.le.trans (Nat.find_min' hq ⟨_,c,rfl,h⟩),?_,hi,?_⟩
  · by_contra! hn
    rw [Nat.le_zero,card_eq_zero] at hn
    subst J
    apply hi
    apply (Set.finite_singleton a).subset
    exact fun x hx => funext fun j => hx.2 j (notMem_empty _)
  intro j hj z
  by_contra hh
  let d := Function.update a j z
  have ht : {x | Box P (J.erase j) d x}.Infinite := by
    apply Set.Infinite.mono _ hh
    rintro x ⟨⟨hx,hg⟩,hz⟩
    refine ⟨hx,?_⟩
    intro i hi
    by_cases he : i=j
    · subst i
      simpa [d] using hz
    simp only [d,Function.update_of_ne he]
    exact hg i fun hu => hi (mem_erase.mpr ⟨he,hu⟩)
  exact (card_erase_lt_of_mem hj).not_ge (he.le.trans (Nat.find_min' hq ⟨_,_,rfl,ht⟩))

def Clash (J : Finset (Fin k)) (x y : Fin k → K) := ∃ j∈J, x j=y j

theorem Active.excluded (h : Active P J c) (t : Finset (Fin k → K)) :
    {x | Box P J c x ∧ ∃ v∈t, Clash J x v}.Finite := by
  apply (t.finite_toSet.biUnion (fun v _ =>
    J.finite_toSet.biUnion (fun j hj => h.2 j hj (v j)))).subset
  rintro x ⟨hx,v,hv,j,hj,he⟩
  exact Set.mem_iUnion₂.mpr ⟨v,hv,Set.mem_iUnion₂.mpr ⟨j,hj,hx,he⟩⟩

end Turaudit.Fibre
