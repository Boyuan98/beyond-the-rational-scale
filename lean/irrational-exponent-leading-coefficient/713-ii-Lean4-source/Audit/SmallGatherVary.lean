module

public import Audit.SmallGather

/-! Fix an anchor and the opposite step. Every choice in the matching fibre remains valid before the three internal collision tests. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Small
open Finset SimpleGraph Pairing Filter PowScale Real Topology
open scoped Classical
variable {W E : Type*} {S T : Finset E} {p : E → Twin W} {q Q n m : ℕ}
    {A : Option Bool → W} {v : W} {b : Bool} {s : W × W} {ρ : ℝ}
variable {L : Finset (Single W)} {U : Finset (Twin W)} {D B R H K F g : ℕ} {k : Bool}
variable {V : Finset (Twin W)} {e f : Twin W}
variable {C : Finset ((W × W) × W)} {P : Finset (W × W)} {Y : ℕ}

def tie (k : Bool) (t : Twin W) := (key t,arm id (!k) t)

theorem Active.vary (h : Active L C K) (k : Bool) :
    Vary (gather L C) id false k (tie k) K := by
  refine ⟨?_,fun _ _ _ _ he => congrArg Prod.snd he,?_,?_⟩
  · intro e he
    obtain ⟨⟨hl,hr⟩,hz,hc⟩ := gather_mem.mp he
    cases k
    · apply (h.left _ hc).trans
      apply card_le_card_of_injOn (fun t => (t,e.2))
      · intro t ht
        obtain ⟨hl',hz',hx⟩ := fibre_mem.mp ht
        have hk : key (t,e.2)=key e := Prod.ext (Prod.ext hx rfl) hz'
        exact FinCount.mem.mpr ⟨gather_mem.mpr
          ⟨⟨hl',hr⟩,hz'.trans hz,hk.symm ▸ hc⟩,Prod.ext hk rfl⟩
      · exact fun _ _ _ _ he => congrArg Prod.fst he
    · apply (h.right _ hc).trans
      apply card_le_card_of_injOn (fun t => (e.1,t))
      · intro t ht
        obtain ⟨hr',hz',hx⟩ := fibre_mem.mp ht
        have hk : key (e.1,t)=key e := Prod.ext (Prod.ext rfl hx) rfl
        exact FinCount.mem.mpr ⟨gather_mem.mpr
          ⟨⟨hl,hr'⟩,hz'.symm,hk.symm ▸ hc⟩,Prod.ext hk rfl⟩
      · exact fun _ _ _ _ he => congrArg Prod.snd he
  · intro e he f hf hx
    have hk : key e=key f := congrArg Prod.fst hx
    have hz : e.1.z=f.1.z := congrArg Prod.snd hk
    cases k
    · exact Prod.ext hz (congrArg (fun a : Root W => a.1.1) hk)
    · have hc := (gather_mem.mp he).2.1.symm.trans (hz.trans (gather_mem.mp hf).2.1)
      exact Prod.ext hc (congrArg (fun a : Root W => a.1.2) hk)
  · intro e _ f _ hx he
    have hh := congrArg Prod.snd hx
    cases k
    · exact Prod.ext he hh
    · exact Prod.ext hh he

theorem Active.separate (h : Active L C K) :
    (collide (gather L C) id (row false)).card=0 := by
  apply card_eq_zero.mpr
  apply eq_empty_of_forall_notMem
  intro e he
  obtain ⟨ht,hh⟩ := mem_filter.mp he
  exact h.distinct _ (gather_mem.mp ht).2.2 hh

end Turaudit.Small
