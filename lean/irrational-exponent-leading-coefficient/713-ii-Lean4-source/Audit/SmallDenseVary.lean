module

public import Audit.SmallLinks

/-! Inside a pruned intersection, fix the entire second edge and one endpoint of the first. Both choices of the varying arm have the same lower bound. -/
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

def pin (b k : Bool) (p : Twin W × Twin W) : ((W × W) × W) × Twin W :=
  if k then (anchor b p.2,p.1) else (anchor b p.1,p.2)

theorem many_pin (hm : Many U (anchor b) H) (k : Bool) :
    Many (doubles U) (pin b k) H := by
  rintro ⟨e,f⟩ ht
  obtain ⟨⟨he,hf⟩,hp⟩ := FinCount.twins_mem.mp ht
  cases k
  · apply (hm e he).trans
    apply card_le_card_of_injOn (fun t => (t,f))
    · intro t ht
      obtain ⟨ht,ha⟩ := FinCount.mem.mp ht
      have hh := (congrArg Prod.fst ha : pole t=pole e)
      exact FinCount.mem.mpr ⟨FinCount.twins_mem.mpr ⟨⟨ht,hf⟩,hh.trans hp⟩,
        Prod.ext ha rfl⟩
    · exact fun _ _ _ _ he => congrArg Prod.fst he
  · apply (hm f hf).trans
    apply card_le_card_of_injOn (fun t => (e,t))
    · intro t ht
      obtain ⟨ht,ha⟩ := FinCount.mem.mp ht
      have hh := (congrArg Prod.fst ha : pole t=pole f)
      exact FinCount.mem.mpr ⟨FinCount.twins_mem.mpr ⟨⟨he,ht⟩,hp.trans hh.symm⟩,
        Prod.ext ha rfl⟩
    · exact fun _ _ _ _ he => congrArg Prod.snd he

theorem joint_eq (h : anchor b e=anchor b f) : joint b e.1=joint b f.1 :=
  Prod.ext (congrArg (fun t => t.1.1) h) (congrArg (fun t : (W × W) × W => t.2) h)

theorem Links.vary (h : Links L U) (sh : Shape L D)
    (hm : Many U (anchor b) H) (k : Bool) :
    Vary (doubles U) pick b k (pin b k) H := by
  refine ⟨many_pin hm k,?_,?_,?_⟩
  · intro t _ u _ he
    cases k
    · exact congrArg (fun z => z.2.1) he
    · exact congrArg (fun z => z.2.1) he
  · intro t _ u _ he
    cases k
    · exact joint_eq (e:=t.1) (f:=u.1) (congrArg Prod.fst he)
    · exact joint_eq (e:=t.2) (f:=u.2) (congrArg Prod.fst he)
  · intro t ht u hu he hv
    obtain ⟨⟨h₀,h₁⟩,_⟩ := FinCount.twins_mem.mp ht
    obtain ⟨⟨h₂,h₃⟩,_⟩ := FinCount.twins_mem.mp hu
    have hx := congrArg (fun z => z.1.1) he
    have hy := congrArg Prod.snd he
    have hr := congrArg Low.Step.r hv
    cases k
    · exact Prod.ext (h.eq sh h₀ h₂ hx hr) hy
    · exact Prod.ext hy (h.eq sh h₁ h₃ hx hr)

end Turaudit.Small
