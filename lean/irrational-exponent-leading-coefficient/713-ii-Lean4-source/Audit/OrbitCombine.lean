module

public import Audit.OrbitOutput
public import Audit.Hash

/-! A single list of weights works for every field element. The arity and the cost of naming each resulting combination are fixed. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.OrbitRead
open Finset Fibre Slice OrbitRows Perturb Local
open scoped Classical
variable {k n b m c u : ℕ} {Ω : Type*} {Γ : Set (Ω → Prop)}
    {R : Type} [Field R] {K : Ω → Type} [∀ ω, Field (K ω)] {θ : ∀ ω, R → K ω}
    {A : ∀ ω, Gate k n (K ω)} {V : Finset R}

theorem packets [Fintype R] (hr : Fintype.card R<V.card^c) :
    ∃ (w : Fin c → R) (a : R → Input c → R),
      ∀ y, (∀ i, a y i∈V) ∧ combine w (a y)=y := by
  obtain ⟨w,hw⟩ := Trials.powers V hr
  choose x x' hx using hw
  refine ⟨w,fun y i => if i.2 then (x' y i.1).val else (x y i.1).val,?_⟩
  intro y
  refine ⟨?_,(hx y).symm⟩
  rintro ⟨i,h⟩
  cases h
  · exact (x y i).property
  exact (x' y i).property

theorem combination (g : Fields Γ θ) (w : Fin c → R) (a : Input c → R) :
    Witness Γ (1+c+c*2) (fun ω => θ ω (combine w a)=combine (θ ω ∘ w) (θ ω ∘ a)) := by
  let z := fun i => a (i,false)-a (i,true)
  have hh := g.sum univ fun i => w i*z i
  have hm := Witness.each fun i =>
    (g.mul (w i) (z i)).both (g.sub (a (i,false)) (a (i,true)))
  rw [card_univ,Fintype.card_fin] at hh
  rw [Fintype.card_fin] at hm
  apply (hh.both hm).map
  intro ω h
  apply Eq.trans h.1
  refine sum_congr rfl fun i _ => ?_
  rw [(h.2 i).1]
  exact congrArg (θ ω (w i)*·) (h.2 i).2

def charge (b m c u : ℕ) := 1+(Fintype.card (Input c)*(b*(price m+u)))+(1+c+c*2)

theorem named_output [NeZero k] [Fintype R] (hk : 1<k) (h : Access Γ θ A V u)
    (p : Rows b m R) (hp : accepted A θ p∈Γ)
    (w : Fin c → R) (a : Input c → R) (ha : ∀ i, a i∈rich V p) :
    Witness Γ (charge b m c u) (fun ω =>
      QE.Realized (query k n b m c) (pack (A ω) (named (θ ω) p) (θ ω ∘ w))
      (θ ω ∘ a) ((A ω).σ (θ ω (combine w a)))) := by
  have hd := Witness.each fun i => Witness.each fun r =>
    (eval_paid h.fields (p r) (a i)).both (h.hit _ (rich_iff.mp (ha i) r))
  rw [Fintype.card_fin] at hd
  apply (((old hp (by decide : 1≤1)).both hd).both (combination h.fields w a)).map
  intro ω hw
  rw [hw.2]
  apply realized hk _ _ _ _ hw.1.1
  intro i r
  have ht := (hw.1.2 i r).2
  rw [(hw.1.2 i r).1] at ht
  exact ht

end Turaudit.OrbitRead
