module

public import Audit.SmallFixed

/-! Fixed-base contradiction derived with no frequency or regularization hypotheses. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Small
open Finset SimpleGraph Pairing Filter PowScale Real Topology
open scoped Classical
variable {X : ℕ → Type*} [∀ i, Fintype (X i)] {b : Base}
    {L : ∀ i, Finset (Single (X i))} {D R g m : ℕ → ℕ} {r t : ℝ}
    {S P : Slot → ℕ → ℕ} {h d : Slot → ℝ} {τ : Slot → Slot}
variable {c : ∀ i, Class (X i)}

theorem Fixed.resolve (f : Fixed b L D R g m r t)
    (hc : ∀ i, Levels (L i) (c i))
    (hh : ∀ a, Rate b (fun i => (c i).2.1 a) (h a))
    (hd : ∀ a, Rate b (fun i => (c i).2.2 a) (d a)) : False := by
  apply Frequencies.impossible (b:=b) (L:=fun i => (c i).1) (D:=D) (R:=R) (g:=g) (m:=m)
    (r:=r) (t:=t) (S:=fun a i => (c i).2.1 a) (P:=fun a i => (c i).2.2 a) (h:=h) (d:=d)
  have h₂ := (fixedUpper b 2).mul f.count.hi
  refine ⟨?_,?_,Levels.rate hc f.count,f.choices,f.rows,f.slow,fun a => (hh a).hi,
    fun a => (hd a).hi,?_,?_,fun a => f.hits hc a (hd a).hi,f.large,f.pos,f.cut⟩
  · filter_upwards [f.physical] with i hi
    exact ⟨hi.1.sub (hc i).inside,hi.2.1.sub (hc i).inside,hi.2.2⟩
  · filter_upwards [f.sizes] with i hi
    intro a
    exact ⟨(card_le_card (loc_mono _ (hc i).inside)).trans (hi a),
      ((hc i).one a).cap,((hc i).two a).cap⟩
  · exact fun a => h₂.div (Eventually.of_forall fun i => ((hc i).one a).size) (hh a).lo (by linarith)
  · exact fun a => h₂.div (Eventually.of_forall fun i => ((hc i).two a).size) (hd a).lo (by linarith)

theorem Fixed.impossible (f : Fixed b L D R g m r t) : False := by
  choose c hc using fun i => classify (L i)
  obtain ⟨φ,hφ,h,d,hh,hd⟩ := Levels.extract hc f.count
  exact (f.subseq hφ).resolve (c:=fun i => c (φ i)) (fun i => hc (φ i)) hh hd

end Turaudit.Small
