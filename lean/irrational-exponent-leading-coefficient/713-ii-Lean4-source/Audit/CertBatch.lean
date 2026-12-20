module

public import Audit.SuitableBatch

/-! Compile the prescribed field facts together with the changes from the fixed representatives of both sorts to the normalized ones. A bad orientation is discarded only after the whole batch has been read. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Certificate
open Finset Compare Symbols ForestFill Vectors Matrix
open scoped Classical
open SimpleGraph Boards LeafSupply Catalog
variable {W : Type} [Fintype W] {G : SimpleGraph W} {q K : ℕ} {s : UnitScale} {T : Tables s G q}
    {N h : ℝ} {a : W} {C : Set Model} {m n : ℕ}
    {p : Routing.Plan (Routing.comp T K N) N} {V : Finset (↥p.W)}
variable {r : Region C m p h V}
variable {b : ℕ}
open Suitable

def col (r : Region C m p h V) (hc : Enough m N b) := normVec ∘ point r hc
def row (r : Region C m p h V) (hc : Enough m N b) := normVec ∘ lineVec r hc

def NormCheck (r : Region C m p h V) (v : Vec (Fld r)) (w : World (↥p.W)) :=
  ∀ y, Rel (via (val r.D w) v) y → y≠0 → Rel (via (val r.D w) (normVec v)) y

theorem normCheck {v : Vec (Fld r)} (h : v≠0) :
    Cost p.f 21441 (NormCheck r v) :=
  move_cost r.D (normal_rel h) (normalized h).ne

theorem batch_view (hc : Enough m N b)
    (S : Finset (Pt r)) (T' : Finset (Ln r)) (F : Finset (Symbols.Fact (Fld r)))
    (hs : S.card≤b) (ht : T'.card≤b) (hf : F.card≤b) :
    ∃ M : Model, Oriented C M ∧
      ∃ a : Assignment (Fld r) M, Fulfills a (col r hc) (row r hc) S T' F := by
  have h₁ := Cost.group (s:=S) (A:=fun i => NormCheck r (point r hc i))
    (fun i _ => normCheck (point_ne hc i))
  have h₂ := Cost.group (s:=T') (A:=fun i => NormCheck r (lineVec r hc i))
    (fun i _ => normCheck (line_ne hc i))
  obtain ⟨w,ho,⟨hF,hp,hl⟩,v,hv,he⟩ := joint (r:=r) hc
    (P:=↥S) (L:=↥T') (x:=Subtype.val) (j:=Subtype.val)
    (by rw [Fintype.card_coe];exact hs) (by rw [Fintype.card_coe];omega)
    Subtype.val_injective Subtype.val_injective ((facts r.D F).both (h₁.both h₂))
    (by omega)
  refine ⟨w.M,ho,⟨val r.D w,v.frame⟩,?_,?_,hF⟩
  · intro i hi
    exact ⟨v.pt ⟨i,hi⟩,hp i hi _ (hv ⟨i,hi⟩) (v.points.1 _)⟩
  intro i hi
  exact ⟨v.ln ⟨i,hi⟩,hl i hi _ (he ⟨i,hi⟩) (v.lines.1 _)⟩

theorem orientation (r : Region C m p h V) (hc : Enough m N (2*b)) :
    Compatible C b (col r hc) (row r hc) ∨ Compatible C b (row r hc) (col r hc) := by
  apply orient
  intro S T' F hs ht hf
  obtain ⟨M,ho,a,ha⟩ := batch_view hc S T' F hs ht hf
  rcases ho with hh|⟨M',hm,rfl⟩
  · exact .inl ⟨M,hh,a,ha⟩
  exact .inr ⟨M',hm,undo a,Suitable.dual ha⟩

end Turaudit.Certificate
