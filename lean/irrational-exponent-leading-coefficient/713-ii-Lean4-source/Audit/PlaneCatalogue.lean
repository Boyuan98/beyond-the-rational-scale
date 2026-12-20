module

public import Audit.PlaneLines
public import Audit.PlaneHomogeneous
public import Audit.CatalogExclude

/-! An abstract geometric condition on point sets determines a single class of concrete finite plane models. All line constraints are built in, not hypotheses on the graph. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.PlaneModel
open Finset Module Catalog Vectors Matrix SimpleGraph
open scoped Classical
variable {k : ℕ} (T : Tower k) (P : Finset (T.K × T.K))

def Tower.model : Model where
  K := T.K
  V := Vec T.K
  Pt := P
  Ln := T.lines
  r := reps (points P) (rows T.lines)
  dim := by simp [Vec]

theorem Tower.embeds :
    Affine.coded P T.lines ⊑ Inc.graph (PG.onLine (T.model P).r) := by
  have h : Affine.coded P T.lines ⊑ Affine.G P T.lines :=
    ⟨(SimpleGraph.Iso.map (Fintype.equivFin _) (Affine.G P T.lines)).symm.toCopy⟩
  refine h.trans ⟨Inc.incidenceCopy (I:=fun (x : ↥P) (l : ↥T.lines) => Affine.On x.val l.val)
    id id Function.injective_id Function.injective_id ?_⟩
  exact fun x l => (affine_inc x.val l.val).mpr

abbrev Condition (k : ℕ) := ∀ T : Tower k, Finset (T.K × T.K) → Prop

def classOf (Y : Condition k) : Set Model :=
  {M | ∃ (T : Tower k) (P : Finset (T.K × T.K)), Y T P ∧ M=T.model P}

theorem Tower.realises {Y : Condition k} {j q : ℕ} (hy : Y T P)
    (hl : Fintype.card T.a.L=q^period k j) (hs : T.a.t.S.card=q^(period k j-d j)-1)
    (hp : P.card=size k j q) : Affine.Realises (models (classOf Y)) k j q := by
  exact ⟨T.K,inferInstance,inferInstance,P,T.lines,
    T.card.trans (by rw [hl];rfl),hp,T.numerical hl hs,
    T.model P,⟨T,P,hy,rfl⟩,T.embeds P⟩

end Turaudit.PlaneModel
