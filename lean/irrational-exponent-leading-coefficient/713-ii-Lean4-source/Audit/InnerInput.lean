module

public import Audit.LocalAutomorphism
public import Audit.ReadoutResult

/-! The input to §6.5 has no automorphism in it. The row tests are for one representative per sixth coordinate. One separate line can supply the common header. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Inner
open Finset Local Readout
open scoped Classical
variable {k b : ℕ} {L : Type} [Field L]
    {Ω : Type*} {Γ : Set (Ω → Prop)} {A : Ω → Lab k}
    {φ : ∀ ω, L → (A ω).L}

structure Data (L : Type) where
  h : Header L
  S : Finset L
  row : L → Entry L

def Data.table (D : Data L) (e : L ≃+* L) : Table L :=
  ⟨D.h,D.S,D.row,e⟩

def budget (k : ℕ) := 58+20*required k

def HasRow (D : Data L) (a : Lab k) (v : L → a.L) (x : L) :=
  v x∈a.t.S ∧ (D.row x).map v=a.t.row (v x)

structure Test (D : Data L) (Γ : Set (Ω → Prop))
    (A : Ω → Lab k) (φ : ∀ ω, L → (A ω).L) : Prop where
  laws : Fields Γ (K:=fun ω => (A ω).L) φ
  head : Witness Γ 1 (fun ω => D.h.map (φ ω)=(A ω).t.h)
  row : ∀ x∈D.S, Witness Γ 1 (fun ω => HasRow D (A ω) (φ ω) x)

variable {D : Data L} (g : Test D Γ A φ)

theorem Test.send (g : Test D Γ A φ) (x : D.S) :
    Tracks Γ (K:=fun ω => (A ω).L) φ (fun ω => (A ω).t.σ) 1 x.val (D.row x).next := by
  apply (g.row x x.property).map
  intro ω h
  exact ((A ω).rows.next _ h.1).symm.trans (congrArg Entry.next h.2).symm

theorem Test.extend [Fintype L] (g : Test D Γ A φ) (hc : Cons Γ (budget k))
    (hs : Fintype.card L < D.S.card^2) :
    ∃ e : L ≃+* L, ∀ x, Tracks Γ (K:=fun ω => (A ω).L) φ
      (fun ω => (A ω).t.σ) 18 x (e x) := by
  obtain ⟨e,he,_⟩ := from_subset g.laws hc (by unfold budget;omega) hs
    (fun x => (D.row x).next) g.send
  exact ⟨e,he⟩

end Turaudit.Inner
