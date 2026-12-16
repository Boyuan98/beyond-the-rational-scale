module

public import Audit.StepPaint

/-! Read a cyclic sequence of paired steps. Injectivity is proved for
all cross-line positions before deleting the missing one. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Pairing
open Finset
open scoped Classical
variable {X I : Type*} {n : ℕ} (E : Fin (n+1) → Edge X I)

def pts : R0.Pt n → X
  | .row b i => (E i).row (R0.side i) b
  | .z i => (E i).z

def wits (a : Bool × Fin (n+1)) : I := (E a.2).wit a.1
def omitted (n : ℕ) : Bool × Fin (n+1) := (false,Fin.last n)

def lns : R0.Ln n → I
  | .base a => bases (E 0) a
  | .cross j => wits E j.val

variable {E} {S : Finset (Edge X I)} {C : Paint X I}

theorem separate_z (hc : ∀ e ∈ S, Painted C e) (h : Trip S E)
    (b : Bool) (i j : Fin (n+1)) : pts E (.row b i) ≠ pts E (.z j) := by
  intro he
  have hx := congrArg C.row he
  rw [pts,pts,(hc _ (h.inside i)).rr,(hc _ (h.inside j)).zr] at hx
  cases hx

theorem pts_inj (hc : ∀ e ∈ S, Painted C e) (h : Trip S E) :
    Function.Injective (pts E) := by
  rintro (⟨b,i⟩|i) (⟨a,j⟩|j) he
  · change (E i).row (R0.side i) b = (E j).row (R0.side j) a at he
    have hij : i=j := by
      by_contra hn
      apply disjoint_left.mp (h.tags i j hn) (row_mem (E i) _ b)
      rw [he]
      exact row_mem _ _ _
    subst j
    rw [(hc _ (h.inside i)).pair _ he]
  · exact False.elim (separate_z hc h b i j he)
  · exact False.elim (separate_z hc h a j i he.symm)
  · change (E i).z=(E j).z at he
    by_cases hij : i=j
    · rw [hij]
    exfalso
    apply disjoint_left.mp (h.labels i j hij) (z_mem (E i))
    rw [he]
    exact z_mem _

theorem wits_inj (hc : ∀ e ∈ S, Painted C e) (h : Trip S E) :
    Function.Injective (wits E) := by
  rintro ⟨a,i⟩ ⟨b,j⟩ he
  change (E i).wit a = (E j).wit b at he
  have hij : i=j := by
    by_contra hn
    apply disjoint_left.mp (h.labels i j hn) (wit_mem (E i) a)
    rw [he]
    exact wit_mem _ _
  subst j
  rw [(hc _ (h.inside i)).wit he]

theorem separate_wit (hc : ∀ e ∈ S, Painted C e) (h : Trip S E)
    (b : Option Bool) (a : Bool × Fin (n+1)) : bases (E 0) b ≠ wits E a := by
  intro he
  apply other b
  exact (hc _ (h.inside 0)).br b |>.symm.trans
    ((congrArg C.col he).trans ((hc _ (h.inside a.2)).wr a.1))

theorem lns_inj (hc : ∀ e ∈ S, Painted C e) (h : Trip S E) :
    Function.Injective (lns E) := by
  rintro (a|j) (b|k) he
  · have h₀ := hc _ (h.inside 0)
    have hb := which_inj ((h₀.br a).symm.trans ((congrArg C.col he).trans (h₀.br b)))
    rw [hb]
  · exact False.elim (separate_wit hc h _ _ he)
  · exact False.elim (separate_wit hc h _ _ he.symm)
  · rw [Subtype.ext (wits_inj hc h he)]

theorem omitted_free (hc : ∀ e ∈ S, Painted C e) (h : Trip S E)
    (j : R0.Ln n) : lns E j ≠ wits E (omitted n) := by
  cases j with
  | base b => exact separate_wit hc h _ _
  | cross a =>
    intro he
    have ho := wits_inj hc h he
    have hp := a.property
    rw [ho] at hp
    simp [omitted] at hp

end Turaudit.Pairing
