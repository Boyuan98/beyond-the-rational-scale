module

public import Audit.TableSplit

/-! A properly coloured bipartite relation. A table cell is supported by a unique actual line; the right coordinate precedes the left coordinate in the relation. -/
@[expose] public section
set_option autoImplicit false
set_option exponentiation.threshold 50000
noncomputable section
namespace Turaudit.Boards
open SimpleGraph Finset Pairing Low FinCount
open scoped Classical
structure Latin (W : Type*) where
  left : Finset W
  edge : W → W → Prop
  ink : W → W → W
  hit : ∀ {x a}, edge x a → a ∈ left
  row : ∀ {x a b}, edge x a → edge x b → ink x a = ink x b → a=b
  col : ∀ {x y a}, edge x a → edge y a → ink x a = ink y a → x=y

def Latin.support {W : Type*} (U : Latin W) (x : W) := U.left.filter (U.edge x)

theorem Latin.mem {W : Type*} {U : Latin W} {x a : W} :
    a ∈ U.support x ↔ U.edge x a :=
  ⟨fun h => (mem_filter.mp h).2,fun he => mem_filter.mpr ⟨U.hit he,he⟩⟩

variable {W : Type*} [Fintype W] {G : SimpleGraph W} {D d q : ℕ}
variable {P : Pencil G q} {j l z : W} {i t : Fin 3}
variable {B : Fourth P}
variable {s : UnitScale} {x y a b : W} {S U : Finset W}
variable {V : Finset W} (S₀ : Split B V d) (i₀ : Bool)

def Split.rel (x a : W) := ∃ j ∈ S₀.lines i₀, P.right j=x ∧ P.left j=a

def Split.wit (x a : W) :=
  if h : S₀.rel i₀ x a then Classical.choose h else B.line

theorem Split.cell (he : S₀.rel i₀ x a) :
    S₀.wit i₀ x a ∈ S₀.lines i₀ ∧ P.right (S₀.wit i₀ x a)=x ∧
      P.left (S₀.wit i₀ x a)=a := by
  rw [Split.wit,dite_eq_left he]
  exact Classical.choose_spec he

theorem Split.whereis (hj : j ∈ S₀.lines i₀) :
    S₀.wit i₀ (P.right j) (P.left j)=j := by
  obtain ⟨hl,hx,ha⟩ := S₀.cell i₀ (x:=P.right j) (a:=P.left j) ⟨j,hj,rfl,rfl⟩
  exact P.key (B.sub (S₀.sub _ hl)) (B.sub (S₀.sub _ hj)) ha hx

def Split.table : Latin W where
  left := G.neighborFinset (P.axis 0)
  edge := S₀.rel i₀
  ink := fun x a => B.colour i₀ (S₀.wit i₀ x a)
  hit := by
    rintro x a ⟨j,hj,_,rfl⟩
    exact (G.mem_neighborFinset _ _).mpr (P.on_axis (B.sub (S₀.sub i₀ hj)) 0).symm
  row := by
    intro x a b hx hy hc
    obtain ⟨hj,hx,ha⟩ := S₀.cell i₀ hx
    obtain ⟨hl,hy,hb⟩ := S₀.cell i₀ hy
    have he := B.by_colour (S₀.sub _ hj) (S₀.sub _ hl) i₀ hc
      (i:=1) (by decide) (hx.trans hy.symm)
    exact ha.symm.trans ((congrArg P.left he).trans hb)
  col := by
    intro x y a hx hy hc
    obtain ⟨hj,hx,ha⟩ := S₀.cell i₀ hx
    obtain ⟨hl,hy,hb⟩ := S₀.cell i₀ hy
    have he := B.by_colour (S₀.sub _ hj) (S₀.sub _ hl) i₀ hc
      (i:=0) (by decide) (ha.trans hb.symm)
    exact hx.symm.trans ((congrArg P.right he).trans hy)

theorem Split.degree (hx : x ∈ V) : d ≤ ((S₀.table i₀).support x).card := by
  apply (S₀.deg i₀ x hx).trans
  apply card_le_card_of_injOn _ _ (P.inj_row ((S₀.sub i₀).trans B.sub) x)
  intro j hj
  obtain ⟨hj,he⟩ := P.row_mem.mp hj
  exact Latin.mem.mpr ⟨j,hj,he,rfl⟩

end Turaudit.Boards
