module

public import Audit.CertIncidence

/-! Reserve two distinct neighbours per requested line in the actual host, avoiding every separately requested point. The assignment is jointly injective, including across different line roots. -/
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
variable {P L : Type} [Fintype P] [Fintype L]
variable {x : P → Pt r} {j : L → Ln r}

def layout (x : P → Pt r) (g : L × Bool → Pt r) : P ⊕ L × Bool → Pt r := Sum.elim x g

theorem allocate (hc : Enough m N b) (hp : Fintype.card P≤b) (hl : Fintype.card L≤b+2)
    (hi : Function.Injective x) (j : L → Ln r) :
    ∃ g : L × Bool → Pt r, Function.Injective (layout x g) ∧
      ∀ i, G.Adj (g i).val (j i.1).val := by
  let H (i : L × Bool) (y : Pt r) := G.Adj y.val (j i.1).val ∧ ∀ a, y≠x a
  let f := fun i : L × Bool => (Classical.choice (neighbours hc (j i.1))).x i.2
  obtain ⟨g,_,hg,hinj⟩ := extend_inj (fun _ => False) H f (by intro i h;exact False.elim h) (by
    intro i _ g
    let X := used (fun a => (x a).val)
    let Y := used (fun a => (g a).val)
    have hx : X.card≤Fintype.card P := few _
    have hy : Y.card≤Fintype.card (L × Bool) := few _
    rw [Fintype.card_prod,Fintype.card_bool] at hy
    have hv := card_union_le X Y
    obtain ⟨v,hv,he⟩ := hc.pick (r.stock.many _ (j i.1).property) (F:=X ∪ Y) (by omega)
    obtain ⟨hm,ha⟩ := LeafSupply.near_iff.mp hv
    obtain ⟨h₁,h₂⟩ := not_or.mp (mt mem_union.mpr he)
    exact ⟨⟨v,hm⟩,⟨ha.symm,fun a e => absent h₁ a (congrArg Subtype.val e)⟩,
      fun a e => absent h₂ a (congrArg Subtype.val e)⟩)
  have hv := fun a => hg a (by trivial)
  refine ⟨g,?_,fun a => (hv a).1⟩
  rintro (i|i) (k|k) he
  · exact congrArg Sum.inl (hi he)
  · exact ((hv k).2 i he.symm).elim
  · exact ((hv i).2 k he).elim
  · exact congrArg Sum.inr (hinj he)

def up (P L : Type) : P ⊕ L × Bool → Option L
  | .inl _ => none
  | .inr a => some a.1

variable {g : L × Bool → Pt r}

def batch (h₁ : Function.Injective (layout x g)) (h₂ : Function.Injective j)
    (h₃ : ∀ i, G.Adj (g i).val (j i.1).val) : Stars r (P ⊕ L × Bool) L where
  x := layout x g
  j := j
  px := h₁
  lj := h₂
  parent := up P L
  hit i := ⟨.inr (i,false),rfl⟩
  adj := by
    rintro (i|i) l he
    · cases he
    have hh : i.1=l := Option.some.inj he
    subst l
    exact h₃ i

def children (h₁ : Function.Injective (layout x g))
    (h₃ : ∀ i, G.Adj (g i).val (j i.1).val) (l : L) : PairAt r (j l) where
  x a := g (l,a)
  inj := by
    intro a b he
    have hs : (Sum.inr (l,a) : P ⊕ L × Bool) = .inr (l,b) := h₁ he
    exact congrArg Prod.snd (Sum.inr.inj hs)
  adj a := h₃ (l,a)

end Turaudit.Certificate
