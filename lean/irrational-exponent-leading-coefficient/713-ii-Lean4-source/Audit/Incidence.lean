module

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Copy

/-! Ordinary subgraphs of a bipartite incidence structure. -/
@[expose] public section
set_option autoImplicit false
namespace Turaudit.Inc
open SimpleGraph

variable {P L Q M : Type*}

def rel (I : P → L → Prop) : (P ⊕ L) → (P ⊕ L) → Prop
 | .inl x, .inr j => I x j
 | .inr j, .inl x => I x j
 | _, _ => False

def graph (I : P → L → Prop) : SimpleGraph (P ⊕ L) where
  Adj := rel I
  symm := ⟨by intro x y; cases x <;> cases y <;> exact id⟩
  loopless := ⟨by intro x; cases x <;> exact id⟩

def incidenceCopy {I : P → L → Prop} {J : Q → M → Prop}
    (p : P → Q) (l : L → M) (hp : Function.Injective p) (hl : Function.Injective l)
    (h : ∀ x j, I x j → J (p x) (l j)) : (graph I).Copy (graph J) where
  toHom := ⟨Sum.map p l, by
    intro x y
    cases x <;> cases y
    · exact False.elim
    · exact h _ _
    · exact h _ _
    · exact False.elim⟩
  injective' := hp.sumMap hl

/-- Each pair of distinct points has at most one common line. -/
def Linear (I : P → L → Prop) : Prop :=
  ∀ {x y j k}, x ≠ y → I x j → I y j → I x k → I y k → j = k

theorem linear_dual {I : P → L → Prop} (h : Linear I) : Linear (fun j x => I x j) := by
  intro j k x y hjk hx hx' hy hy'
  by_contra hn
  exact hjk (h hn hx hy hx' hy')

theorem rectangle {I : P → L → Prop} (h : Linear I) {a b c d : P ⊕ L}
    (hab : (graph I).Adj a b) (hbc : (graph I).Adj b c)
    (hcd : (graph I).Adj c d) (hda : (graph I).Adj d a) (hne : a ≠ c) : b = d := by
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp only [graph,rel,ne_eq,Sum.inl.injEq,Sum.inr.injEq] at *
  · exact h hne hab hbc hda hcd
  · exact linear_dual h hne hab hbc hda hcd

theorem c4_free {I : P → L → Prop} (h : Linear I) : (cycleGraph 4).Free (graph I) := by
  rintro ⟨g⟩
  have h₀ : (cycleGraph 4).Adj 0 1 := by decide
  have h₁ : (cycleGraph 4).Adj 1 2 := by decide
  have h₂ : (cycleGraph 4).Adj 2 3 := by decide
  have h₃ : (cycleGraph 4).Adj 3 0 := by decide
  exact (g.injective.ne (by decide : (1 : Fin 4) ≠ 3)) (rectangle h
    (g.toHom.map_adj h₀) (g.toHom.map_adj h₁)
    (g.toHom.map_adj h₂) (g.toHom.map_adj h₃)
    (g.injective.ne (by decide : (0 : Fin 4) ≠ 2)))

/-- Disjoint vertex roles plus local injectivity give a globally injective map. -/
theorem by_roles {R : Type*} (tag : P → R) (f : P → Q)
    (same : ∀ x y, tag x = tag y → f x = f y → x = y)
    (apart : ∀ x y, tag x ≠ tag y → f x ≠ f y) : Function.Injective f := by
  intro x y h
  by_cases e : tag x = tag y
  · exact same x y e h
  exact False.elim (apart x y e h)

/-- The actual line assigned to an observation is forced to be fresh
if its identifier is fresh and the global table uses distinct witnesses. -/
theorem reserve_first {A V W : Type*} (key : V → A) (line : V → W)
    (hinj : Function.Injective line) (reserved : Set A) (roots : Set W)
    (hres : ∀ i, line i ∈ roots → key i ∈ reserved)
    {i : V} (hi : key i ∉ reserved) : line i ∉ roots ∧ ∀ j, i ≠ j → line i ≠ line j :=
  ⟨fun h => hi (hres i h),fun _ h => hinj.ne h⟩

end Turaudit.Inc
