module

public import Audit.FillVars

/-! A labelled occurrence of one test suffices. Complete the other trees, rebuild an injective assignment into the common set of right indices and realize even the dummy assertion. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.ForestFill
open SimpleGraph Finset Transport Boards Routing Selector LeafSupply
open scoped Classical
variable {A X E P L W : Type*} {n : ℕ} {D : Specs n A X} {t : Wire.Forest X E P L}
    {B : Wire.Family D t} {i : Fin n} {f : E → Leaf W} {u : X → W} {y : P → W} {r : L → W}
variable [Fintype W] {G : SimpleGraph W} {q K : ℕ} {s : UnitScale} {T : Tables s G q}
    {N h : ℝ} {R Z Y M : Finset W} {a : W}
variable {p : Plan (Routing.comp T K N) N} {x : X → ↥p.W} {V : Finset (↥p.W)}

def Local (B : Wire.Family D t) (p : Plan (Routing.comp T K N) N)
    (V : Finset (↥p.W)) (a : W) :=
  ∀ i x f y r, Active B i T (raw p V) a (Plant.point p ∘ x) f y r → ¬ Labels p B i x

variable [Fintype X] [Fintype E] [Fintype P] [Fintype L]

theorem extend_test (hn : Large N) (hc : Room X E P L N)
    (hs : Stock T N (raw p V) a Y M)
    (hd : Active B i T (raw p V) a (Plant.point p ∘ x) f y r) (he : Labels p B i x) :
    ∃ (x' : X → ↥p.W) (g : E → Leaf W) (y' : P → W) (r' : L → W),
      Function.Injective x' ∧ Recorded p D i x' ∧
      Plant.Grove T t (Plant.point p ∘ x') (lefts a g) (colour T ∘ g) y' r' ∧
      (∀ j, old B i j → x' j=x j) ∧ (∀ e, B.leaf e=i → g e=f e) ∧
      (∀ j, B.point j=i → y' j=y j) ∧ (∀ l, B.line l=i → r' l=r l) := by
  obtain ⟨v,hv,hr,hi⟩ := reserve hn hc hd
  obtain ⟨r',hl,hl'⟩ := put_lines hc hs hd
  obtain ⟨y',hy,hy'⟩ := put_points hc hs hd hl hl'
  obtain ⟨g,hg,hg'⟩ := put_leaves hc hs hy' v f
  have hp : Patch B i T (raw p V) a v y' r' f g := ⟨hg,hg'⟩
  obtain ⟨x',hx,hx'⟩ := hp.lift hr hi
  have ho : ∀ j, old B i j → x' j=x j := by
    intro j hj
    apply Plant.point_inj p
    exact (congrFun hx j).trans ((keep_var hj).trans (hv _ hj))
  refine ⟨x',g,y',r',hx',record he ho,?_,ho,hg,hy,hl⟩
  rw [hx]
  exact hp.tree hs.left hd hl' hy' hy (hp.place hd hv)

theorem no_test (hn : Large N) (hc : Room X E P L N)
    (hs : Stock T N (raw p V) a Y M) (hb : Plant.Block D t p) : Local B p V a := by
  intro i x f y r hd he
  obtain ⟨x',g,y',r',hi,hr,hg,_⟩ := extend_test hn hc hs hd he
  exact hb i x' hi _ _ y' r' hg hr

end Turaudit.ForestFill
