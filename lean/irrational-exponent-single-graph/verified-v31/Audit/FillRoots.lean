module

public import Audit.FillRoom

/-! Insert all new line roots first. Avoid the six occupied fields, including both of the physical lines associated to each old leaf. A new point is then chosen among neighbours of its own line root if one exists. -/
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
variable [Fintype X] [Fintype E] [Fintype P] [Fintype L]

structure Lines (B : Wire.Family D t) (i : Fin n) (T : Tables s G q) (M : Finset W)
    (f : E → Leaf W) (r : L → W) : Prop where
  inj : Function.Injective r
  fresh : ∀ l, B.line l≠i → r l∈M
  off : ∀ l d, T.frame d≠r l
  clear : ∀ e, B.leaf e=i → ∀ l, main T (f e)≠r l ∧ extra T (f e)≠r l

theorem put_lines (hc : Room X E P L N) (hs : Stock T N R a Y M)
    (hd : Active B i T R a u f y r) :
    ∃ r', (∀ l, B.line l=i → r' l=r l) ∧ Lines B i T M f r' := by
  obtain ⟨r',he,hr,hi⟩ := extend_inj (fun l => B.line l=i)
    (fun _ z => z∈M ∧ z∉taken T f) r hd.lines (by
      intro l _ g
      have hb : (used g ∪ taken T f).card ≤ cost X E P L := by
        unfold cost
        have h₁ := few g
        have h₂ := taken_small (T:=T) (f:=f)
        exact (card_union_le _ _).trans (by omega)
      obtain ⟨z,hz,hv⟩ := hc.pick hs.lines hb
      have hh := not_or.mp (mt mem_union.mpr hv)
      exact ⟨z,⟨hz,hh.2⟩,absent hh.1⟩)
  refine ⟨r',he,hi,fun l hl => (hr l hl).1,?_,?_⟩
  · intro l d
    by_cases hl : B.line l=i
    · rw [he l hl]
      exact hd.off l hl d
    exact hs.off _ (hr l hl).1 d
  · intro e h₁ l
    by_cases hl : B.line l=i
    · rw [he l hl]
      exact hd.clear _ h₁ _ hl
    have hh := (hr l hl).2
    exact ⟨fun he => hh (he ▸ (show main T (f e) ∈ taken T f from in_taken e 4)),
      fun he => hh (he ▸ (show extra T (f e) ∈ taken T f from in_taken e 5))⟩

structure Points (B : Wire.Family D t) (i : Fin n) (T : Tables s G q) (Y : Finset W)
    (y : P → W) (r : L → W) : Prop where
  inj : Function.Injective y
  fresh : ∀ j, B.point j≠i → y j∈Y
  off : ∀ j, LeafSupply.outside T (y j)
  parent : ∀ j l, t.parent j=some l → G.Adj (y j) (r l)

theorem put_points {r' : L → W} (hc : Room X E P L N) (hs : Stock T N R a Y M)
    (hd : Active B i T R a u f y r) (he : ∀ l, B.line l=i → r' l=r l)
    (hl : Lines B i T M f r') :
    ∃ y', (∀ j, B.point j=i → y' j=y j) ∧ Points B i T Y y' r' := by
  obtain ⟨y',hy,hr,hi⟩ := extend_inj (fun j => B.point j=i)
    (fun j z => z∈Y ∧ ∀ l, t.parent j=some l → G.Adj z (r' l)) y hd.points (by
      intro j hj g
      have hb : (used g).card ≤ cost X E P L := (few _).trans (by unfold cost; omega)
      cases hp : t.parent j with
      | none =>
        obtain ⟨z,hz,hv⟩ := hc.pick hs.points hb
        exact ⟨z,⟨hz,by simp⟩,absent hv⟩
      | some l =>
        have hu : B.line l≠i := by rw [← B.point_owner _ _ hp];exact hj
        obtain ⟨z,hz,hv⟩ := hc.pick (hs.many _ (hl.fresh _ hu)) hb
        obtain ⟨hz,ha⟩ := near_iff.mp hz
        refine ⟨z,⟨hz,?_⟩,absent hv⟩
        intro m hm
        have hh := Option.some.inj hm
        exact hh ▸ ha.symm)
  refine ⟨y',hy,hi,fun j hj => (hr j hj).1,?_,?_⟩
  · intro j
    by_cases hj : B.point j=i
    · rw [hy j hj]
      exact hd.outside _ hj
    exact hs.outside _ (hr j hj).1
  · intro j l hp
    by_cases hj : B.point j=i
    · rw [hy j hj,he l ((B.point_owner _ _ hp).symm.trans hj)]
      exact hd.parent j hj l hp
    exact (hr j hj).2 l hp

end Turaudit.ForestFill
