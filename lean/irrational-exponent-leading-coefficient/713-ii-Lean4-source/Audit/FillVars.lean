module

public import Audit.FillGrove

/-! Reserve enough globally distinct right indices even for unconstrained variables. Inactive leaf slots can be changed afterwards without losing these properties. -/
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
variable {v w : X → W} {r' : L → W} {y' : P → W} {g : E → Leaf W}

theorem enough (hn : Large N) (p : Plan (Routing.comp T K N) N) :
    rightMin N ≤ ((univ : Finset ↥p.W).card:ℝ) := by
  rw [card_univ,Fintype.card_coe]
  exact (show rightMin N ≤ finalSize N from Real.rpow_le_rpow_of_exponent_le
    hn.one.le (by norm_num [epsilon])).trans p.big

theorem reserve [Fintype X] [Fintype E] [Fintype P] [Fintype L]
    (hn : Large N) (hc : Room X E P L N)
    (hd : Active B i T R a (Plant.point p ∘ x) f y r) :
    ∃ v : X → W, (∀ j, old B i j → v j=Plant.point p (x j)) ∧
      (∀ j, v j∈raw p univ) ∧ Function.Injective v := by
  have ht : threshold N ≤ ((raw p univ).card:ℝ) := by
    rw [raw_count]
    exact (show threshold N ≤ rightMin N from
      Real.rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)).trans (enough hn p)
  obtain ⟨v,hv,he,hi⟩ := extend_inj (old B i) (fun _ z => z∈raw p univ)
    (Plant.point p ∘ x) hd.vars (by
      intro j _ g
      have hb : (used g).card ≤ cost X E P L := (few _).trans (by unfold cost;omega)
      obtain ⟨z,hz,hh⟩ := hc.pick ht hb
      exact ⟨z,hz,absent hh⟩)
  refine ⟨v,hv,?_,hi⟩
  intro j
  by_cases h : old B i j
  · rw [hv _ h]
    exact raw_mem.mpr ⟨_,mem_univ _,rfl⟩
  exact he _ h

theorem Patch.lift (hp : Patch B i T (raw p V) a v y' r' f g)
    (hv : ∀ j, v j∈raw p univ) (hi : Function.Injective v) :
    ∃ x' : X → ↥p.W, Plant.point p ∘ x'=replace B i v g ∧ Function.Injective x' := by
  have h : ∀ j, ∃ z : ↥p.W, Plant.point p z=replace B i v g j := by
    intro j
    rcases which B i v g j with hj|⟨z,hz,_,hj⟩
    · obtain ⟨z,_,he⟩ := raw_mem.mp (hv j)
      exact ⟨z,he.trans hj.symm⟩
    have hs := (hp.fresh z.1 hz).1.mem
    have ht : tip g z∈raw p V := by
      unfold tip
      split
      · exact in_mate hs
      exact in_right hs
    obtain ⟨u,_,hu⟩ := raw_mem.mp ht
    exact ⟨u,hu.trans hj.symm⟩
  choose x' hx using h
  refine ⟨x',funext hx,?_⟩
  intro j l e
  apply hp.inj hi
  rw [←hx,←hx,e]

end Turaudit.ForestFill
