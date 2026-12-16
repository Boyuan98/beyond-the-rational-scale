module

public import Audit.CatalogPush

/-! Replace the negative constraint for individual listed failures by a positive universal test principle. The same labels work after every permitted restriction of the right indices. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Catalog
open SimpleGraph Finset PG Module Selector
open scoped Classical
open Boards LeafSupply ForestFill
variable {A X E P L : Type} {n m : ℕ}
variable {u : Script A X E P L} {M : Model} {C : Set Model}
variable {F : Sheet n m} {i : Fin n}
variable {W : Type} [Fintype W] {G : SimpleGraph W} {q K : ℕ} {s : UnitScale} {T : Tables s G q}
    {N h : ℝ} {R Y Z : Finset W} {a : W} {v : X → W} {f : E → Leaf W}
    {y : P → W} {l : L → W}
    {p : Routing.Plan (Routing.comp T K N) N} {V : Finset (↥p.W)} {x : X → ↥p.W}
open Filter
set_option exponentiation.threshold 50000

def Allows (C : Set Model) (m : ℕ) (p : Routing.Plan (Routing.comp T K N) N)
    (V : Finset (↥p.W)) (a : W) :=
  ∀ (A X E P L : Type) [Fintype A] [Fintype X] [Fintype E] [Fintype P] [Fintype L]
    (u : Script A X E P L), within u m → Occurs u p V a → Pass C u

structure Platform (C : Set Model) (m : ℕ)
    (p : Routing.Plan (Routing.comp T K N) N) (h : ℝ) : Prop where
  ambient : Ambient G N h q
  pools : ∀ V : Finset ↥p.W, rightMin N ≤ (V.card:ℝ) →
    ∃ a Y Z, Stock T N (raw p V) a Y Z ∧ Density G N h Y Z ∧ Allows C m p V a

theorem platform (hs : Session (book C m) p h) : Platform C m p h := by
  refine ⟨hs.ambient,?_⟩
  intro V hv
  obtain ⟨a,Y,Z,ht,hd,hl⟩ := hs.pools V hv
  exact ⟨a,Y,Z,ht,hd,fun _ _ _ _ _ _ _ _ _ _ _ => applies hl hs.ambient.large⟩

theorem Platform.full (hp : Platform C m p h) :
    ∃ a Y Z, Stock T N (raw p univ) a Y Z ∧ Density G N h Y Z ∧ Allows C m p univ a :=
  hp.pools univ (enough hp.ambient.large p)

def budget (C : Set Model) (m : ℕ) :=
  let F := list C m
  Plant.allowance (length C m) (Claims F) (Names F) (Leaves F) (Points F) (Lines F)

theorem host {k : ℕ} (hk : 10^40<k) (C : Set Model) (m : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ h : ℝ, (n:ℝ)^minPower k ≤ h →
      ∀ (v : ℕ) (G : SimpleGraph (Fin v)), CleanHost (Core.numbered (pattern C m)) k 2 n h G →
      ∃ (s : UnitScale) (q : ℕ) (T : Tables s G q)
        (p : Routing.Plan (Routing.comp T (budget C m) (Real.sqrt n)) (Real.sqrt n)),
        Platform C m p h := by
  filter_upwards [ForestFill.host hk (book C m)] with n hn
  intro h hh v G hg
  obtain ⟨s,q,T,p,_,_,_,hs⟩ := hn h hh v G hg
  exact ⟨s,q,T,p,platform hs⟩

end Turaudit.Catalog
