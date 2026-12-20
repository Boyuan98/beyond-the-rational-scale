module

public import Audit.FillTest

/-! For all sufficiently large orders and all clean hosts, obtain a single plan valid for every subsequent permitted restriction. Only the stock, including its anchor, needs to be reselected. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.ForestFill
open SimpleGraph Finset Transport Boards Routing Selector LeafSupply
open scoped Classical
open Filter Real
set_option exponentiation.threshold 50000
variable {A X E P L W : Type*} {n : ℕ} {D : Specs n A X} {t : Wire.Forest X E P L}
    {B : Wire.Family D t} {i : Fin n} {f : E → Leaf W} {u : X → W} {y : P → W} {r : L → W}
variable [Fintype W] {G : SimpleGraph W} {q K : ℕ} {s : UnitScale} {T : Tables s G q}
    {N h : ℝ} {R Z Y M : Finset W} {a : W}
variable {p : Plan (Routing.comp T K N) N} {x : X → ↥p.W} {V : Finset (↥p.W)}

structure Session (B : Wire.Family D t)
    (p : Plan (Routing.comp T K N) N) (h : ℝ) : Prop where
  ambient : Ambient G N h q
  pools : ∀ V : Finset ↥p.W, rightMin N ≤ (V.card:ℝ) →
    ∃ a Y M, Stock T N (raw p V) a Y M ∧ Density G N h Y M ∧ Local B p V a

theorem Session.full (hu : Session B p h) :
    ∃ a Y M, Stock T N (raw p univ) a Y M ∧ Density G N h Y M ∧ Local B p univ a :=
  hu.pools univ (enough hu.ambient.large p)

variable [Fintype A] [Fintype X] [Fintype E] [Fintype P] [Fintype L] {k : ℕ}

theorem host (hk : 10^40 < k) (B : Wire.Family D t) :
    ∀ᶠ m : ℕ in atTop, ∀ h : ℝ, (m:ℝ)^minPower k ≤ h →
      ∀ (v : ℕ) (G : SimpleGraph (Fin v)),
      CleanHost (Core.numbered (Wire.H D t)) k 2 m h G →
      ∃ (s : UnitScale) (q : ℕ) (T : Tables s G q)
        (p : Plan (Routing.comp T (Plant.allowance n A X E P L) (Real.sqrt m)) (Real.sqrt m)),
        Ranges (Real.sqrt m) (eta k) (delta k) s q ∧ Data s G q ∧
        Prepared D t T (Plant.allowance n A X E P L) (Real.sqrt m) (delta k) ∧ Session B p h := by
  have hx := Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [Plant.host hk D t B.rooted (Plant.allowance_ok n A X E P L),
    eventual_room X E P L,hx.eventually Routing.large] with m hm hc hn
  intro h hh v G hg
  obtain ⟨s,q,T,p,hw,hd,hp,hb⟩ := hm h hh v G hg
  have ha := ambient hn hw hh hg
  refine ⟨s,q,T,p,hw,hd,hp,ha,?_⟩
  intro V hv
  obtain ⟨a,Y,M,hs,he⟩ := restricted ha hp.bounds hv
  exact ⟨a,Y,M,hs,he,no_test hn hc hs hb⟩

end Turaudit.ForestFill
