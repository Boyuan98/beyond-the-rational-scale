module

public import Exact.CutTables

/-! Reuse the physical routing and finite selector with a prescribed shore. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Exact
open SimpleGraph Finset Transport Boards Routing Selector LeafSupply Filter Real
open scoped Classical


set_option exponentiation.threshold 50000
namespace Shore
open Matching ForestFill
variable {A X E P L : Type} {n k : ℕ} {D : Specs n A X} {t : Wire.Forest X E P L}
variable [Fintype A] [Fintype X] [Fintype E] [Fintype P] [Fintype L]

theorem session (hk : 10^40<k) (B : Wire.Family D t) :
    ∀ᶠ m : ℕ in atTop, ∀ h : ℝ, (m:ℝ)^minPower k ≤ h →
      ∀ (v : ℕ) (G : SimpleGraph (Fin v)) (Z : Fin v → Prop), SplitAt G Z →
      CleanHost (Core.numbered (Wire.H D t)) k 2 m h G →
      ∃ (s : UnitScale) (q : ℕ) (T : Tables s G q)
        (p : Plan (Routing.comp T (Plant.allowance n A X E P L) (Real.sqrt m)) (Real.sqrt m)),
        Z T.P.v ∧ Session B p h := by
  let K := Plant.allowance n A X E P L
  have hx := Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [Boards.from_clean hk,
    hx.eventually (Transport.room K (Sample.budget (Pos n A X) (Use n A X))),
    hx.eventually (Transport.space K),hx.eventually (Matching.window K),
    Plant.eventually_big X,ForestFill.eventual_room X E P L,hx.eventually Routing.large]
    with m hm hr hf hwnd he hc hn
  intro h hh v G Z hz hg
  let N := Real.sqrt m
  have ho := Inc.no_cover (Wire.connected D t B.rooted) hg.2.2.1 (Core.free_numbered.mp hg.2.1)
  obtain ⟨s,q,hw,h₀⟩ := hm
  have hd := h₀ h hh v _ _ G hg
  obtain ⟨T,hz'⟩ := tables hz hd
  have hb := hw.bounds hd T
  have hp : Prepared D t T K N (delta k) :=
    ⟨hb,hw.paths_lower,hr,hr.removed hb,hf.left hr hb,
      hr.offers D t hb sub_starts,hf.enough hb hw.paths_lower⟩
  have hbound : (Fintype.card (Routing.Values T K N):ℝ) ≤ high N := by
    rw [Fintype.card_coe]
    exact right_bound hp.bounds sub_starts
  have hu : Complete (Routing.comp T K N) N :=
    Matching.complete hwnd hbound
      (fun θ hl hu i => (hwnd θ hl hu).supply hp.safe hp.bounds hp.many sub_starts i)
  obtain ⟨p⟩ := hn.plan (by rw [Fintype.card_coe];exact hp.left) hbound hu
  have hblock : Plant.Block D t p := by
    intro i x hx a c y r ht hu
    exact ho (Plant.copy hp (Plant.allowance_ok n A X E P L) he ht hx hu)
  have ha := ambient hn hw hh hg
  refine ⟨s,q,T,p,hz',ha,?_⟩
  intro V hv
  obtain ⟨a,Y,M,hs,he⟩ := restricted ha hp.bounds hv
  exact ⟨a,Y,M,hs,he,no_test hn hc hs hblock⟩

open Catalog
theorem region (hk : 10^40<k) (C : Set Model) {m : ℕ} (hm : 40000≤m) :
    ∀ᶠ n : ℕ in atTop, ∀ h : ℝ, (n:ℝ)^minPower k ≤ h →
      ∀ (v : ℕ) (G : SimpleGraph (Fin v)) (Z : Fin v → Prop), SplitAt G Z →
      CleanHost (Core.numbered (pattern C m)) k 2 n h G →
      ∃ (s : UnitScale) (q : ℕ) (T : Tables s G q)
        (p : Plan (Routing.comp T (Catalog.budget C m) (Real.sqrt n)) (Real.sqrt n))
        (V : Finset (↥p.W)), Z T.P.v ∧ Nonempty (Symbols.Region C m p h V) := by
  filter_upwards [session hk (book C m)] with n hn
  intro h hh v G Z hz hg
  obtain ⟨s,q,T,p,hz',hp⟩ := hn h hh v G Z hz hg
  obtain ⟨V,r⟩ := Symbols.region (platform hp) hm
  exact ⟨s,q,T,p,V,hz',r⟩

end Shore
end Turaudit.Exact
