module

public import Audit.WordEnough

/-! The uniform extraction on ordinary clean hosts through §8.2. The word budget and all finite types are fixed before the order of the host. No supply of model fields or matching theorem is used. -/
@[expose] public section
set_option autoImplicit false
set_option exponentiation.threshold 50000
noncomputable section
namespace Turaudit.Transport
open SimpleGraph Finset Boards Wire Filter Real
open scoped Classical
open Selector
variable {W : Type*} [Fintype W] {G : SimpleGraph W} {q K m : ℕ}
    {s : UnitScale} {T : Tables s G q} {i : Bool} {x y z a b : W}
variable {w : Spell W} {p r : Track W}
variable {N b₀ : ℝ}
variable {A X J P L : Type*} [Fintype A] [Fintype X] {d k : ℕ}

structure Prepared (D : Specs d A X) (t : Forest X J P L) (T : Tables s G q)
    (K : ℕ) (N b : ℝ) : Prop where
  bounds : Bounds N b T
  many : pathCount N ≤ (s.M 3 0:ℝ)
  safe : Room N K (Sample.budget (Pos d A X) (Use d A X))
  remove : ((T.V \ starts T K N).card:ℝ) ≤ fewStarts N
  left : low N/2 ≤ ((starts T K N).card:ℝ)
  replaces : Wire.Offers D t T.physical K (alphabet T K N (starts T K N)) T.options T.coords
  nonzero : Wire.enough (alphabet T K N (starts T K N)) K

theorem host (hk : 10^40 < k) (D : Specs d A X) (t : Forest X J P L) (K : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ h : ℝ, (n:ℝ)^minPower k ≤ h →
      ∀ (v : ℕ) (G : SimpleGraph (Fin v)) (Z : Type*) [Fintype Z] (H : SimpleGraph Z),
      H.Connected → CleanHost (Core.numbered H) k 2 n h G →
      H.Free (Inc.graph G.Adj) ∧
      ∃ (s : UnitScale) (q : ℕ) (T : Tables s G q),
        Ranges (Real.sqrt n) (eta k) (delta k) s q ∧ Data s G q ∧
        Prepared D t T K (Real.sqrt n) (delta k) := by
  have hx := Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [Boards.host hk,hx.eventually (room K (Sample.budget (Pos d A X) (Use d A X))),
    hx.eventually (space K)] with n hn hr hf
  intro h hh v G Z _ H hc hg
  obtain ⟨ho,s,q,T,hw,hd,hb⟩ := hn h hh v G Z H hc hg
  exact ⟨ho,s,q,T,hw,hd,hb,hw.paths_lower,hr,hr.removed hb,hf.left hr hb,
    hr.offers D t hb sub_starts,hf.enough hb hw.paths_lower⟩

end Turaudit.Transport
