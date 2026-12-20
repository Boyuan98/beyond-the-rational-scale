module

public import Audit.SymbolFacts

/-! Recover the finite field and then reselect the anchor for the smaller set of right indices. The table and both label functions are unchanged. Larger future batches use the original test budget, not a new graph. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Symbols
open Finset Compare
open scoped Classical
open SimpleGraph Boards LeafSupply Catalog Filter
variable {W : Type} [Fintype W] {G : SimpleGraph W} {q K : ℕ} {s : UnitScale} {T : Tables s G q}
    {N h : ℝ} {a : W} {C : Set Model} {m n : ℕ}
    {p : Routing.Plan (Routing.comp T K N) N} {V : Finset (↥p.W)}

abbrev Alphabet (U : Type) [Fintype U] (N : ℝ) := Bundle U (factor N)

structure Region (C : Set Model) (m : ℕ) (p : Routing.Plan (Routing.comp T K N) N)
    (h : ℝ) (V : Finset (↥p.W)) where
  D : Data p.f V (Alphabet (↥p.W) N)
  large : rightMin N ≤ (V.card:ℝ)
  qmin : rightMin N ≤ (Fintype.card (Carrier D):ℝ)
  qmax : (Fintype.card (Carrier D):ℝ) ≤ GeoMix.qMax N
  a : W
  points : Finset W
  lines : Finset W
  ambient : Ambient G N h q
  stock : Stock T N (raw p V) a points lines
  density : Density G N h points lines
  allows : Allows C m p V a

theorem region (hp : Platform C m p h) (hm : 40000≤m) :
    ∃ V, Nonempty (Region C m p h V) := by
  obtain ⟨V,hv,⟨g⟩,hh⟩ := from_host hp (by omega)
  let D : Data p.f V (Alphabet (↥p.W) N) := ⟨g,initial hp hm⟩
  have h₁ : rightMin N ≤ (Fintype.card (Carrier D):ℝ) := hv.trans (Nat.cast_le.mpr (lower D))
  have h₂ := Nat.cast_le (α:=ℝ) |>.mpr (upper D)
  rw [Nat.cast_mul,Nat.cast_ofNat] at h₂
  obtain ⟨a,X,L,hs,hd,ha⟩ := hp.pools V hv
  exact ⟨V,⟨D,hv,h₁,h₂.trans hh,a,X,L,hp.ambient,hs,hd,ha⟩⟩

theorem Region.cons (r : Region C m p h V) (hn : n*4≤m) : Cons p.f n :=
  consistent r.allows hn

set_option exponentiation.threshold 50000

theorem host {k : ℕ} (hk : 10^40<k) (C : Set Model) (hm : 40000≤m) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ h : ℝ, (n:ℝ)^minPower k ≤ h →
      ∀ (v : ℕ) (G : SimpleGraph (Fin v)), CleanHost (Core.numbered (pattern C m)) k 2 n h G →
      ∃ (s : UnitScale) (q : ℕ) (T : Tables s G q)
        (p : Routing.Plan (Routing.comp T (Catalog.budget C m) (Real.sqrt n)) (Real.sqrt n)) (V : Finset (↥p.W)),
        Nonempty (Region C m p h V) := by
  filter_upwards [Catalog.host hk C m] with n hn
  intro h hh v G hg
  obtain ⟨s,q,T,p,hp⟩ := hn h hh v G hg
  exact ⟨s,q,T,p,region hp hm⟩

end Turaudit.Symbols
