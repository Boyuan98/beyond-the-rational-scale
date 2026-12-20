module

public import Exact.Region
public import Exact.Scale
public import Exact.Rule

/-! A large marked chart in any clean bipartite graph, on an arbitrarily prescribed shore. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Exact
open SimpleGraph Finset Matrix Vectors Boards LeafSupply Catalog Project PlaneModel Filter Real
open scoped Classical

set_option exponentiation.threshold 50000

structure View {W : Type} (k B n : ℕ) (u : ℝ) (G : SimpleGraph W) (S T : Finset W)
    (d : Bool) where
  R : Type
  [field : Field R]
  [finite : Fintype R]
  x : ↥S → Vec R
  j : ↥T → Vec R
  hp : Faithful x
  hl : Faithful j
  inc : ∀ i l, G.Adj i.val l.val → j l ⬝ᵥ x i=0
  small : (Fintype.card R:ℝ) ≤ (n:ℝ)^(0.51:ℝ)
  scale : (Fintype.card R:ℝ) ≤ fieldMax k n u
  direct : d=false → Rule k B x j
  opposite : d=true → Rule k B j x

attribute [instance] View.field View.finite

theorem dual_count {K P L : Type} [Field K] [Fintype L] {x : P → Vec K} {j : L → Vec K}
    (hp : Faithful x) (hl : Faithful j) (i : P) :
    GeoMix.onCount (reps hp hl).dual i = (univ.filter fun l => x i ⬝ᵥ j l=0).card := by
  apply congrArg Finset.card
  change univ.filter (fun l => j l ⬝ᵥ x i=0)=univ.filter (fun l => x i ⬝ᵥ j l=0)
  exact filter_congr fun l _ => by rw [dotProduct_comm]

namespace Shore
open Symbols Certificate
variable {W : Type} [Fintype W] {G : SimpleGraph W} {q K k B n b : ℕ} {s : UnitScale}
    {T : Tables s G q} {u : ℝ} {Y : Condition k} {Z : W → Prop}
    {p : Routing.Plan (Routing.comp T K (sqrt n)) (sqrt n)} {V : Finset (↥p.W)}

theorem view (hk : 10^40<k) (hu : 0<u) (hs : Strong Y b B) :
    ∀ᶠ n : ℕ in atTop, ∀ (W : Type) [Fintype W] (G : SimpleGraph W)
      (q K : ℕ) (s : UnitScale) (T : Tables s G q)
      (p : Routing.Plan (Routing.comp T K (sqrt n)) (sqrt n)) (V : Finset (↥p.W))
      (r : Region (classOf Y) (allowance b) p (u*degree k n) V),
        fraction k u*n ≤ r.points.card ∧
          ∃ d, Nonempty (View k B n u G r.points r.lines d) := by
  obtain ⟨q₀,hq₀⟩ := hs
  have hw := tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_gt_atTop 0,rich_power hk hu q₀,
    hw.eventually (enough (show 2000000*(2*b+1)≤allowance b from le_rfl))]
    with n hn hq hc
  intro W _ G q K s T p V r
  change Enough (allowance b) (sqrt n) (2*b) at hc
  have hp : Faithful (col r hc) := faithful_norm (point_faithful r hc)
  have hl : Faithful (row r hc) := faithful_norm (line_faithful r hc)
  have hx : ∀ i, Vectors.Normal (col r hc i) := fun i => normalized (point_ne hc i)
  have hj : ∀ l, Vectors.Normal (row r hc l) := fun l => normalized (line_ne hc l)
  have hi : GeoMix.Realizes G r.points r.lines (reps hp hl) :=
    fun i l ha => (norm_inc (line_ne hc l) (point_ne hc i)).mpr (incident hc i l ha)
  obtain ⟨hP,hL⟩ := hi.sizes (Drawing.dim (Fld r)) r.ambient r.qmax r.density
  obtain ⟨h₁,h₂⟩ := GeoMix.reach r.ambient.large r.qmin r.qmax
  let z : ℝ := Fintype.card (Fld r)
  let h := u*degree k n
  have hz : 0<z := lt_of_lt_of_le (by positivity : (0:ℝ)<(n:ℝ)^(0.49:ℝ)) h₁
  have hh : 0<h := mul_pos hu (degree_pos k hn)
  have hG : (r.points.card:ℝ) ≤ n := by
    have he := (Nat.cast_le.mpr (card_le_univ r.points)).trans r.ambient.order
    rwa [sq_sqrt (Nat.cast_nonneg _)] at he
  have hm : z ≤ fieldMax k n u := by
    apply (mul_le_mul_iff_left₀ hh).mp
    unfold h
    rw [fieldMax_mul k hn hu]
    change u*degree k n*z/2≤(r.points.card:ℝ) at hP
    linarith only [hP,hG]
  obtain ⟨hq',h₃,h₄⟩ := hq z h₁ hm
  have hq'' : q₀ ≤ Fintype.card (Fld r) := Nat.cast_le.mp hq'
  obtain ⟨⟨i,hx',h₅⟩,⟨l,hj',h₆⟩⟩ := r.density.both r.ambient.large.pos
  rw [←Fintype.card_coe] at hP hL
  rcases orientation r hc with ho|ho
  · let l' : ↥r.lines := ⟨l,hj'⟩
    have he : Rich k (col r hc) (row r hc) l' :=
      ⟨h₄.trans hP,h₄.trans hL,h₃.trans ((show h/2≤3*h/4 by linarith).trans
        (h₆.trans (Nat.cast_le.mpr (hi.neighbours l'))))⟩
    have hr := (hq₀ _ _ _ _ _ _ hq'' hp hl hx hj he (consistent ho)).2
    refine ⟨?_,false,⟨Fld r,col r hc,row r hc,hp,hl,hi,h₂,hm,fun _ => hr,by simp⟩⟩
    rw [←Fintype.card_coe]
    exact (linear hk hu hn hz (hL.trans hr.1)).trans hP
  · let i' : ↥r.points := ⟨i,hx'⟩
    have h₇ := dual_count hp hl i'
    have he : Rich k (row r hc) (col r hc) i' :=
      ⟨h₄.trans hL,h₄.trans hP,h₃.trans ((show h/2≤3*h/4 by linarith).trans
        (h₅.trans (Nat.cast_le.mpr ((hi.dual.neighbours i').trans_eq h₇))))⟩
    have hr := (hq₀ _ _ _ _ _ _ hq'' hl hp hj hx he (consistent ho)).2
    refine ⟨?_,true,⟨Fld r,col r hc,row r hc,hp,hl,hi,h₂,hm,by simp,fun _ => hr⟩⟩
    rw [←Fintype.card_coe]
    exact (linear hk hu hn hz (hP.trans hr.1)).trans hP

end Shore
end Turaudit.Exact
