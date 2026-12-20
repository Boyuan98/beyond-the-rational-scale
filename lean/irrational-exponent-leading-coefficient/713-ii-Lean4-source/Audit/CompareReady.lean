module

public import Audit.ComparePowers

/-! The product and sum codes in one interface. The retained symbol alphabet is large enough for a fresh restriction of the forest. Twice the number of labels is at most N^1.001 and strictly less than the number of input pairs. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Compare
open Finset Catalog
open scoped Classical
open Boards Real LeafSupply
variable {U Z I : Type} {f : Labels U Z} {b : Bool} {p q : U × U} {x y : U}
    {S : Finset (Atom U)} {n m k : ℕ} {w : World U} {P Q R : World U → Prop}
variable {o : U} {B : Finset U} {j : ℕ} {Λ : ℝ}
variable {V : Finset U} {c d : U}
variable [Fintype U] [Fintype Z]
variable {N : ℝ} {Y : Type} [Fintype Y]

structure Code (f : Labels U Z) (V : Finset U) (Y : Type) [Fintype Y] where
  ref : U
  tag : Form V → Pair V → Y
  detect : ∀ (a : Form V) (p q : Pair V), tag a p=tag a q →
    Cost f 506 (fun w => w.linear ref a p=w.linear ref a q)
  gap : 2*Fintype.card Y < Fintype.card (Pair V)
  two : 2 ≤ V.card

theorem build (hn : Routing.Large N) (h : Scale f (factor N))
    (h₁ : Routing.finalSize N ≤ size U) (hz : size Z ≤ Routing.labelSize N) :
    ∃ V : Finset U, rightMin N ≤ (V.card:ℝ) ∧
      Nonempty (Code f V (Bundle U (factor N))) ∧ 2*size (Bundle U (factor N)) ≤ GeoMix.qMax N := by
  obtain ⟨c,V,⟨D⟩⟩ := ready h
  have hv := (large_set hn h₁).trans D.good.large
  have ht := cap hn h hz
  refine ⟨V,hv,⟨c,D.classify,fun _ _ _ => D.detect,?_,?_⟩,ht⟩
  · have hg := ht.trans_lt ((gap hn).trans_le
      (pow_le_pow_left₀ (rpow_nonneg hn.pos.le _) hv 2))
    unfold size at hg
    rw [show Fintype.card (Pair V)=V.card^2 by rw [Fintype.card_prod,Fintype.card_coe,sq]]
    exact_mod_cast hg
  · have h₂ : (2:ℝ)<rightMin N := hn.constant (by norm_num) (by norm_num [epsilon])
    exact_mod_cast (h₂.trans_le hv).le

theorem from_host {W : Type} [Fintype W] {G : SimpleGraph W}
    {s : UnitScale} {q K : ℕ} {T : Tables s G q} {h : ℝ} {C : Set Model}
    {p : Routing.Plan (Routing.comp T K N) N} (hp : Platform C m p h) (hm : 8≤m) :
    ∃ V : Finset (↥p.W), rightMin N ≤ (V.card:ℝ) ∧
      Nonempty (Code p.f V (Bundle (↥p.W) (factor N))) ∧
      2*size (Bundle (↥p.W) (factor N)) ≤ GeoMix.qMax N := by
  have hn := hp.ambient.large
  exact build hn (start_host hp hm) (by unfold size;rw [Fintype.card_coe];exact p.big)
    (Routing.name_size hn)

end Turaudit.Compare
