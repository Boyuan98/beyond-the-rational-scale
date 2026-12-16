module

public import Audit.PickMoment
public import Audit.RateTrim

/-! Remove all three forbidden large intersections on the same scale, before choosing any colours. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Pick
open Finset SimpleGraph Cubic Rect Steps High Pairing Filter PowScale Real Topology
open scoped Classical
variable {X : ℕ → Type*} [∀ i, Fintype (X i)] {b : Base}
    {D : ∀ i, Board (X i) (X i)} {Γ : ∀ i, Finset (Square (X i))}
    {L : ∀ i, X i → X i → Finset (X i × X i)} {S : ∀ i, Finset (Step (X i))}
    {B g K P d w : ℕ → ℕ} {r s κ e G t a : ℝ}
variable {E Y : ℕ → Type*} [∀ i, Fintype (E i)] [∀ i, Fintype (Y i)] {n m R : ℕ → ℕ}
    {hn : ∀ i, R0.Legal (n i)} {F : ∀ i, E i → Y i → Prop}
    {J : ∀ i, SimpleGraph (X i)}
variable {A : ∀ i, Finset (X i × X i)} {q : ℕ → ℕ}

theorem trim (h : Selected b D Γ L B g r s κ e G A q) (hv : Physical hn F J D b m R)
    (hs : ∀ᶠ i in atTop, ∀ u ∈ S i, Action (L i) u ∧ Safe (hn i) (J i) (4*blockSize hn F i) u)
    (hm : LowerRate b (fun i => (S i).card) (Large.steps κ e)) :
    ∃ K : ℕ → ℕ, UpperRate b K (Large.cap r κ e) ∧
      LowerRate b (fun i => ((S i).filter (Narrow (D i) (K i))).card) (Large.steps κ e) := by
  have hd : ∀ᶠ i in atTop, ∀ H, (lost (D i) (S i) H).card*(H+1)^2 ≤
      9*third (tableOf (D i))*((D i).d^2*B i) := by
    filter_upwards [h.menus,hs] with i hi hu
    exact discarded hi hu
  obtain ⟨K,hk,h₀⟩ := PowScale.trim (loss:=fun i H => (lost (D i) (S i) H).card)
    hm (cost_upper h hv) hd
  refine ⟨K,hk,hm.charge (j:=2) ?_⟩
  filter_upwards [h₀] with i hi
  have he := card_filter_add_card_filter_not (s:=S i) (Narrow (D i) (K i))
  change 2*((S i).filter (fun u => ¬ Narrow (D i) (K i) u)).card < (S i).card at hi
  omega

theorem colours_upper (hv : Physical hn F J D b m R) :
    UpperRate b (fun i => 8^(4*blockSize hn F i+7)) 0 := by
  have hc : UpperRate b (fun i => (8^(4*blockSize hn F i+7))^2) 0 :=
    ⟨by simpa only [Nat.cast_pow,Nat.cast_ofNat] using hv.colours⟩
  exact hc.sub (Eventually.of_forall fun _ => Nat.le_self_pow (by decide) _)

end Turaudit.Pick
