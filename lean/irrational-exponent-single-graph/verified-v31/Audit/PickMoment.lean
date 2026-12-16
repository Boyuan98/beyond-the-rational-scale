module

public import Audit.PickRates

/-! The third moment and every prefactor in the loss estimate are controlled by the host and the incidence menus. -/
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

theorem third_upper (hv : Physical hn F J D b m R) :
    UpperRate b (fun i => third (tableOf (D i))) 5 := by
  have hc : UpperRate b (fun i => bound (n i) (blockSize hn F i)) 0 := ⟨hv.constants⟩
  have hx : UpperRate b (fun i => Fintype.card (X i)) 2 := ⟨hv.size⟩
  have hd : UpperRate b R 1 := ⟨hv.degrees⟩
  apply (hc.mul (hx.mul (hd.pow 3))).relax (by norm_num) |>.sub
  filter_upwards [hv.valid] with i hi
  obtain ⟨he,_,hg,hf,hd⟩ := hi
  have ht := (degree_moment he.some hf hg).1
  refine (Nat.le_add_right _ _).trans (ht.trans (Nat.mul_le_mul ?_ ((d3_host hg).trans ?_)))
  · unfold bound blockSize
    omega
  · simpa only [card_univ,smul_eq_mul] using
      sum_le_card_nsmul univ (fun x => (J i).degree x^3) ((R i)^3)
        (fun x _ => Nat.pow_le_pow_left (hd x) _)

theorem cost_upper (h : Selected b D Γ L B g r s κ e G A q)
    (hv : Physical hn F J D b m R) :
    UpperRate b (fun i => 9*third (tableOf (D i))*((D i).d^2*B i))
      (Large.steps κ e+2*Large.cap r κ e) := by
  apply (((fixedUpper b 9).mul (third_upper hv)).mul ((h.d.pow 2).mul h.choices)).relax
  push_cast
  linarith only [(Large.step_margins h.range 0).2.2.1]

end Turaudit.Pick
