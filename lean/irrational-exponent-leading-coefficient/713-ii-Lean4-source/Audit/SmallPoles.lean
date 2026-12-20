module

public import Audit.SmallSwitch

/-! Count anchors over all used ordered poles. Large intersections need many distinct endpoints in at least one projection. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Small
open Finset SimpleGraph Pairing Filter PowScale Real Topology
open scoped Classical
variable {W E : Type*} {S T : Finset E} {p : E → Twin W} {q Q n m : ℕ}
    {A : Option Bool → W} {v : W} {b : Bool} {s : W × W} {ρ : ℝ}
variable {L : Finset (Single W)} {U : Finset (Twin W)} {D B R H K F g : ℕ} {k : Bool}
variable {V : Finset (Twin W)} {e f : Twin W}
variable {C : Finset ((W × W) × W)} {P : Finset (W × W)} {Y : ℕ}
variable {Z : ℕ}

theorem Links.pole_bound (h : Links L U) (sh : Shape L D) (hm : Many U pole (Z^2)) :
    (poles U).card*Z ≤ (anchors U false).card+(anchors U true).card := by
  have hx (b : Bool) : ∀ e ∈ anchors U b, e.1 ∈ poles U := by
    intro t ht
    obtain ⟨e,he,rfl⟩ := occurs.mp ht
    exact appears pole he
  rw [FinCount.split (hx false),FinCount.split (hx true),← sum_add_distrib,
    ← smul_eq_mul,← sum_const]
  apply sum_le_sum
  intro t ht
  obtain ⟨e,he,rfl⟩ := occurs.mp ht
  let R := fun b => FinCount.slice (anchors U b) Prod.fst (pole e)
  have hh : (FinCount.slice U pole (pole e)).card ≤ (R false ×ˢ R true).card := by
    apply card_le_card_of_injOn (fun f => (anchor false f,anchor true f))
    · intro f hf
      obtain ⟨hf,hp⟩ := FinCount.mem.mp hf
      exact mem_product.mpr ⟨FinCount.mem.mpr ⟨appears (anchor false) hf,hp⟩,
        FinCount.mem.mpr ⟨appears (anchor true) hf,hp⟩⟩
    · intro f hf g hg hu
      obtain ⟨ha,hb⟩ := Prod.mk.inj hu
      exact h.code (b:=false) sh (FinCount.mem.mp hf).1 (FinCount.mem.mp hg).1
        (congrArg Prod.fst ha) (congrArg Prod.snd ha) (congrArg Prod.snd hb)
  rw [card_product] at hh
  apply (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp
  apply (hm e he).trans (hh.trans _)
  rw [sq]
  exact Nat.mul_le_mul (Nat.le_add_right _ _) (Nat.le_add_left _ _)

theorem alternative [Fintype W] (h : Links L U) (sh : Shape L D)
    (ht : ∀ e ∈ U, supported L K e.1 ∧ supported L K e.2)
    (hm : Many U pole (Z^2)) (hp : ∀ b, (locations L (row b)).card ≤ R)
    (hf : ∀ b, Few L (joint b) B) (ha : Few L across Y) (hw : Few L Low.Step.z F)
    (hk : 0<K) (hh : 0<H) (hg : Cap W m g) (hs : Closed L m)
    (hd : 2*(g+3)*D ≤ K) (hd' : 2*(g+3)*D ≤ H)
    (h₀ : 8*(g+3)*B^2 ≤ Z*K^2) :
    U.card*H^2 ≤ 4*(g+3)*(L.card*F) ∨
    U.card*K^2 ≤ 16*(g+3)*H*(R^2*((Y+D^2+B)*Y)) := by
  by_cases he : 2*((anchors U false).card+(anchors U true).card)*H ≤ U.card
  · exact Or.inl (dense h sh hw he hg hs.shut hh hd')
  right
  obtain ⟨b,hb⟩ : ∃ b, (anchors U false).card+(anchors U true).card ≤
      2*(anchors U b).card := by
    rcases le_total (anchors U false).card (anchors U true).card with hu|hu
    · exact ⟨true,by omega⟩
    · exact ⟨false,by omega⟩
  have hu := h.thin sh ht hp hf ha hk hg hs hd ((h.pole_bound sh hm).trans hb) h₀
  have hx := Nat.mul_le_mul_right (K^2) (le_of_not_ge he)
  have hy := Nat.mul_le_mul_right (H*K^2) hb
  have hz := Nat.mul_le_mul_left H hu
  linarith only [hx,hy,hz]

end Turaudit.Small
