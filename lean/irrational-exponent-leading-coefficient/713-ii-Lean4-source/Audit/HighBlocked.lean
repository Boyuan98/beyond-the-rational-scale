module

public import Audit.HighFlags

/-! A blocked choice of z pays once per stamp. After fixing it, each base arm is encoded by one original choice and one point-pair line. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.High
open Finset SimpleGraph Pairing Cubic Rect
open scoped Classical
variable {W : Type*} {D : Board W W} {T U : Finset (Edge W W)}
    {Γ : Finset (Square W)} {L : W → W → Finset (W × W)} {B H n K : ℕ}
    {G : SimpleGraph W} {hn : R0.Legal n}

def sideCode (e : Edge W W) (b : Bool) := ((e.base b,e.row b false),e.row b true)

theorem recover {e f : Edge W W} (ha : stamp e = stamp f) (hz : e.z=f.z)
    (hx : sideCode e false=sideCode f false) (hy : sideCode e true=sideCode f true) : e=f := by
  simp only [stamp,revTrip,sideCode,Prod.mk.injEq] at ha hx hy
  obtain ⟨hv,hi,hj,hc⟩ := ha
  obtain ⟨⟨hA,hx⟩,hx'⟩ := hx
  obtain ⟨⟨hB,hy⟩,hy'⟩ := hy
  have hb := both (b:=false) hA hB
  have hw := both (b:=false) hi hj
  have hr := both (b:=false) (both (b:=false) hx hx') (both (b:=false) hy hy')
  cases e
  cases f
  congr

variable [Fintype W]

def sides (D : Board W W) (L : W → W → Finset (W × W)) (a : Stamp W) :=
  choices (L a.1 a.2.1) (fun p => short D a.2.2.1 p.1)

theorem side_cap (h : Source D T Γ L B) (a : Stamp W) : (sides D L a).card ≤ B*D.p :=
  (choices_le (fun _ _ => short_le D _ _)).trans (Nat.mul_le_mul_right _ (h.count _ _))

theorem blocked (h : Source D T Γ L B) (hl : ∀ e ∈ T, Legal D e) (hu : U ⊆ T)
    (hb : ∀ e ∈ U, busy D H e ∧ stopped hn G K e) :
    U.card * (H+1) ≤ Γ.card*D.d*K*(B*D.p)^2 := by
  have hf := (many_flags D (U:=U) (H:=H) (fun _ he => (hb _ he).1)).trans (count_flags h hl hu)
  have hm : U.card ≤ (U.image stamp).card*(K*(B*D.p)^2) := by
    apply FinCount.upper (f:=stamp) (fun _ he => mem_image_of_mem _ he)
    intro a ha
    obtain ⟨g,hg,rfl⟩ := mem_image.mp ha
    let S := block hn G K (revTrip g)
    let A := sides D L (stamp g)
    have hs : S.card ≤ K := (controlled (hb g hg).2.1).size
    apply le_trans _ (show (S ×ˢ A ×ˢ A).card ≤ K*(B*D.p)^2 by
      rw [card_product,card_product,sq]
      exact Nat.mul_le_mul hs (Nat.mul_le_mul (side_cap h _) (side_cap h _)))
    apply card_le_card_of_injOn (fun e => (e.z,sideCode e false,sideCode e true))
    · intro e he
      obtain ⟨he,ha⟩ := FinCount.mem.mp he
      have hz : e.z ∈ S := by
        have hq := congrArg Prod.snd ha
        change revTrip e=revTrip g at hq
        unfold S
        rw [← hq]
        exact (hb e he).2.2
      have hi (b : Bool) : sideCode e b ∈ A := by
        unfold A
        rw [← ha]
        exact mem_choices.mpr ⟨h.pick _ (hu he) b,(hl _ (hu he)).through b true⟩
      exact mem_product.mpr ⟨hz,mem_product.mpr ⟨hi false,hi true⟩⟩
    · intro e he f hf heq
      have ha := (FinCount.mem.mp he).2.trans (FinCount.mem.mp hf).2.symm
      obtain ⟨hz,hb⟩ := Prod.mk.inj heq
      exact recover ha hz (Prod.mk.inj hb).1 (Prod.mk.inj hb).2
  calc
    _ ≤ (U.image stamp).card*(K*(B*D.p)^2)*(H+1) := Nat.mul_le_mul_right _ hm
    _ = (U.image stamp).card*(H+1)*K*(B*D.p)^2 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hf)

end Turaudit.High
