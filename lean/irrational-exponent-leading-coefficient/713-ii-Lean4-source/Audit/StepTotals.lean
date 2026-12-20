module

public import Audit.StepClash
public import Audit.StepGuard

/-! Two applications of Cauchy–Schwarz. Both are performed on the original pairs and include every diagonal. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Steps
open Finset SimpleGraph Pairing Cubic Rect High
open scoped Classical
variable {W : Type*} [Fintype W] {D : Board W W} {S : Finset (Step W)}
    {g K B : ℕ} {Γ : Finset (Square W)} {L : W → W → Finset (W × W)}

def headers (D : Board W W) (g : ℕ) :=
  choices univ fun v => choices (D.N v) fun _ => choices (D.N v) fun _ =>
    choices (D.N v) fun c => fewRows D g v c

def width (D : Board W W) (g : ℕ) := Fintype.card W*D.u^3*g

theorem headers_le (D : Board W W) (g : ℕ) : (headers D g).card ≤ width D g := by
  rw [width,← card_univ,show ∀ n : ℕ, n*D.u^3*g = n*(D.u*(D.u*(D.u*g))) from by intro n;ring]
  apply choices_le
  intro v _
  apply le_trans _ (Nat.mul_le_mul_right _ (D.width v))
  apply choices_le
  intro A _
  apply le_trans _ (Nat.mul_le_mul_right _ (D.width v))
  apply choices_le
  intro B _
  apply le_trans _ (Nat.mul_le_mul_right _ (D.width v))
  exact choices_le (fun _ _ => few_le _ _ _ _)

theorem raw_bound (hc : Cyclic D Γ L B g) (h : ∀ u ∈ S, Action L u) :
    S.card^2 ≤ width D g*(raw S).card := by
  let key := fun a : Colour.Tuple W W × W => (a.1.v,a.1.A,a.1.B,a.2,a.1.z)
  have he : (S.image commonKey).card ≤ width D g := by
    apply le_trans _ (headers_le _ _)
    apply card_le_card_of_injOn key
    · intro a ha
      obtain ⟨u,hu,rfl⟩ := mem_image.mp ha
      have hm := h _ hu
      have hz : (u.c,u.q.z) ∈ L u.q.v u.i := hm none
      have hx := hc.line _ _ _ _ hz
      have hd := hc.dir _ _ _ _ hz
      refine mem_choices.mpr ⟨mem_univ _,mem_choices.mpr ⟨hc.point _ _ _ _ (hm (some false)),
        mem_choices.mpr ⟨hc.point _ _ _ _ (hm (some true)),mem_choices.mpr
          ⟨hc.point _ _ _ _ hz,?_⟩⟩⟩⟩
      change u.q.z ∈ fewRows D g u.q.v u.c
      rw [fewRows,ite_eq_left hd]
      exact mem_filter.mpr ⟨hc.chosen _ _ _ _ hz,(on_short _ hx).2.1⟩
    · rintro ⟨⟨v,z,a,b⟩,c⟩ _ ⟨⟨v',z',a',b'⟩,c'⟩ _ he
      simp only [key,Prod.mk.injEq] at he
      obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := he
      rfl
  rw [raw_card]
  exact (FinCount.sharing (fun _ hu => mem_image_of_mem commonKey hu)).trans
    (Nat.mul_le_mul_right _ he)

theorem loss (hl : ∀ e ∈ raw S, Legal D e) (hc : ∀ u ∈ S, Narrow D K u) :
    (raw S).card ≤ (retained S).card+S.card*(D.p^2+2*K*D.p) := by
  let A := (raw S).filter fun e => e.wit false=e.wit true
  let R := fun a => (raw S).filter fun e => e.row a false=e.row a true
  have hh : raw S ⊆ retained S ∪ A ∪ R false ∪ R true := by
    intro e he
    simp only [retained,A,R,mem_union,mem_filter,he,true_and,valid]
    tauto
  have hu := (card_le_card hh).trans (card_union_le _ _)
  have hm := card_union_le (retained S ∪ A) (R false)
  have hv := card_union_le (retained S) A
  have hw : A.card ≤ S.card*D.p^2 := repeated_wit hl
  have hr (a : Bool) : (R a).card ≤ S.card*(K*D.p) := repeated_row hl hc a
  linarith only [hu,hm,hv,hw,hr false,hr true]

end Turaudit.Steps
