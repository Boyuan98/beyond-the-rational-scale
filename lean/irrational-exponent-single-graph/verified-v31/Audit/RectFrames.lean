module

public import Audit.RectKept

/-! Sum the asymmetric fixed-base estimate over supported base frames. No nonemptiness of the ambient type is needed. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Rect
open Finset SimpleGraph
open scoped Classical
variable {W U V : Type*} [Fintype W] {J : Reln W} {A B K H n m : ℕ}
    {M : Glue.Block U V} {G : SimpleGraph W} {hn : R0.Legal n} {r : ℝ}

theorem fibre_square {X Y : Type*} {T : Finset X} {S : Finset Y} {f : X → Y} {d : ℕ} {C : ℝ}
    (h : ∀ x ∈ T, f x ∈ S) (hd : S.card ≤ d) (hc : 0 ≤ C)
    (hb : ∀ y ∈ S, ((FinCount.slice T f y).card:ℝ)^2 ≤ C) :
    (T.card:ℝ)^2 ≤ (d:ℝ)^2*C := by
  rw [FinCount.split h,Nat.cast_sum]
  apply le_trans sq_sum_le_card_mul_sum_sq
  have hu : (∑ y ∈ S, ((FinCount.slice T f y).card:ℝ)^2) ≤ (S.card:ℝ)*C := by
    simpa using sum_le_card_nsmul _ _ _ hb
  apply le_trans (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _))
  rw [← mul_assoc,← sq]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hd) 2) hc

def allFrames (J : Reln W) := univ.filter fun t : Low.Frame W => ∀ a, t a ∈ rows (rev J)

theorem frames_bound : (allFrames J).card ≤ order (rev J)^3 := by
  rw [order,show ∀ d : ℕ, d^3=d*(d*d) by intro; ring,← card_product,← card_product]
  apply card_le_card_of_injOn fun t => (t none,t (some false),t (some true))
  · intro t ht
    have h := (mem_filter.mp ht).2
    exact mem_product.mpr ⟨h _,mem_product.mpr ⟨h _,h _⟩⟩
  · intro t _ u _ he
    obtain ⟨h,h'⟩ := Prod.mk.inj he
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj h'
    funext a
    rcases a with _|(_|_) <;> assumption

theorem frame_map {t : Record W} (ht : t ∈ kept M G K J A B) : t.2 ∈ allFrames J :=
  mem_filter.mpr ⟨mem_univ _,fun a => col _ (incidence (mem_filter.mp ht).1 a).2.2⟩

theorem frame_fibre (h : Inside G J) (hH : ∀ i, deg (rev J) i ≤ H)
    (hle : B ≤ A) (hpos : 1 ≤ H) (hl : n+1=2*(m+1)) (hr : 1 ≤ r)
    (hw : Pairing.Ready m (1/r) ((H:ℝ)^2)) (F : Low.Frame W) :
    ((FinCount.slice (kept (Glue.small hn) G K J A B) Prod.snd F).card:ℝ)^2 ≤
      Low.bill H A B K r := by
  let S := FinCount.slice (kept (Glue.small hn) G K J A B) Prod.snd F
  let T := S.image Prod.fst
  have hi : Set.InjOn (Prod.fst : Record W → Low.Move W) (↑S : Set (Record W)) := by
    intro t ht u hu he
    exact Prod.ext he ((FinCount.mem.mp ht).2.trans (FinCount.mem.mp hu).2.symm)
  have he : T.card=S.card := card_image_of_injOn hi
  have ht : ∀ e ∈ T, (e,F) ∈ kept (Glue.small hn) G K J A B := by
    intro e hh
    obtain ⟨⟨t,f⟩,hf,rfl⟩ := mem_image.mp hh
    obtain ⟨hb,eq⟩ := FinCount.mem.mp hf
    subst F
    exact hb
  rw [← he]
  exact Low.local_bound (hn:=hn) (F:=F) (L:=fun a => nb (rev J) (F a))
    (fun _ hh => ⟨selected (ht _ hh),(physical h (ht _ hh)).1⟩)
    (fun _ hh => (physical h (ht _ hh)).2)
    (thin_le _ _) (thin_le _ _)
    (fun _ hh a => (in_nb _).mpr (incidence (mem_filter.mp (ht _ hh)).1 a).2.2)
    (fun _ => hH _) hle hpos hl hr hw

theorem kept_bound (h : Inside G J) (hH : ∀ i, deg (rev J) i ≤ H)
    (hle : B ≤ A) (hpos : 1 ≤ H) (hl : n+1=2*(m+1)) (hr : 1 ≤ r)
    (hw : Pairing.Ready m (1/r) ((H:ℝ)^2)) :
    ((kept (Glue.small hn) G K J A B).card:ℝ)^2 ≤ (order (rev J):ℝ)^6*Low.bill H A B K r := by
  have hb : 0 ≤ Low.bill H A B K r := by
    have : 0 ≤ r := by linarith
    unfold Low.bill
    positivity
  have hu := fibre_square (T:=kept (Glue.small hn) G K J A B) (f:=Prod.snd)
    (fun _ ht => frame_map ht) frames_bound hb (fun F _ => frame_fibre h hH hle hpos hl hr hw F)
  rw [Nat.cast_pow,← pow_mul] at hu
  exact hu

end Turaudit.Rect
