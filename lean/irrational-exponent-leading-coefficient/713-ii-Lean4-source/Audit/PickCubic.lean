module

public import Audit.PickCode

/-! Use the local third moment to count high triples together with their witness. Only the first two base points and the remaining menu entry still need to be chosen. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Pick
open Finset SimpleGraph Cubic Rect Steps High Pairing
open scoped Classical
variable {W : Type*} [Fintype W] {D : Board W W} {G : SimpleGraph W} {A : Finset (W × W)}
    {Γ : Finset (Square W)} {L : W → W → Finset (W × W)}
    {B g q K n : ℕ} {v i : W} {hn : R0.Legal n}
variable {S : Finset (Step W)} {a b : Option Bool} {H : ℕ}

def high (J : Reln W) (H : ℕ) := choices
  (univ.filter fun p => H<(Cubic.fibre J p).card) (Cubic.fibre J)

theorem high_bound (J : Reln W) (H : ℕ) :
    (high J H).card*(H+1)^2 ≤ third J := by
  rw [high,card_choices,sum_mul]
  calc
    _ ≤ ∑ p ∈ univ.filter (fun p => H<(Cubic.fibre J p).card), (Cubic.fibre J p).card^3 := by
      apply sum_le_sum
      intro p hp
      have hh : H+1≤(Cubic.fibre J p).card := (mem_filter.mp hp).2
      rw [pow_succ' _ 2]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hh _)
    _ ≤ _ := sum_le_sum_of_subset (subset_univ _)

def costly (D : Board W W) (H : ℕ) (a b : Option Bool) (u : Step W) :=
  a≠b ∧ H<(D.N u.q.v ∩ D.N (segment u a) ∩ D.N (segment u b)).card

theorem single (h : Menus D Γ L B g A q) (hu : ∀ u ∈ S, Action L u ∧ Safe hn G K u)
    (a b : Option Bool) (H : ℕ) :
    (S.filter (costly D H a b)).card ≤ (high (tableOf D) H).card*(D.d^2*B) := by
  by_cases hab : a=b
  · unfold costly
    simp [hab]
  obtain ⟨c,hc⟩ := third_position hab
  apply FinCount.upper (f:=fun u => (header u a b,u.i))
  · intro u he
    obtain ⟨he,_,hh⟩ := mem_filter.mp he
    obtain ⟨hx,hy⟩ := hu _ he
    have hd : distinct (header u a b) := row_triple h hx hy _ _ hab
    refine mem_choices.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,membership h hx hy hab⟩
    rw [fibre_eq hd]
    exact hh
  · rintro ⟨p,i⟩ _
    let T := FinCount.slice (S.filter (costly D H a b)) (fun u => (header u a b,u.i)) (p,i)
    rcases T.eq_empty_or_nonempty with he|⟨u,hu'⟩
    · change T.card ≤ _
      rw [he,card_empty]
      exact Nat.zero_le _
    obtain ⟨h₀,he⟩ := FinCount.mem.mp hu'
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    have hi := (extends_at (a:=a) (b:=b) (c:=c) h (hu _ (mem_filter.mp h₀).1).1).2
    apply le_trans _ hi
    apply card_le_card_of_injOn (tail a b c)
    · intro t ht
      obtain ⟨ht,he⟩ := FinCount.mem.mp ht
      obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
      rw [← h₁,← h₂]
      exact (extends_at h (hu _ (mem_filter.mp ht).1).1).1
    · intro t ht v hv he
      obtain ⟨h₁,h₂⟩ := Prod.mk.inj ((FinCount.mem.mp ht).2.trans (FinCount.mem.mp hv).2.symm)
      exact recover hc h₁ h₂ he

def lost (D : Board W W) (S : Finset (Step W)) (H : ℕ) :=
  S.filter fun u => ¬Narrow D H u

theorem discarded (h : Menus D Γ L B g A q) (hu : ∀ u ∈ S, Action L u ∧ Safe hn G K u)
    (H : ℕ) : (lost D S H).card*(H+1)^2 ≤ 9*third (tableOf D)*(D.d^2*B) := by
  let V := (univ : Finset (Option Bool × Option Bool))
  let L := fun t : Option Bool × Option Bool => S.filter (costly D H t.1 t.2)
  have hs : lost D S H ⊆ V.biUnion L := by
    intro u he
    obtain ⟨ht,hn⟩ := mem_filter.mp he
    unfold Narrow at hn
    push Not at hn
    obtain ⟨a,b,hn,hc⟩ := hn
    exact mem_biUnion.mpr ⟨(a,b),mem_univ _,mem_filter.mpr ⟨ht,hn,hc⟩⟩
  have hv : V.card=9 := by simp [V]
  have hc := (card_le_card hs).trans ((card_biUnion_le).trans
    (sum_le_card_nsmul V (fun z => (L z).card) _ (fun z _ => single h hu z.1 z.2 H)))
  rw [hv,smul_eq_mul] at hc
  apply le_trans (Nat.mul_le_mul_right _ hc)
  calc
    _ = 9*((high (tableOf D) H).card*(H+1)^2)*(D.d^2*B) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (high_bound _ _))

end Turaudit.Pick
