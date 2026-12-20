module

public import Audit.PickRegion

/-! Finite costs of active incidences, local degrees and menu sizes. No asymptotic relation between their exponents is used here. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Pick
open Finset SimpleGraph Cubic Rect Steps High Pairing
open scoped Classical
variable {W : Type*} [Fintype W] {D : Board W W} {G : SimpleGraph W} {A : Finset (W × W)}
    {Γ : Finset (Square W)} {L : W → W → Finset (W × W)}
    {B g q K n : ℕ} {v i : W} {hn : R0.Legal n}
variable {T U : Finset (Square W)} {c z : W}

theorem Region.total (h : Region D Γ T B g) : T.card ≤ B*(active T).card := by
  rw [mul_comm]
  let M := fun p : W × W => fan T p.1 p.2
  have hh : (choices (active T) M).card ≤ (active T).card*B :=
    choices_le fun _ _ => h.card _ _
  apply le_trans _ hh
  apply card_le_card_of_injOn (fun t => (place t,item t))
  · intro t ht
    exact mem_choices.mpr ⟨mem_image_of_mem _ ht,mem_fan.mpr ht⟩
  · rintro ⟨⟨v,z⟩,i,c⟩ _ ⟨⟨v',z'⟩,i',c'⟩ _ he
    simp only [place,item,Prod.mk.injEq] at he ⊢
    aesop

theorem Region.support (h : Region D Γ T B g) :
    (active T).card ≤ Fintype.card W*D.u := by
  have hh := choices_le (S:=univ) (T:=D.N) (fun v _ => D.width v)
  rw [card_univ] at hh
  apply le_trans _ hh
  apply card_le_card
  rintro ⟨v,i⟩ hi
  exact mem_choices.mpr ⟨mem_univ _,(h.at_active hi).1⟩

theorem Region.charge (h : Region D Γ T B g) :
    (active T).card*g ≤ 2*(marks D).card := by
  let R := fun p : W × W => localRows D p.1 p.2
  have hc : (choices (active T) R).card ≤ (marks D).card := by
    apply card_le_card_of_injOn (fun p => ((p.1.1,p.2),p.1.2))
    · rintro ⟨⟨v,i⟩,z⟩ hx
      obtain ⟨ha,hr⟩ := mem_choices.mp hx
      obtain ⟨hs,hz⟩ := mem_filter.mp hr
      exact mem_choices.mpr ⟨mem_choices.mpr ⟨mem_univ _,hs⟩,
        mem_inter.mpr ⟨(h.at_active ha).1,hz⟩⟩
    · rintro ⟨⟨v,i⟩,z⟩ _ ⟨⟨v',i'⟩,z'⟩ _ he
      simp only [Prod.mk.injEq] at he ⊢
      aesop
  apply le_trans _ (Nat.mul_le_mul_left 2 hc)
  rw [card_choices,mul_sum,← smul_eq_mul,← sum_const]
  exact sum_le_sum fun _ ha => (h.at_active ha).2.2.1

theorem Region.size (h : Region D Γ T B g) (he : T.Nonempty) :
    B ≤ 2*(g*D.d) := by
  obtain ⟨⟨⟨v,z⟩,i,c⟩,ht⟩ := he
  let R := localRows D v i
  let M := fun y => D.N v ∩ D.N y
  have hc : (choices R M).card ≤ R.card*D.d :=
    choices_le fun _ hy => D.width_sel v _ (mem_filter.mp hy).1
  have hs : (fan T v i).card ≤ (choices R M).card := by
    apply card_le_card_of_injOn Prod.swap _ (Prod.swap_injective.injOn)
    rintro ⟨c,z⟩ hm
    have hh := h.corner hm
    exact mem_choices.mpr ⟨hh.at_line,mem_inter.mpr ⟨hh.second,hh.at_other.2⟩⟩
  exact (h.equal _ ht).2.trans (Nat.mul_le_mul_left _ (hs.trans (hc.trans
    (Nat.mul_le_mul_right _ (h.levels _ ht).1))))

theorem Region.height (h : Region D Γ T B g) (he : T.Nonempty)
    (hg : Inside G (tableOf D)) (hk : ∀ x, G.degree x ≤ K) : g ≤ 2*K := by
  obtain ⟨t,ht⟩ := he
  exact (h.levels _ ht).2.trans (Nat.mul_le_mul_left _ ((height_degree hg _).trans (hk _)))

end Turaudit.Pick
