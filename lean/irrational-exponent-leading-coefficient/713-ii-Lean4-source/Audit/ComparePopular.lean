module

public import Audit.CompareScale

/-! A popular difference slice contains at least w/2 choices of the numerator, and each selected label has at least w/(2Λ) representations. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Compare
open Finset Catalog
open scoped Classical
open FinCount Transport
variable {U Z I : Type} {f : Labels U Z} {b : Bool} {p q : U × U} {x y : U}
    {S : Finset (Atom U)} {n m k : ℕ} {w : World U} {P Q R : World U → Prop}
variable [Fintype U] [Fintype Z] {Λ : ℝ} {o : U} {B : Finset U} {j : ℕ}

theorem fibre_upper {A : Finset I} {g : I → Z} {t : ℝ}
    (h : ∀ z, ((slice A g z).card:ℝ) ≤ t) : (A.card:ℝ) ≤ size Z*t := by
  rw [FinCount.split (fun x _ => mem_univ (g x)),Nat.cast_sum]
  have hh := sum_le_sum (s:=(univ : Finset Z)) fun z _ => h z
  simpa only [sum_const,card_univ,nsmul_eq_mul,size] using hh

theorem exceptional (A : Finset I) (g : I → Z) {t : ℝ} (ht : 0≤t) :
    ((A.filter fun x => ((slice A g (g x)).card:ℝ)<t).card:ℝ) ≤ size Z*t := by
  let B := A.filter fun x => ((slice A g (g x)).card:ℝ)<t
  apply fibre_upper (g:=g)
  intro z
  by_cases hn : (slice B g z).Nonempty
  · obtain ⟨x,hx⟩ := hn
    obtain ⟨hx,hz⟩ := FinCount.mem.mp hx
    have he := (on_filter.mp hx).2
    rw [hz] at he
    have hs : slice B g z ⊆ slice A g z :=
      fun _ hu => FinCount.mem.mpr ⟨(on_filter.mp (FinCount.mem.mp hu).1).1,(FinCount.mem.mp hu).2⟩
    exact (Nat.cast_le.mpr (card_le_card hs)).trans he.le
  · rw [show slice B g z=∅ from not_nonempty_iff_eq_empty.mp hn,card_empty,Nat.cast_zero]
    exact ht

def popular (f : Labels U Z) (Λ : ℝ) :=
  univ.filter fun p => many U Λ ≤ ((slice univ (f false) (f false p)).card:ℝ)

theorem Scale.popular (h : Scale f Λ) : (size U)^2/2 ≤ ((Compare.popular f Λ).card:ℝ) := by
  have he := exceptional univ (f false) h.many_pos.le
  have hx : size Z*many U Λ ≤ (size U)^2/2 := by
    apply (mul_le_mul_of_nonneg_right h.count h.many_pos.le).trans_eq
    have hh := h.positive
    unfold many
    field_simp
  let Q := fun p => many U Λ ≤ ((slice univ (f false) (f false p)).card:ℝ)
  have ht := card_filter_add_card_filter_not (s:=univ) Q
  have ht' := congrArg (Nat.cast (R:=ℝ)) ht
  simp only [Q,not_le,Nat.cast_add,card_univ,Fintype.card_prod,Nat.cast_mul] at ht'
  unfold Compare.popular
  have hc : (size U)^2=(Fintype.card U:ℝ)*Fintype.card U := sq _
  linarith only [he,hx,ht',hc]

structure Base (f : Labels U Z) (Λ : ℝ) (o : U) (B : Finset U) : Prop where
  large : size U/2 ≤ (B.card:ℝ)
  popular : ∀ x∈B, many U Λ ≤ ((slice univ (f false) (f false (x,o))).card:ℝ)

theorem Scale.base (h : Scale f Λ) : ∃ o B, Base f Λ o B := by
  have hv : (univ : Finset U).Nonempty := by
    have := h.nonempty
    exact univ_nonempty
  obtain ⟨o,_,hh⟩ := average (S:=Compare.popular f Λ) (fun p _ => mem_univ p.2) hv
  let S := slice (Compare.popular f Λ) Prod.snd o
  have hi : Set.InjOn Prod.fst (S : Set (U × U)) :=
    fun _ hx _ hy he => Prod.ext he ((FinCount.mem.mp hx).2.trans (FinCount.mem.mp hy).2.symm)
  refine ⟨o,S.image Prod.fst,?_,?_⟩
  · rw [card_image_iff.mpr hi]
    have hx : ((Compare.popular f Λ).card:ℝ) ≤ size U*S.card := by
      rw [card_univ] at hh
      unfold size S
      exact_mod_cast hh
    apply (mul_le_mul_iff_right₀ h.pos).mp
    linarith only [h.popular,hx]
  · intro x hx
    obtain ⟨⟨v,w⟩,hv,rfl⟩ := on_image.mp hx
    obtain ⟨hc,rfl⟩ := FinCount.mem.mp hv
    exact (on_filter.mp hc).2

end Turaudit.Compare
