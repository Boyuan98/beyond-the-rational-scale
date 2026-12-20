module

public import Audit.RichPeak

/-! Deterministic substitute for the two independent row selections in §14.4. Bad rows can vary with the original triple. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Rich
open Finset SimpleGraph Cubic
open scoped Classical
variable {W : Type*} {T : Finset (Tri W)} {P d r p s M : ℕ}
    {G : SimpleGraph W} {L : W × W → Finset W}

theorem sizes {J U a b : ℕ} (hr : 0 < r) (hs : 0 < s)
    (ha : a*M ≤ 2*P*(s*(2*r))) (hb : b*M ≤ 2*P*(s*(2*r)))
    (hj : J*(s*r)^2 ≤ 2*(a*b)*U) : J*M^2 ≤ 32*P^2*U := by
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < (s*r)^2)
  calc
    _ = J*(s*r)^2*M^2 := by ring
    _ ≤ 2*(a*b)*U*M^2 := Nat.mul_le_mul_right _ hj
    _ = 2*(a*M*(b*M))*U := by ring
    _ ≤ 2*(2*P*(s*(2*r))*(2*P*(s*(2*r))))*U :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul ha hb))
    _ = _ := by ring

theorem concentrate (h : Groups T P d) (hc : Supply G L T (2*r) p)
    (ht : 0 < T.card) (hs : 0 < s) (hr : 0 < r) (hm : 0 < M)
    (hj : 4*P*s ≤ T.card) (hc' : M*d*p ≤ s*(2*r))
    (F : Tri W → Finset W) (hf : ∀ u ∈ T, (F u).card < r) :
    ∃ (x y : W) (U : Finset (Tri W)), U ⊆ T ∧ U.Nonempty ∧ x≠y ∧
      T.card*M^2 ≤ 32*P^2*U.card ∧ Groups U M d ∧
      ∀ u ∈ U, G.Adj (pt false u) x ∧ G.Adj (pt true u) y ∧ x ∉ F u ∧ y ∉ F u := by
  obtain ⟨A⟩ := cover h hc false hm hc'
  obtain ⟨B⟩ := cover h hc true hm hc'
  obtain ⟨⟨a,b⟩,_,hp⟩ := peak A B F h ht hs hr hj hf
  let U := assigned A B F (a,b)
  have hu : U ⊆ T := fun _ hh => (mem_filter.mp (mem_filter.mp hh).1).1
  have hi : ∀ u ∈ U, (a,b) ∈ options A B F u := fun _ hh => (mem_filter.mp hh).2
  have info := fun u (hh : u ∈ U) => option_info A B F (hu hh) (hi u hh)
  have hl : T.card*M^2 ≤ 32*P^2*U.card := sizes hr hs A.count B.count hp
  have hn : U.Nonempty := card_pos.mp (Nat.pos_of_mul_pos_left
    ((by positivity : 0 < T.card*M^2).trans_le hl))
  obtain ⟨u₀,h₀⟩ := hn
  refine ⟨base a,base b,U,hu,⟨u₀,h₀⟩,(info _ h₀).2.2.2.2.2.2.2,hl,⟨?_,(h.sub hu).choices⟩,?_⟩
  · rintro (_|_)
    · apply le_trans _ (A.size a)
      apply card_le_card
      intro x hx
      obtain ⟨u,h,rfl⟩ := mem_image.mp hx
      exact (info _ h).2.1
    · apply le_trans _ (B.size b)
      apply card_le_card
      intro y hy
      obtain ⟨u,h,rfl⟩ := mem_image.mp hy
      exact (info _ h).2.2.1
  · intro u hh
    obtain ⟨_,_,_,hx,hy,h₁,h₂,_⟩ := info _ hh
    exact ⟨hx,hy,h₁,h₂⟩

end Turaudit.Rich
