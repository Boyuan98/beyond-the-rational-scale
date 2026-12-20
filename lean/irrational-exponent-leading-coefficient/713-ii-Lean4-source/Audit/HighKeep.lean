module

public import Audit.HighExpense

/-! The complete reversal estimate is eventual for every fixed loss multiplier. Passing to three quarters is used only when connecting to the final walk. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.High
open Finset SimpleGraph Pairing Cubic Rect Real Filter PowScale
open scoped Classical
theorem distinct_of_paint {W : Type*} {C : Paint W W} {E : Edge W W} (h : Painted C E) :
    distinct (revTrip E) := by
  have h₀ (b : Bool) : E.wit b ≠ E.c := by
    intro he
    have hc : C.col E.c=Colour.Role.third := h.br none
    have hw := h.wr b
    rw [he,hc] at hw
    contradiction
  exact ⟨h.wit.ne (by decide : false ≠ true),h₀ false,h₀ true⟩

variable {X E Y : ℕ → Type*} [∀ i, Fintype (X i)] [∀ i, Fintype (E i)] [∀ i, Fintype (Y i)]
    {b : Base} {n m R : ℕ → ℕ}
    (hn : ∀ i, R0.Legal (n i)) (F : ∀ i, E i → Y i → Prop)
    (G : ∀ i, SimpleGraph (X i)) (D : ∀ i, Board (X i) (X i))
    (T : ∀ i, Finset (Edge (X i) (X i))) {r s κ e g a t f : ℝ}

structure Records (b : Base) (r s κ e g t a : ℝ) : Prop where
  params : Exponents r s κ e g t a
  legal : ∀ᶠ i in atTop, ∀ u ∈ T i, Legal (D i) u
  side : ∀ᶠ i in atTop, ∀ v, ∀ x ∈ (D i).N v, ∀ y ∈ (D i).N v, ¬(G i).Adj x y
  cycles : ∃ (Γ : ∀ i, Finset (Square (X i))) (L : ∀ i, X i → X i → Finset (X i × X i))
    (B : ℕ → ℕ), Expense b D T Γ L B κ e g
  panels : ∃ (Z : ∀ i, Finset (Edge (X i) (X i))) (P d w : ℕ → ℕ), Ranges b D P d t r a s ∧
    ∀ᶠ i in atTop, Survey (D i) (T i) (Z i) (P i) (d i) (w i)

theorem vanishes (h : Physical hn F G D b m R) (u : Records G D T b r s κ e g t a)
    (ht : ∀ᶠ i in atTop, ∀ E ∈ T i, distinct (revTrip E))
    (hf : Large.sigma r s κ < f) (hne : f ≠ s) (j : ℕ) :
    ∀ᶠ i in atTop, 4*j*(bad (D i) (T i) ⌊b.N i^f⌋₊).card ≤ (T i).card := by
  obtain ⟨Z,P,d,w,hr,hp⟩ := u.panels
  rcases lt_or_gt_of_ne hne with hfs|hfs
  · obtain ⟨ε,he,h₀,hm⟩ := margins u.params hf hfs
    obtain ⟨Γ,L,B,hc⟩ := u.cycles
    have hb := few_blocked (G':=G) (K:=fun i => 4*blockSize hn F i) hn hc
      u.params.range u.legal h.blocks hr.shared hr.lines hf j
    filter_upwards [Rich.setups hn F G D h he h₀,scales hr he j,h.valid,u.legal,
      u.side,ht,hp,hb] with i hs hz hv hl hi ht' hq hb'
    obtain ⟨x,hx,hε,hs⟩ := hs
    obtain ⟨hi',_,hg,hf',_⟩ := hv
    rw [← hx] at hb' ⊢
    exact few hi'.some hf' hg hl hi ht' (hm x hε) hs hq (hz x hx hε) hb'
  · filter_upwards [hr.lines.strict hfs,u.legal] with i hp' hl
    rw [bounded hl (Nat.le_floor hp'),mul_zero]
    exact Nat.zero_le _

theorem keep (h : Physical hn F G D b m R) (u : Records G D T b r s κ e g t a)
    (ht : ∀ᶠ i in atTop, ∀ E ∈ T i, distinct (revTrip E))
    (hf : Large.sigma r s κ < f) (hne : f ≠ s) : keepAt b D T f := by
  filter_upwards [vanishes hn F G D T h u ht hf hne 1] with i h₁
  have hh := card_filter_add_card_filter_not (s:=T i) (Truncated (D i) ⌊b.N i^f⌋₊)
  have he : bad (D i) (T i) ⌊b.N i^f⌋₊ =
      (T i).filter fun E => ¬Truncated (D i) ⌊b.N i^f⌋₊ E := by
    unfold bad busy
    congr 1
  rw [he] at h₁
  unfold limited
  omega

end Turaudit.High
