module

public import Audit.HighScale

/-! Count the cost of all blocked rows in the original pairing graph. The threshold is divided out before comparison with the pair count. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.High
open Finset SimpleGraph Pairing Cubic Rect Real Filter PowScale
open scoped Classical
variable {W : Type*} [Fintype W] {D : Board W W} {G : SimpleGraph W} {T : Finset (Edge W W)}
    {K n B j : ℕ} {hn : R0.Legal n} {Γ : Finset (Square W)} {L : W → W → Finset (W × W)}

theorem obstruct_cost (h : Source D T Γ L B) (hl : ∀ e ∈ T, Legal D e)
    {u : ℝ} (hu : 0<u)
    (hc : (8*j:ℕ)*(Γ.card*(D.d:ℝ)*(K+2)*(B*(D.p:ℝ))^2)/u < T.card) :
    8*j*(obstruct hn G K D T ⌊u⌋₊).card ≤ T.card := by
  let U := obstruct hn G K D T ⌊u⌋₊
  have hm : U ⊆ T := (filter_subset _ _).trans (filter_subset _ _)
  have hb := blocked (hn:=hn) (G:=G) (K:=K) (H:=⌊u⌋₊) h hl hm (fun _ he =>
    ⟨(mem_filter.mp (mem_filter.mp he).1).2,(mem_filter.mp he).2⟩)
  have hl' : 8*j*U.card*(⌊u⌋₊+1) ≤ 8*j*(Γ.card*D.d*(K+2)*(B*D.p)^2) := by
    rw [mul_assoc _ U.card]
    exact Nat.mul_le_mul_left _ (hb.trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))))
  have hh : ((8*j*U.card:ℕ):ℝ)*u < T.card*u := by
    apply lt_of_le_of_lt _ ((div_lt_iff₀ hu).mp hc)
    apply le_trans (mul_le_mul_of_nonneg_left (Nat.lt_floor_add_one u).le (Nat.cast_nonneg _))
    exact_mod_cast hl'
  exact (Nat.cast_le.mp ((mul_lt_mul_iff_left₀ hu).mp hh).le)

variable {X : ℕ → Type*} [∀ i, Fintype (X i)] {b : Base} {a K b₀ : ℕ → ℕ}
    {r s κ e g f : ℝ} {G' : ∀ i, SimpleGraph (X i)}
    {D' : ∀ i, Board (X i) (X i)} {T' : ∀ i, Finset (Edge (X i) (X i))}
    {Γ' : ∀ i, Finset (Square (X i))} {L' : ∀ i, X i → X i → Finset (X i × X i)}

structure Expense (b : Base) (D : ∀ i, Board (X i) (X i)) (T : ∀ i, Finset (Edge (X i) (X i)))
    (Γ : ∀ i, Finset (Square (X i))) (L : ∀ i, X i → X i → Finset (X i × X i))
    (B : ℕ → ℕ) (κ e g : ℝ) : Prop where
  size : AtMost b (fun i => (Γ i).card) (4+κ)
  choices : AtMost b (fun i => B i) (1+κ+e)
  pairs : AtLeast b (fun i => (T i).card) (Large.pairs κ e g)
  source : ∀ᶠ i in atTop, Source (D i) (T i) (Γ i) (L i) (B i)

theorem few_blocked (ha : ∀ i, R0.Legal (a i))
    (h : Expense b D' T' Γ' L' b₀ κ e g) (hp : Large.Range r s κ e g)
    (hl : ∀ᶠ i in atTop, ∀ E ∈ T' i, Legal (D' i) E)
    (hb : AtMost b (fun i => ((K i+2:ℕ):ℝ)) 0)
    (hd : AtMost b (fun i => (D' i).d) r) (hc : AtMost b (fun i => (D' i).p) s)
    (hf : Large.sigma r s κ < f) (j : ℕ) :
    ∀ᶠ i in atTop, 8*j*(obstruct (ha i) (G' i) (K i) (D' i) (T' i) ⌊b.N i^f⌋₊).card ≤ (T' i).card := by
  have hu := ((constant b ((8*j:ℕ):ℝ) (Nat.cast_nonneg _)).mul
    (((h.size.mul hd).mul hb).mul (h.choices.mul hc).sq)).div_power f
  obtain ⟨h₁,h₂⟩ := Large.blocked hp hf
  have he := hu.lt h.pairs (by linarith)
  filter_upwards [he,h.source,hl,b.pos] with i hi hs hl' hw
  apply obstruct_cost hs hl' (rpow_pos_of_pos hw f)
  simpa only [Nat.cast_add,Nat.cast_ofNat] using hi

end Turaudit.High
