module

public import Audit.RectBudget

/-! A uniform second moment derived at the same indices and on the same boards as the critical pairing argument. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Rect
open Finset SimpleGraph Real Filter PowScale
open scoped Classical
variable {W P L : Type*} [Fintype W] [Fintype P] [Fintype L]
  {G : SimpleGraph W} {J : Reln W} {n : ℕ}

theorem Inside.degree (hh : Inside G J) (x : W) : deg J x ≤ G.degree x := by
  rw [← G.card_neighborFinset_eq_degree]
  exact card_le_card fun i hi => (G.mem_neighborFinset _ _).mpr (hh.adj _ _ ((in_nb _).mp hi))

structure Host (hn : R0.Legal n) (F : P → L → Prop) (G : SimpleGraph W)
    (D : Pairing.Board W W) (C m R : ℕ) : Prop where
  ht : Nonempty (Glue.Edge F)
  len : n+1=2*(m+1)
  inside : Inside G (tableOf D)
  free : (Glue.final (Glue.triple (Glue.small hn)) F).Free G
  cube : PairCubic G C
  degree : ∀ x, G.degree x ≤ R

theorem Host.uniform {hn : R0.Legal n} {F : P → L → Prop} {D : Pairing.Board W W}
    {C m R : ℕ} {s : Scale} (hh : Host hn F G D C m R)
    (hb : Budget s (Fintype.card W) (Glue.avoidSize (Glue.small hn) F) C m)
    (hd : Up s R (1+s.ε)) :
    ∀ V : Finset W, (V.card:ℝ) ≤ s.N^(2/3+10*s.ε) →
      (∑ x, (((V.filter fun i => i ∈ D.N x).card:ℝ))^2) ≤ s.N^(2-10*s.ε) := by
  have hi := assemble hh.ht.some hh.len hh.inside hh.free hh.cube hb
    (fun x => hd.sub ((hh.inside.degree x).trans (hh.degree x)))
    (fun i => hd.sub ((hh.inside.dual.degree i).trans (hh.degree i)))
  exact fun V hv => (small_set hi V ⟨hv⟩).le

section
variable {X E Y : ℕ → Type*} [∀ i, Fintype (X i)] [∀ i, Fintype (E i)] [∀ i, Fintype (Y i)]
  {b : Base} {a m C R : ℕ → ℕ} (ha : ∀ i, R0.Legal (a i))
  (F : ∀ i, E i → Y i → Prop) (G : ∀ i, SimpleGraph (X i)) (D : ∀ i, Pairing.Board (X i) (X i))

def blockSize (i : ℕ) := Glue.avoidSize (Glue.small (ha i)) (F i)

theorem uniform (hh : ∀ᶠ i in atTop, Host (ha i) (F i) (G i) (D i) (C i) (m i) (R i))
    (hl : Darts.Length b m) (hu : AtMost b (fun i => Fintype.card (X i)) 2)
    (hb : AtMost b (fun i => ((4*blockSize ha F i+2:ℕ):ℝ)) 0)
    (hcol : AtMost b (fun i => ((8:ℝ)^(4*blockSize ha F i+7))^2) 0)
    (hc : AtMost b (fun i => C i) 0) (hr : AtMost b (fun i => R i) 1) :
    Pairing.uniformMoment b D := by
  intro ω hw
  have he := error_pos
  refine ⟨10*smallError,by positivity,?_⟩
  filter_upwards [budgets hl hu hb hcol hc,hh,hr.bound smallError he,
    (tendsto_order.mp hw).2 (10*smallError) (by positivity)] with i hbu hhost hR hω
  obtain ⟨s,hs,ht,hb'⟩ := hbu
  intro V hv
  have hr' : Up s (R i) (1+s.ε) := ⟨by rw [hs,ht]; exact hR⟩
  have hh' := hhost.uniform hb' hr' V
  rw [← hs] at hv ⊢
  rw [ht] at hh'
  exact hh' (hv.trans (rpow_le_rpow_of_exponent_le s.one.le (by linarith)))
end

end Turaudit.Rect
