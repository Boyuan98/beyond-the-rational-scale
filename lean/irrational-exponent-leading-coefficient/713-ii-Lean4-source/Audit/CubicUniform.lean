module

public import Audit.CubicDegrees
public import Audit.NoPairs

/-! Unconditional local moments inside the physical counterexample sequence. Only explicit size budgets remain in the small-set estimate. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Cubic
open Finset SimpleGraph Rect Filter PowScale
open scoped Classical
variable {X E Y : ℕ → Type*} [∀ i, Fintype (X i)] [∀ i, Fintype (E i)] [∀ i, Fintype (Y i)]
    {b : Base} {a m R : ℕ → ℕ}
    (ha : ∀ i, R0.Legal (a i)) (F : ∀ i, E i → Y i → Prop)
    (G : ∀ i, SimpleGraph (X i)) (D : ∀ i, Pairing.Board (X i) (X i))

structure Physical (b : Base) (m R : ℕ → ℕ) : Prop where
  valid : ∀ᶠ i in atTop, Nonempty (Glue.Edge (F i)) ∧ a i+1=2*(m i+1) ∧
    Inside (G i) (tableOf (D i)) ∧
    (Glue.final (Glue.triple (Glue.small (ha i))) (F i)).Free (G i) ∧
    (∀ x, (G i).degree x ≤ R i)
  len : Darts.Length b m
  size : AtMost b (fun i => Fintype.card (X i)) 2
  blocks : AtMost b (fun i => ((4*blockSize ha F i+2:ℕ):ℝ)) 0
  colours : AtMost b (fun i => ((8:ℝ)^(4*blockSize ha F i+7))^2) 0
  constants : AtMost b (fun i => bound (a i) (blockSize ha F i)) 0
  degrees : AtMost b (fun i => R i) 1

theorem moment (h : Physical ha F G D b m R) : Pairing.uniformMoment b D := by
  apply Rect.uniform ha F G D _ h.len h.size h.blocks h.colours h.constants h.degrees
  filter_upwards [h.valid] with i hh
  obtain ⟨he,hl,hi,hf,hd⟩ := hh
  exact ⟨he,hl,hi,hf,local_pairs he.some hf,hd⟩

variable (T : ∀ i, Finset (Pairing.Edge (X i) (X i))) (K g : ℕ → ℕ)

structure Candidates (b : Base) (r s κ e d : ℝ) : Prop where
  range : Large.Range r s κ e d
  u : AtMost b (fun i => (D i).u) 1
  shared : AtMost b (fun i => (D i).d) r
  points : AtMost b (fun i => (D i).p) s
  pairs : AtLeast b (fun i => (T i).card) (Large.pairs κ e d)
  legal : ∀ᶠ i in atTop, ∀ E ∈ T i, Pairing.Legal (D i) E
  rich : ∀ f : ℝ, Large.sigma r s κ < f → f ≠ s → Pairing.keepAt b D T f
  small : AtMost b (fun i => K i) (Large.cap r κ e)
  deg : AtMost b (fun i => g i) d
  bounds : ∀ᶠ i in atTop, ∀ E ∈ T i, Pairing.costs (D i) (K i) E ∧ Pairing.orient (D i) (g i) E

theorem impossible {r s κ e d : ℝ} (h : Physical ha F G D b m R)
    (u : Candidates D T K g b r s κ e d)
    (hc : ∀ᶠ i in atTop, Pairing.Guarded (D i) (T i) (G i) (4*blockSize ha F i) (2*(m i+1))) :
    False := by
  exact Pairing.impossible b D T G K g m (fun i => 4*blockSize ha F i)
    (r:=r) (s:=s) (κ:=κ) (e:=e) (G:=d)
    ⟨⟨u.range,h.size,u.u,u.shared,u.points,u.pairs,u.legal,u.rich,fun _ => moment ha F G D h⟩,
      u.small,u.deg,u.bounds⟩ h.len hc

end Turaudit.Cubic
