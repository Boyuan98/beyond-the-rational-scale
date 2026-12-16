module

public import Audit.HighKeep

/-! Eliminate the entire rich-triple input to the original walk, including the critical regime. Only pre-reversal data are required. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.High
open Finset SimpleGraph Pairing Cubic Rect Real Filter PowScale
open scoped Classical
variable {X E Y : ℕ → Type*} [∀ i, Fintype (X i)] [∀ i, Fintype (E i)] [∀ i, Fintype (Y i)]
    {b : Base} {n m R : ℕ → ℕ}
    (hn : ∀ i, R0.Legal (n i)) (F : ∀ i, E i → Y i → Prop)
    (G : ∀ i, SimpleGraph (X i)) (D : ∀ i, Board (X i) (X i))
    (T : ∀ i, Finset (Edge (X i) (X i))) {r s κ e g a t f : ℝ}
variable {K d : ℕ → ℕ}

theorem impossible (h : Physical hn F G D b m R) (u : Records G D T b r s κ e g t a)
    (hv : AtMost b (fun i => (D i).u) 1)
    (hk : AtMost b (fun i => K i) (Large.cap r κ e)) (hd : AtMost b (fun i => d i) g)
    (hc : ∀ᶠ i in atTop, ∀ E ∈ T i, costs (D i) (K i) E ∧ orient (D i) (d i) E)
    (hp : ∀ᶠ i in atTop, Guarded (D i) (T i) (G i) (4*blockSize hn F i) (2*(m i+1))) :
    False := by
  have ht : ∀ᶠ i in atTop, ∀ E ∈ T i, distinct (revTrip E) := by
    filter_upwards [hp] with i hi
    obtain ⟨_,_,_,_,_,_,_,h₀⟩ := hi
    exact fun E hE => distinct_of_paint (h₀ E hE).1
  obtain ⟨_,_,_,_,hs,_⟩ := u.panels
  obtain ⟨_,_,_,he⟩ := u.cycles
  exact Cubic.impossible hn F G D T K d (r:=r) (s:=s) (κ:=κ) (e:=e) (d:=g) h
    ⟨u.params.range,hv,hs.shared,hs.lines,he.pairs,u.legal,fun _ => keep hn F G D T h u ht,hk,hd,hc⟩ hp

end Turaudit.High
