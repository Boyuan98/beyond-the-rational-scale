module

public import Audit.RichRare
public import Audit.RichPosition

/-! The unavailable alternative cannot support the required number of triples. The package includes the row selection, colouring, weighted pairing, and injective ordinary copy. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Rich
open Finset SimpleGraph Cubic
open scoped Classical
variable {W : Type*} [Fintype W] {T : Finset (Tri W)} {M d k R m n K r P p s : ℕ}
    {G : SimpleGraph W} {χ : W → Tint} {v : Tri W} {hn : R0.Legal n}
    {L : W × W → Finset W} {z : W}

theorem unavailable (hv : distinct v) (h : Groups T M d)
    (hp : ∀ u ∈ T, Frame hn G K v u ∧ Paint hn G K χ u)
    (ht : 0<T.card) (hc : 10*(M*d)*k ≤ T.card) (hj : 20*M^3*R ≤ T.card*k)
    (hr : 0<R) (hk : 20*R≤k)
    (hl : n+1=2*(m+1)) (hw : Pairing.Ready m (1/R) ((M:ℝ)^2)) : False := by
  obtain ⟨U,hu,hn',he,hd⟩ := prune h ht hc
  have hu' : 10*M^3*R ≤ U.card*k := by
    have hm : T.card*k ≤ 2*U.card*k := Nat.mul_le_mul_right _ (by omega)
    have h₂ : 20*M^3*R = 2*(10*M^3*R) := by ring
    rw [h₂] at hj
    rw [mul_assoc] at hm
    omega
  obtain ⟨S,hs,hloop⟩ := walk (h.sub hu) hd hr hk (card_pos.mpr hn') hu'
    (fun _ he => tag_separation (fun u hc => (hp _ (hu hc)).2) he) hw
  rw [← hl] at hloop
  exact no_loop hv hs (fun _ he => hp _ (hu he)) hloop

theorem forcing (h : Groups T P d) (hc : Supply G L T (2*r) p)
    (ht : 0 < T.card) (hs : 0 < s) (hm : 0 < M)
    (hj : 4*P*s ≤ T.card) (hc' : M*d*p ≤ s*(2*r)) (hb : K+2 ≤ r) (hq : demand n K ≤ 2*r)
    (hr : ∀ u ∈ T, Root hn G K z u)
    (h₁ : 320*4^(K+3)*P^2*d*k ≤ T.card*M)
    (h₂ : 640*4^(K+3)*P^2*M*R ≤ T.card*k)
    (hR : 0<R) (hk : 20*R≤k)
    (hl : n+1=2*(m+1)) (hw : Pairing.Ready m (1/R) ((M:ℝ)^2)) : False := by
  obtain ⟨v,χ,U,hv,_,he,hg,hp⟩ := concentrated h hc ht hs hm hj hc' hb hq hr
  have hn' : 0 < U.card := by
    by_contra! ha
    rw [Nat.eq_zero_of_le_zero ha,zero_mul,mul_zero] at he
    exact (not_lt_of_ge he) (by positivity)
  have hP : 0<P := by
    by_contra! ha
    rw [Nat.eq_zero_of_le_zero ha] at he
    simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,zero_mul] at he
    exact (not_lt_of_ge he) (by positivity)
  have hd : 0 < 32*P^2*4^(K+3) := by positivity
  apply unavailable hv hg hp hn' _ _ hR hk hl hw
  · apply Nat.le_of_mul_le_mul_left _ hd
    calc
      _ = 320*4^(K+3)*P^2*d*k*M := by ring
      _ ≤ T.card*M*M := Nat.mul_le_mul_right _ h₁
      _ = T.card*M^2 := by ring
      _ ≤ _ := he
      _ = _ := by ring
  · apply Nat.le_of_mul_le_mul_left _ hd
    calc
      _ = 640*4^(K+3)*P^2*M*R*M^2 := by ring
      _ ≤ T.card*k*M^2 := Nat.mul_le_mul_right _ h₂
      _ = T.card*M^2*k := by ring
      _ ≤ 32*P^2*(U.card*4^(K+3))*k := Nat.mul_le_mul_right _ he
      _ = _ := by ring

end Turaudit.Rich
