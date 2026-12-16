module

public import Audit.ReadoutDigits

/-! Two separate digit tests and four eigenvalue tests transfer injectivity. The resulting estimate is for the prime characteristic, even when the recovered fixed field is not prime. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Readout
open Finset Local Module
open scoped Classical
variable {L : Type} [Field L] {k b n : ℕ} {σ : L ≃+* L} {g z x y u v : L}
variable {t : Table L}
variable (hc : Accepts k t b) (hb : 1000≤b)
open PlaneField
variable [Fintype L]

def required (k : ℕ) := 1000+10*bound k+10*C k

theorem floor_budget {k b : ℕ} (h : required k≤b) : 1000≤b := by
  unfold required at h
  omega

theorem collision {a c : Spectrum t.σ × Spectrum t.σ × Fin (bound k)}
    (h : encode hc hb a=encode hc hb c) : Proves k t (180+4*bound k)
      (fun p => p.v (root t.σ a.1)=p.v (root t.σ c.1) ∧
        p.v (root t.σ a.2.1)=p.v (root t.σ c.2.1) ∧ a.2.2=c.2.2) := by
  have hz := ((encode_read hc hb a).both (encode_read hc hb c)).both
    (((eigen k (root_eigen a.1)).both (eigen k (root_eigen a.2.1))).both
      ((eigen k (root_eigen c.1)).both (eigen k (root_eigen c.2.1))))
  apply (hz.weaken (v:=180+4*bound k) (by omega)).map
  intro p hh
  exact p.lab.order.encode _ _ _ _ _ _ hh.2.1.1 hh.2.1.2 hh.2.2.1 hh.2.2.2
    (hh.1.1.symm.trans ((congrArg p.v h).trans hh.1.2))

theorem injective (hs : required k≤b) : Function.Injective (encode hc hb) := by
  intro a c he
  have h := collision hc hb he
  unfold required at hs
  obtain ⟨p,_,_,hi⟩ := h.realize hc (by omega)
  have h₁ := (fields k t).reflect hc (h.map fun _ h => h.1) (by omega)
  have h₂ := (fields k t).reflect hc (h.map fun _ h => h.2.1) (by omega)
  exact Prod.ext (root_inj _ h₁) (Prod.ext (root_inj _ h₂) hi)

include hc in
theorem prime_bound (hs : required k≤b) :
    bound k*(Fintype.card (Spectrum t.σ))^2 ≤ ringChar L :=
  Reading.char_size (CharP.char_is_prime L (ringChar L)).pos (rules hc (floor_budget hs))
    (spectrum_ne (regular hc (floor_budget hs))) (injective hc (floor_budget hs) hs)

end Turaudit.Readout
