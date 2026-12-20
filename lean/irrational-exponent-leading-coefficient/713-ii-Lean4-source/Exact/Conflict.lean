module

public import Exact.Reindex

/-! Two views of the same subgraph, with the same labels on opposite shores, are incompatible at every fixed positive density. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Exact
open SimpleGraph Finset Matrix Vectors PlaneModel Filter Real
open scoped Classical

set_option exponentiation.threshold 50000
variable {u v : ℝ} {k n B b : ℕ} {Y : Condition k}
namespace View
open Shore

def Conflict (k B n : ℕ) (u v : ℝ) (Y : Condition k) (b : ℕ) (d : Bool) : Prop :=
  ∀ (w : ℕ) (H : SimpleGraph (Fin w)) (Z : Fin w → Prop) (f : Fin w ↪ Fin n),
   CleanHost (test Y b) k 2 n (v*degree k n) H →
   ∀ (G G' : SimpleGraph (Fin n)) (S T S' T' : Finset (Fin n)),
     View k B n u G S T d → View k B n u G' S' T' d →
     Inside H Z f G S T → Inside H (fun x => ¬ Z x) f G' S' T' → False

theorem clash (hk : 10^40<k) (hu : 0<u) (hv : 0<v) (hs : Strong Y b B) :
    ∀ᶠ n : ℕ in atTop, Conflict k B n u v Y b false := by
  filter_upwards [Shore.exclude hk hu hv hs] with n hn
  intro w H Z f hh G G' S T S' T' A A' e e'
  obtain ⟨_,a,ha,hp,_⟩ := A.direct rfl
  obtain ⟨_,c,hc,_,hl⟩ := A'.direct rfl
  have ha' : 1≤a := by
    by_contra! h
    have hq := Fintype.card_pos (α:=A.R)
    rw [ha,show a=0 by omega,zero_pow (by omega : k≠0)] at hq
    omega
  have hx : (a:ℝ)^k ≤ fieldMax k n u := by rw [← Nat.cast_pow,←ha]; exact A.scale
  have hy : (c:ℝ)^k ≤ fieldMax k n u := by rw [← Nat.cast_pow,←hc]; exact A'.scale
  exact hn w H Z e.split hh _ _ (A.drawing e) (A'.drawing e') a c ha' hx hy
    (A.points e hp) (fun L hL => A'.lines e' hl L (fun x hx' => not_not.mpr (hL x hx')))

theorem collision (hk : 10^40<k) (hu : 0<u) (hv : 0<v) (hs : Strong Y b B) :
    ∀ᶠ n : ℕ in atTop, ∀ d, Conflict k B n u v Y b d := by
  filter_upwards [clash hk hu hv hs] with n hn
  intro d
  cases d
  · exact hn
  intro w H Z f hh G G' S T S' T' A A' e e'
  exact hn w H (fun x => ¬Z x) f hh G G' T S T' S' A.flip A'.flip e.flip e'.flip

end View
end Turaudit.Exact
