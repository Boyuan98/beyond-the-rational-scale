module

public import Audit.ComparePlatform

/-! Use w as the size of the retained index set. The multiplicative allowance Λ is fixed uniformly for both tables. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Compare
open Finset Catalog
open scoped Classical
open Real Boards
variable {U Z I : Type} {f : Labels U Z} {b : Bool} {p q : U × U} {x y : U}
    {S : Finset (Atom U)} {n m k : ℕ} {w : World U} {P Q R : World U → Prop}
variable [Fintype U] [Fintype Z] {Λ : ℝ} {o : U} {B : Finset U} {j : ℕ}

def size (U : Type) [Fintype U] := (Fintype.card U:ℝ)

structure Scale (f : Labels U Z) (Λ : ℝ) : Prop where
  pos : 0 < size U
  one : 1 ≤ Λ
  count : size Z ≤ Λ*size U
  proper : Proper f

theorem Scale.positive (h : Scale f Λ) : 0<Λ := lt_of_lt_of_le zero_lt_one h.one

theorem Scale.nonempty (h : Scale f Λ) : Nonempty U :=
  Fintype.card_pos_iff.mp (show 0<Fintype.card U from by have hh := h.pos;unfold size at hh;exact_mod_cast hh)

def factor (N : ℝ) := N^(1110000*epsilon)

theorem start {D : Type} {N : ℝ} {C : Selector.Comp D} (p : Routing.Plan C N)
    (hn : Routing.Large N) (hp : Proper p.f) : Scale p.f (factor N) := by
  have hb : Routing.finalSize N ≤ size (↥p.W) := by
    unfold size
    rw [Fintype.card_coe]
    exact p.big
  have hf : 1≤factor N := one_le_rpow hn.one.le (by norm_num [epsilon])
  refine ⟨(rpow_pos_of_pos hn.pos _).trans_le hb,hf,?_,hp⟩
  apply (Routing.name_size hn).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left hb (zero_le_one.trans hf))
  unfold factor Routing.finalSize
  rw [←rpow_add hn.pos]
  exact rpow_le_rpow_of_exponent_le hn.one.le (by norm_num [epsilon])

theorem start_host {W : Type} [Fintype W] {G : SimpleGraph W}
    {s : UnitScale} {q K : ℕ} {T : Tables s G q} {N h : ℝ} {C : Set Model}
    {p : Routing.Plan (Routing.comp T K N) N} (hp : Platform C m p h) (hm : 8≤m) :
    Scale p.f (factor N) := start p hp.ambient.large ((initial hp (n:=2) hm).proper le_rfl)

def many (U : Type) [Fintype U] (Λ : ℝ) := size U/(2*Λ)
def small (U : Type) [Fintype U] (Λ : ℝ) := size U/(16*Λ)

theorem Scale.many_pos (h : Scale f Λ) : 0<many U Λ :=
  div_pos h.pos (mul_pos (by norm_num) h.positive)

theorem Scale.small_pos (h : Scale f Λ) : 0<small U Λ :=
  div_pos h.pos (mul_pos (by norm_num) h.positive)

end Turaudit.Compare
