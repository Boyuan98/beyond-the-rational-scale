module

public import Audit.CompareLarge

/-! One witness to a shared ratio represents multiplication by X_x/X_c. Only the input and image need be named. Distinct inputs have distinct images by cancellation. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Compare
open Finset Catalog
open scoped Classical
open Transport
variable {U Z I : Type} {f : Labels U Z} {b : Bool} {p q : U × U} {x y : U}
    {S : Finset (Atom U)} {n m k : ℕ} {w : World U} {P Q R : World U → Prop}
variable {o : U} {B : Finset U} {j : ℕ} {Λ : ℝ}
variable {V : Finset U} {c d : U}

def World.g (w : World U) (c x : U) := w.X x/w.X c

theorem dilation {u v : U} (hh : f true (x,v)=f true (c,u)) :
    Cost f 1 (fun w => w.g c x*w.X u=w.X v) := by
  apply (Cost.ratio hh).map
  intro w hw
  change w.X x/w.X v=w.X c/w.X u at hw
  unfold World.g
  rw [div_mul_eq_mul_div,div_eq_iff (w.nz c),mul_comm (w.X v)]
  exact (div_eq_div_iff (w.nz v) (w.nz u)).mp hw

def imageAt (f : Labels U Z) (B : Finset U) (c x : U) (u : ↥(domain f B c x)) : ↥B :=
  let hh := (domain_iff.mp u.property).2
  ⟨Classical.choose hh,(Classical.choose_spec hh).1⟩

theorem ratio_eq (u : ↥(domain f B c x)) :
    f true (x,(imageAt f B c x u).val)=f true (c,u.val) :=
  (Classical.choose_spec (domain_iff.mp u.property).2).2

theorem image_inj (h : Proper f) : Function.Injective (imageAt f B c x) := by
  intro u v he
  have hh := ratio_eq u
  rw [he,ratio_eq v] at hh
  exact Subtype.ext (h.left _ _ _ _ hh.symm)

variable [Fintype U]

structure Good (f : Labels U Z) (Λ : ℝ) (B : Finset U) (c : U) (V : Finset U) : Prop where
  ref : c∈B
  sub : V⊆B
  large : small U Λ ≤ (V.card:ℝ)
  supply : ∀ i∈V, small U Λ ≤ ((domain f B c i).card:ℝ)

theorem Scale.good [Fintype Z] (h : Scale f Λ) (hb : Base f Λ o B) :
    ∃ c V, Good f Λ B c V := by
  obtain ⟨c,hc,hu⟩ := h.ratio_mass hb
  refine ⟨c,rich f Λ B c,hc,fun _ hz => (rich_iff.mp hz).1,?_,fun _ hz => (rich_iff.mp hz).2⟩
  apply (mul_le_mul_iff_right₀ h.pos).mp
  linarith only [hu,tail h B c]

def selected (hg : Good f Λ B c V) (e : ↥V) : ↥B := ⟨e.val,hg.sub e.property⟩

theorem Good.selected_inj (hg : Good f Λ B c V) : Function.Injective (selected hg) :=
  fun _ _ he => Subtype.ext (congrArg (fun z : ↥B => z.val) he)

end Turaudit.Compare
