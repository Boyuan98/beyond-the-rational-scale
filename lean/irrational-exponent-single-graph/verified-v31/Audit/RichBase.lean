module

public import Audit.DRCRule
public import Audit.CubicTheorem

/-! In the reversed orientation the two witnesses are points. Each has a bounded menu of third points, and each such pair a bounded pool of base rows. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Rich
open Finset SimpleGraph Cubic
open scoped Classical
variable {W : Type*} {T U : Finset (Tri W)} {P d r p : ℕ}
    {G : SimpleGraph W} {L : W × W → Finset W}

def pt (b : Bool) (u : Tri W) := if b then u.2.1 else u.1
def label (u : Tri W) := u.2.2
def proj (b : Bool) (u : Tri W) := (pt b u,label u)
def side (T : Finset (Tri W)) (b : Bool) := T.image (pt b)
def menu (T : Finset (Tri W)) (b : Bool) := T.image (proj b)
def atPoint (T : Finset (Tri W)) (b : Bool) (x : W) := FinCount.slice T (pt b) x
def joint (L : W × W → Finset W) (u : Tri W) := L (proj false u) ∩ L (proj true u)

theorem joint_mem {u : Tri W} {i : W} (h : i ∈ joint L u) (b : Bool) : i ∈ L (proj b u) := by
  cases b
  · exact (mem_inter.mp h).1
  · exact (mem_inter.mp h).2

theorem proj_ext {u v : Tri W} {b : Bool} (hx : pt b u=pt b v) (hq : proj (!b) u=proj (!b) v) :
    u=v := by
  cases b
  · exact Prod.ext hx hq
  · exact Prod.ext (Prod.mk.inj hq).1 (Prod.ext hx (Prod.mk.inj hq).2)

theorem ext {u v : Tri W} {b : Bool} (hx : pt b u=pt b v) (hy : pt (!b) u=pt (!b) v)
    (hc : label u=label v) : u=v := proj_ext hx (Prod.ext hy hc)

structure Groups (T : Finset (Tri W)) (P d : ℕ) : Prop where
  size : ∀ b, (side T b).card ≤ P
  choices : ∀ b x, ((menu T b).filter (fun q => q.1=x)).card ≤ d

structure Supply (G : SimpleGraph W) (L : W × W → Finset W) (T : Finset (Tri W)) (r p : ℕ) :
    Prop where
  bound : ∀ u ∈ T, ∀ b, (L (proj b u)).card ≤ p
  adj : ∀ u ∈ T, ∀ b, ∀ i ∈ L (proj b u), G.Adj (pt b u) i ∧ G.Adj (label u) i
  rich : ∀ u ∈ T, r ≤ (joint L u).card

theorem Groups.menu_size (h : Groups T P d) (b : Bool) : (menu T b).card ≤ P*d := by
  apply le_trans _ (Nat.mul_le_mul_right _ (h.size b))
  apply FinCount.upper (f:=Prod.fst)
  · intro q hq
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hq
    exact mem_image_of_mem _ hu
  · exact fun x _ => h.choices b x

theorem Groups.sub (h : Groups T P d) (hs : U ⊆ T) : Groups U P d :=
  ⟨fun b => (card_le_card (image_mono _ hs)).trans (h.size b),
    fun b x => (card_le_card (filter_subset_filter _ (image_mono _ hs))).trans (h.choices b x)⟩

theorem Supply.sub (h : Supply G L T r p) (hs : U ⊆ T) : Supply G L U r p :=
  ⟨fun _ hu => h.bound _ (hs hu),fun _ hu => h.adj _ (hs hu),fun _ hu => h.rich _ (hs hu)⟩

theorem Supply.lower (h : Supply G L T r p) (hh : T.Nonempty) : r ≤ p := by
  obtain ⟨u,hu⟩ := hh
  exact (h.rich _ hu).trans ((card_le_card inter_subset_left).trans (h.bound _ hu false))

theorem available_bound {A B X Y : Type*} [Fintype A] [Fintype B] [Fintype X] [Fintype Y]
    {I : X → Y → Prop} {M : Glue.Block A B} (e : Glue.Edge I)
    (hf : (Glue.final (Glue.triple M) I).Free G)
    (hr : 2*Glue.avoidSize M I ≤ r) (h : Groups T P d)
    (hd : P ≤ d) (hs : Supply G L T r p)
    (ha : ∀ u ∈ T, Glue.Available M G (4*Glue.avoidSize M I) (vec u)) :
    T.card^3*r ≤ P^2*((P*d)^3*(Glue.avoidSize M I*r+2*p)+P^3*(2*Glue.avoidSize M I*d)^3*r) := by
  have hh : Pairs.Atoms (menu T true) d := by
    apply Pairs.rectangle_atoms _ ((h.size true).trans hd) _ (h.choices true)
    intro q hq
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hq
    exact mem_image_of_mem _ hu
  apply le_trans _ (Pairs.fee_le (h.size false) (h.menu_size true) _ _ _ _)
  apply Pairs.rule e hf hr hh _ ha
  · intro q hq
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hq
    refine ⟨L (proj true u),hs.bound u hu true,?_⟩
    intro x hx
    apply (hs.rich _ hx).trans
    apply card_le_card
    intro i hi
    exact mem_filter.mpr ⟨joint_mem hi true,(hs.adj _ hx false _ (joint_mem hi false)).1⟩
  · exact fun _ hu => mem_product.mpr ⟨mem_image_of_mem (pt false) hu,mem_image_of_mem (proj true) hu⟩

end Turaudit.Rich
