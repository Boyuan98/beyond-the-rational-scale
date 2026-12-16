module

public import Audit.LeafSizes

/-! Uniform stock of fresh tree vertices and anchored leaves, available after any permitted restriction of the right indices. The restriction can depend on the previously chosen labels. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.LeafSupply
open SimpleGraph Finset Transport Boards Real Filter
open scoped Classical
variable {W : Type*} [Fintype W] {G : SimpleGraph W} {q K : ℕ} {s : UnitScale}
    {T : Tables s G q} {N h b₀ : ℝ} {A B P L F : Finset W} {x y z a b j : W}
variable {u v : Cell W} {e f : Leaf W} {J I : Finset (Leaf W)}

structure Stock (T : Tables s G q) (N : ℝ) (A : Finset W) (a : W)
    (P L : Finset W) : Prop where
  left : a ∈ T.indices .A
  right : A ⊆ T.V
  points : threshold N ≤ (P.card:ℝ)
  lines : threshold N ≤ (L.card:ℝ)
  outside : ∀ x∈P, LeafSupply.outside T x
  off : ∀ j∈L, ∀ d, T.frame d ≠ j
  many : ∀ j∈L, threshold N ≤ ((near G P j).card:ℝ)
  leaves : ∀ x∈P, ∀ F : Finset W, 6*(F.card:ℝ) < threshold N →
    ∃ e ∈ LeafSupply.leaves T A a, Eligible T e x ∧ ∀ d, fields T d e ∉ F

theorem supply (h₀ : Ambient G N h q) (hb : Bounds N b₀ T)
    (ha : A ⊆ T.V) (hs : rightMin N ≤ (A.card:ℝ)) :
    ∃ a P L, Stock T N A a P L ∧ Density G N h P L := by
  obtain ⟨a,ha',hj⟩ := pick h₀.large hb ha hs
  have hd := pool_density h₀ hj
  let P := points T (leaves T A a) (threshold N)
  let L := lines G P (threshold N)
  have ht : 0<threshold N := rpow_pos_of_pos h₀.large.pos _
  have hh := side_room h₀.large
  exact ⟨a,P,L,⟨ha',ha,hh.trans hd.points,hh.trans hd.lines,
    fun _ hx => off ht hx,fun _ hj => line_off ht hj,fun _ hj => line_iff.mp hj,
    fun _ hx _ hh => fresh_leaf hx hh⟩,hd⟩

variable {p : Routing.Plan (Routing.comp T K N) N}

def raw (p : Routing.Plan (Routing.comp T K N) N) (V : Finset (↥p.W)) :=
  V.image (Plant.point p)

theorem raw_mem {V : Finset (↥p.W)} : x∈raw p V ↔ ∃ z∈V, Plant.point p z=x := on_image

theorem raw_count (p : Routing.Plan (Routing.comp T K N) N) (V : Finset (↥p.W)) :
    (raw p V).card=V.card := card_image_iff.mpr (Plant.point_inj p).injOn

theorem raw_sub (p : Routing.Plan (Routing.comp T K N) N) (V : Finset (↥p.W)) :
    raw p V ⊆ T.V := by
  intro x hx
  obtain ⟨z,_,rfl⟩ := raw_mem.mp hx
  exact sub_starts z.val.property

theorem restricted (h₀ : Ambient G N h q) (hb : Bounds N b₀ T)
    {V : Finset (↥p.W)} (hs : rightMin N ≤ (V.card:ℝ)) :
    ∃ a P L, Stock T N (raw p V) a P L ∧ Density G N h P L :=
  supply h₀ hb (raw_sub p V) (by rw [raw_count];exact hs)

theorem full (h₀ : Ambient G N h q) (hb : Bounds N b₀ T)
    (p : Routing.Plan (Routing.comp T K N) N) :
    ∃ a P L, Stock T N (raw p univ) a P L ∧ Density G N h P L := by
  apply restricted h₀ hb
  rw [card_univ,Fintype.card_coe]
  exact (show rightMin N ≤ Routing.finalSize N from rpow_le_rpow_of_exponent_le
    h₀.large.one.le (by norm_num [epsilon])).trans p.big

end Turaudit.LeafSupply
