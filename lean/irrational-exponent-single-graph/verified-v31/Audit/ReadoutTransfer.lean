module

public import Audit.ReadoutTest

/-! Fixedness, eigenvectors, projection and index are transferred by bounded local arithmetic. The projection test transfers a supplied witness for the complementary image, without assuming the eigenspaces span. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Readout
open Finset Local Module
open scoped Classical
variable {L : Type} [Field L] {k b n : ℕ} {σ : L ≃+* L} {g z x y u v : L}
variable {t : Table L}

theorem diagonal (k : ℕ) (he : t.σ x=g*x) :
    Proves k t 2 (fun a => a.lab.t.σ (a.v x)=a.v g*a.v x) := by
  apply ((image k t x).both ((fields k t).mul g x)).map
  intro a h
  exact h.1.trans ((congrArg a.v he).trans h.2)

theorem fixed (k : ℕ) (he : t.σ x=x) :
    Proves k t 1 (fun a => a.lab.t.σ (a.v x)=a.v x) :=
  (image k t x).map fun a h => h.trans (congrArg a.v he)

theorem eigen (k : ℕ) (h : Eigen t.σ g) :
    Proves k t 5 (fun a => Eigen a.lab.t.σ (a.v g)) := by
  obtain ⟨hf,z,hz,he⟩ := h
  apply ((fixed k hf).both (((fields k t).nz hz).both (diagonal k he))).map
  exact fun a ha => ⟨ha.1,a.v z,ha.2⟩

theorem proj (k : ℕ) (hp : Proj t.σ g x v) :
    Proves k t 6 (fun a => Proj a.lab.t.σ (a.v g) (a.v x) (a.v v)) := by
  obtain ⟨he,y,hy⟩ := hp
  apply ((diagonal k he).both ((((fields k t).sub x v).both ((fields k t).sub (t.σ y) (g*y))).both
    ((image k t y).both ((fields k t).mul g y)))).map
  intro a h
  refine ⟨h.1,a.v y,?_⟩
  rw [←h.2.1.1,hy,h.2.1.2,←h.2.2.1,h.2.2.2]

theorem index (k : ℕ) (hi : Index t.σ t.h g x) :
    Proves k t 15 (fun a => Index a.lab.t.σ a.lab.t.h (a.v g) (a.v x)) := by
  obtain ⟨i,j,ha,hw,hn,he⟩ := hi
  apply (((proj k ha).both (proj k hw)).both
    (((fields k t).nz hn).both ((fields k t).mul i x))).map
  intro a h
  refine ⟨a.v i,a.v j,?_,?_,h.2.1,(congrArg a.v he).trans h.2.2⟩
  · rw [←a.a0]
    exact h.1.1
  rw [←a.w]
  exact h.1.2

theorem read (k : ℕ) (he : Eigen t.σ g) (hi : Index t.σ t.h g x) :
    Proves k t 20 (fun a => a.v x=a.lab.f (a.v g)) :=
  ((eigen k he).both (index k hi)).map fun a h => a.lab.order.value _ _ h.1 h.2

theorem Eigen.ne (h : Eigen σ g) : g≠0 := by
  obtain ⟨_,z,hz,e⟩ := h
  intro hi
  exact hz (σ.injective (by rw [e,hi,zero_mul,map_zero]))

theorem unique (h : ¬∃ y, σ y-y=1) (he : Eigen σ g)
    (hu : Proj σ g x u) (hv : Proj σ g x v) : u=v := by
  by_contra hn
  obtain ⟨ha,y,hy⟩ := hu
  obtain ⟨hb,z,hz⟩ := hv
  have hd : σ (u-v)=g*(u-v) := by rw [map_sub,ha,hb,mul_sub]
  refine h ⟨g*(z-y)/(u-v),?_⟩
  rw [map_div₀,map_mul,he.1,hd,map_sub,mul_div_mul_left _ _ he.ne,
    ←sub_div,div_eq_iff (sub_ne_zero.mpr hn)]
  linear_combination hy - hz

end Turaudit.Readout
