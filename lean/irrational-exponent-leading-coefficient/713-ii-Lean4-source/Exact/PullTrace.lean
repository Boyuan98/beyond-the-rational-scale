module

public import Exact.PullSparse

/-! The first trace slot confines all lines to at most m^(k−1) pencils in the dual projective plane. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Exact
open Finset Matrix Vectors PlaneModel Project Local PlaneField Module
open scoped Classical


variable {k b : ℕ} {R I J : Type} [Field R] {x : I → Vec R} {j : J → Vec R}

def Pencils (j : J → Vec R) (B : ℕ) :=
  ∃ S : Finset (Vec R), S.card≤B ∧ (∀ l∈S, l≠0) ∧ ∀ i, ∃ l∈S, l ⬝ᵥ j i=0

namespace Pull
variable {τ : R ≃+* R} {V : Vec R ≃ₗ[R] Vec R} {Y : Condition k}
    {Γ : Set (Scene Y R → Prop)}

theorem trace_slot (T : Tower k) {l : T.K × T.K} (h : l∈T.lines) :
    Algebra.trace T.a.L T.K l.2=T.a.t.h.g := by
  have he := congrArg Readout.Header.g (T.decode h).2.1
  change Algebra.trace T.a.L T.K (l.2*l.1^0)=_ at he
  rwa [pow_zero,mul_one] at he

variable [Fintype R]
theorem traces (hs : base Y x j ⊆ Γ) (hv : Witness Γ 1 (common Y V)) (ht : Named Γ τ)
    (hc : Cons Γ b) (hb : 2*(31+(1+k+k*k))+1 ≤ b) (hd : finrank (fix τ) R=k)
    (i r : J) :
    Algebra.trace (fix τ) R (pair (adjoint V (j i))).2 =
    Algebra.trace (fix τ) R (pair (adjoint V (j r))).2 := by
  let : Fintype (fix τ) := Fintype.ofFinite _
  let v (i : J) := (pair (adjoint V (j i))).2
  have h (i : J) : Witness Γ (31+(1+k+k*k)) (fun w =>
      w.φ (Outer.orbit k τ (v i))=algebraMap w.T.a.L w.T.K w.T.a.t.h.g) := by
    have h' := carry (field hs) hv (line_at hs i)
    have h'' := choose_pair (field hs) (nonvertical (field hs) hc (by omega) h') h'
    apply (h''.both ((phase hs ht).orbit_eq (v i))).map
    intro w hw
    exact hw.2.trans ((Outer.trace_model w.T _).symm.trans
      (congrArg (algebraMap w.T.a.L w.T.K) (trace_slot _ hw.1)))
  apply (algebraMap (fix τ) R).injective
  rw [Outer.trace (over_fix_base τ) hd,Outer.trace (over_fix_base τ) hd]
  exact (field hs).reflect hc (((h i).both (h r)).map
    (fun _ hw => hw.1.trans hw.2.symm)) (by omega)

theorem trace_bound {F : Type} [Field F] [Fintype F] [Algebra F R]
    (hd : finrank F R=k) (hk : 0<k) (S : Finset R)
    (h : ∀ x ∈ S, ∀ y ∈ S, Algebra.trace F R x=Algebra.trace F R y) :
    S.card≤(Fintype.card F)^(k-1) := by
  obtain ⟨z,hz⟩ := Algebra.trace_surjective F R 1
  let f : ↥S × F → R := fun x => x.1.val+x.2 • z
  have hi : Function.Injective f := by
    rintro ⟨⟨x,hx⟩,a⟩ ⟨⟨y,hy⟩,b⟩ he
    change x+a • z=y+b • z at he
    have ht := congrArg (Algebra.trace F R) he
    rw [map_add,map_add,h x hx y hy,map_smul,map_smul,hz,smul_eq_mul,smul_eq_mul,
      mul_one,mul_one] at ht
    have hab := add_left_cancel ht
    subst b
    have hxy := add_right_cancel he
    subst y
    rfl
  have hle := Fintype.card_le_of_injective _ hi
  rw [Fintype.card_prod,Fintype.card_coe,Module.card_eq_pow_finrank (K:=F) (V:=R),hd] at hle
  apply Nat.le_of_mul_le_mul_right _ (Fintype.card_pos (α:=F))
  rw [←pow_succ,Nat.sub_add_cancel hk]
  exact hle


theorem pencils [Fintype J] (hs : base Y x j ⊆ Γ) (hv : Witness Γ 1 (common Y V))
    (ht : Named Γ τ) (hc : Cons Γ b) (hb : 2*(31+(1+k+k*k))+1 ≤ b)
    (hd : finrank (fix τ) R=k) (hk : 0<k) :
    Pencils j ((Nat.card (fix τ))^(k-1)) := by
  let : Fintype (fix τ) := Fintype.ofFinite _
  let v (i : J) := (pair (adjoint V (j i))).2
  let T := univ.image v
  let q := fun t : R => V ![0,t,1]
  refine ⟨T.image q,card_image_le.trans ?_,?_,?_⟩
  · rw [Nat.card_eq_fintype_card]
    apply trace_bound hd hk
    intro a ha b hb'
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    obtain ⟨r,_,rfl⟩ := mem_image.mp hb'
    exact traces hs hv ht hc hb hd i r
  · intro l hl
    obtain ⟨t,_,rfl⟩ := mem_image.mp hl
    exact (map_ne_zero_iff V V.injective).mpr (point_ne (0,t))
  intro i
  refine ⟨q (v i),mem_image_of_mem q (mem_image_of_mem v (mem_univ i)),?_⟩
  have hi := nonvertical (field hs) hc (by omega) (carry (field hs) hv (line_at hs i))
  let w := adjoint V (j i)
  obtain ⟨s,_,he⟩ := as_row hi
  change V ![0,(pair w).2,1] ⬝ᵥ j i=0
  rw [dotProduct_comm,←adjoint_dot]
  change w ⬝ᵥ ![0,(pair w).2,1]=0
  conv_lhs => lhs;rw [show w=s • row (pair w) from he]
  rw [smul_dotProduct]
  simp [PlaneModel.row,dotProduct,Fin.sum_univ_succ]

end Pull
end Turaudit.Exact
