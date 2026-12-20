module

public import Audit.RichLineLift
public import Audit.RichLineRange
public import Audit.LevelGoal

/-! Each model supplies one common level and the inverse projective map. A witness cost of twelve suffices for every test of the chart. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.RichLine
open Finset Matrix Vectors PlaneModel Project Local
open scoped Classical
open Perturb OrbitRows
variable {k n c : ℕ} {R I J : Type} [Field R] {x : I → Vec R} {j : J → Vec R}
    {Y : Condition k} {f : Param k n → ℤ} {l : J}

def Sliced (f : Param k n → ℤ) (c : ℕ) :=
  ∀ (L : Type) [Field L] [IsAlgClosed L], c<ringChar L → Slice.Good (Int.castRingHom L ∘ f)

theorem lift {K : Type} [Field K] (U : Vec K ≃ₗ[K] Vec K) {z v : Vec K}
    (h : Rel z (U v)) : Rel (U.symm z) v := by
  obtain ⟨s,hs,rfl⟩ := h
  exact ⟨s,hs,by rw [map_smul,U.symm_apply_apply]⟩

omit [Field R] in
theorem good (hs : Sliced f c) (w : Scene (Level.same (toSystem f) c) R) :
    Slice.Good (QE.up w.T.K ∘ (Int.castRingHom w.T.K ∘ f)) := by
  have he : QE.up w.T.K ∘ (Int.castRingHom w.T.K ∘ f)=
      Int.castRingHom (AlgebraicClosure w.T.K) ∘ f := by
    funext i
    simp
  rw [he]
  exact hs _ (by rw [up_char];exact w.ok.1)

theorem access [Fintype I] [Fintype J] [Fintype R] (hs : Sliced f c)
    (hx : Faithful x) (hj : Faithful j) (h : Rich k x j l) :
    ∃ (V : Finset R) (A : ∀ w : Scene (Level.same (toSystem f) c) R, Gate k n w.T.K),
      Access (base (Level.same (toSystem f) c) x j) (K:=fun w => w.T.K)
        (fun w => w.φ) A V 12 ∧
      (∀ w, (A w).σ=Outer.rot w.T) ∧ (Fintype.card R:ℝ)^(beta k)≤V.card := by
  let Y := Level.same (toSystem f) c
  let S := Scene Y R
  obtain ⟨i,r,V,hir,hV,ht⟩ := parameters hx hj h
  choose t hu using fun w : S => w.ok.2
  let d := fun (w : S) a => w.U.symm (via w.φ a)
  let A : ∀ w : S, Gate k n w.T.K := fun w =>
    ⟨Outer.rot w.T,Outer.rot_order w.T,Int.castRingHom w.T.K ∘ f,good hs w,
      frame k (Outer.rot w.T) (d w (x i)) (d w (x r)),t w⟩
  have hh := Set.Subset.refl (base Y x j)
  have g := field hh
  refine ⟨V,A,⟨g,?_,?_⟩,fun _ => rfl,hV⟩
  · have he := apart g (hx.1 r) (hx.1 i) (Ne.symm hir ∘ hx.2 r i)
    apply (((point_at hh i).both he).weaken (by decide : 1+3≤12)).map
    rintro w ⟨⟨p,_,hw⟩,hb⟩
    apply proper k (Outer.rot w.T) (a:=d w (x i)) (b:=d w (x r))
    · obtain ⟨s,hz,hd⟩ := lift w.U hw
      change d w (x i)=_ at hd
      rw [hd]
      change s*1≠0
      exact mul_ne_zero hz one_ne_zero
    intro z hz
    apply hb z
    apply w.U.symm.injective
    rw [map_smul]
    exact hz
  intro y hy
  obtain ⟨v,hv⟩ := ht y hy
  apply ((name g hv).both (point_at hh v)).map
  rintro w ⟨hw,p,hp,hz⟩
  have he := lift w.U (hw.trans hz)
  rw [map_add,map_smul] at he
  exact lands (Outer.rot w.T) f he (hu w p hp)

end Turaudit.RichLine
