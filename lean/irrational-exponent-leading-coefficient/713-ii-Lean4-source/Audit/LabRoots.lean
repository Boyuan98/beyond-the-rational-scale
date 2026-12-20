module

public import Audit.LabSeed

/-! The list of powers of the chosen generator contains every eigenvalue and no repeats. A separate finite group order argument is used to exclude extra eigenlines. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.LabBuilder
open Finset Module Readout
open scoped Classical
variable {F L : Type} [Field F] [Field L] [Algebra F L]
    {k s d₀ p : ℕ}
variable (A : Seed k s d₀ p F L)

def Seed.which (x : L) : Fin s :=
  if h : ∃ i, A.muL i=x then h.choose else ⟨0,by have := A.big;omega⟩

def Seed.index (x : L) := ((A.which x).val:L)

theorem Seed.which_at (i : Fin s) : A.which (A.muL i)=i := by
  have h : ∃ j, A.muL j=A.muL i := ⟨i,rfl⟩
  rw [Seed.which,dite_eq_left h]
  exact A.distinct h.choose_spec

theorem Seed.read (i : Fin s) : A.index (A.muL i)=(i.val:L) := by
  rw [Seed.index,A.which_at]

theorem Seed.one : A.index 1=0 := by
  let i : Fin s := ⟨0,by have := A.big;omega⟩
  have he : A.muL i=1 := by rw [A.pow];exact pow_zero _
  simpa only [he,show i.val=0 from rfl,Nat.cast_zero] using A.read i

theorem Seed.target_ne : A.muL ⟨d₀,A.hi⟩≠1 := by
  rw [A.pow]
  intro he
  exact A.hi.not_ge (A.order ▸ orderOf_le_of_pow_eq_one A.lo he)

theorem Seed.gen_ne : A.a0≠1 := by
  intro he
  have hh := A.order
  rw [he,orderOf_one] at hh
  exact A.big.ne hh

theorem Seed.z_out : ∀ b : F, algebraMap F L b≠A.z := by
  intro b hb
  have he : A.σ A.z=A.z := by rw [←hb];exact A.σ.commutes _
  exact A.gen_ne (mul_right_cancel₀ A.nz ((A.eig.symm.trans he).trans (one_mul _).symm))

theorem Seed.z_pow : ∃ c : F, A.z^s=algebraMap F L c := by
  have ht : A.σ (A.z^s)=A.z^s := by
    rw [map_pow,A.eig,mul_pow]
    change A.a0^s*A.z^s=A.z^s
    have hp := pow_orderOf_eq_one A.a0
    rw [A.order] at hp
    rw [hp,one_mul]
  obtain ⟨c,hc⟩ := A.base _ ht
  exact ⟨c,hc.symm⟩

variable [Fintype F] [Fintype L]

theorem Seed.covers {x : L} (he : Eigen A.aut x) : ∃ i, A.muL i=x := by
  let v := Trace.visible A.σ
  have hd : Fintype.card v≤s :=
    (Nat.le_of_dvd (finrank_pos (R:=F) (M:=L)) (Trace.visible_dvd A.base)).trans_eq A.dim.symm
  let f : Fin s → v := fun i => ⟨A.g^i.val,A.vec i,A.vec_ne i,A.space i⟩
  have h₁ : Function.Injective f := by
    intro i j h
    exact A.injective (congrArg (fun a : v => a.val.val) h)
  have h₂ : Function.Surjective f := by
    have hh := (Fintype.card_le_of_injective f h₁).antisymm (by rw [Fintype.card_fin];exact hd)
    exact (Fintype.bijective_iff_injective_and_card f).mpr ⟨h₁,hh⟩ |>.2
  obtain ⟨c,hc⟩ := A.base x he.1
  have hn : c≠0 := fun e => he.ne (hc.symm.trans (by rw [e,map_zero]))
  let w : v := ⟨Units.mk0 c hn,by
    obtain ⟨z,hz,hi⟩ := he.2
    exact ⟨z,hz,by change A.σ z=algebraMap F L c*z;rw [hc];exact hi⟩⟩
  obtain ⟨i,hi⟩ := h₂ w
  exact ⟨i,(congrArg (fun a : v => algebraMap F L a.val.val) hi).trans hc⟩

end Turaudit.LabBuilder
