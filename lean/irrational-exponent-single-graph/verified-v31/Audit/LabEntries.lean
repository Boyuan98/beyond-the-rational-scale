module

public import Audit.LabDerivative

/-! Build a total table of seven-entry rows. Outside the designated input set the auxiliary entries are never tested. The three tag coordinates are taken from the separated code. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.LabBuilder
open Finset Module Readout
open scoped Classical
variable {F L : Type} [Field F] [Field L] [Algebra F L]
    {k s d₀ p : ℕ}
variable (A : Seed k s d₀ p F L)
variable [Fintype F] [Fintype L]
variable [CharP F p]

structure Entries (A : Seed k s d₀ p F L) where
  c : F
  fixed : A.z^s=algebraMap F L c
  u : L → L
  v : L → L
  coeffU : ∀ x, Trace.numerator (Trace.meanTrace F) (u x) A.z s=A.firstPoly x
  coeffV : ∀ x, Trace.numerator (Trace.meanTrace F) (v x) A.z s=A.secondPoly x c
  tag : L → Fin 3 → L
  inj : ∀ x∈A.inputs, ∀ y∈A.inputs, tag x=tag y → x=y
  sep : ∀ x∈A.inputs, ∀ y∈A.inputs, ∀ i, tag x i≠tag y i →
    Trace.meanTrace F ((tag y i-tag x i)^2)≠0

theorem entries (h : Trace.SeparatedCode (Trace.meanTrace F) A.inputs) : Nonempty (Entries A) := by
  obtain ⟨c,hc⟩ := A.z_pow
  choose u v hu hv using fun x => A.exact_slots x c
  obtain ⟨W,hw,⟨ι⟩⟩ := h
  let tag := fun (x : L) (i : Fin 3) => if hx : x∈A.inputs then (ι ⟨x,hx⟩ i).val else 0
  have ht : ∀ x, ∀ hx : x∈A.inputs, ∀ i, tag x i=(ι ⟨x,hx⟩ i).val :=
    fun _ hx _ => dite_eq_left hx
  refine ⟨⟨c,hc,u,v,hu,hv,tag,?_,?_⟩⟩
  · intro x hx y hy he
    suffices h : ι ⟨x,hx⟩=ι ⟨y,hy⟩ from congrArg Subtype.val (ι.injective h)
    funext i
    apply Subtype.ext
    rw [←ht _ hx,←ht _ hy,he]
  intro x hx y hy i hn
  rw [ht _ hx,ht _ hy] at hn ⊢
  exact hw i _ (ι ⟨x,hx⟩ i).property _ (ι ⟨y,hy⟩ i).property hn

variable {A} (e : Entries A)

def Entries.table : Table L where
  h := A.pins.header
  S := A.inputs
  row x := ⟨A.aut x,e.u x,e.v x,e.tag x⟩
  σ := A.aut

theorem Entries.formula {x : L} (hx : x∈A.inputs) :
    Trace.Identity F x A.z (e.u x) (e.v x) :=
  A.identity e.fixed hx (e.coeffU x) (e.coeffV x)

end Turaudit.LabBuilder
