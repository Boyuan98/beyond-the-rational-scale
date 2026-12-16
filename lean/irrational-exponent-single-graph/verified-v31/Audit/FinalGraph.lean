module

public import Audit.R1
public import Audit.Target

/-! The single final graph F from any connected bipartite H with an edge.
The original edge set is removed; only two new points per old line
are adjacent to that line. A fresh R₁ joins each required triple. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Glue
open SimpleGraph PG Module
open scoped Classical
variable {P L U V : Type*}

abbrev Hub (P L : Type*) := P ⊕ L × Bool
abbrev Edge (I : P → L → Prop) := {z : P × L // I z.1 z.2}

def spoke : Hub P L → L → Prop
  | .inl _,_ => False
  | .inr (j,_),l => j=l

theorem spoke_linear : Inc.Linear (spoke (P:=P) (L:=L)) := by
  rintro (p|⟨l,b⟩) y j k _ h₁ _ h₂ _
  · exact False.elim h₁
  exact Eq.trans (Eq.symm h₁) h₂

variable (B : Block U V) (I : P → L → Prop)

def pins (e : Edge I) : Fin 3 → Hub P L :=
  ![.inl e.val.1,.inr (e.val.2,false),.inr (e.val.2,true)]

theorem pins_inj (e : Edge I) : Function.Injective (pins I e) := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [pins]

abbrev FP := Point (Hub P L) (Edge I) B
abbrev FL := Line L (Edge I) V
abbrev incidence := inc B spoke (pins I)
abbrev final := graph B spoke (pins I)

def oldP (x : P) : FP B I := .inl (.inl x)
def oldL (j : L) : FL (V:=V) I := .inl j
def extra (j : L) (b : Bool) : FP B I := .inl (.inr (j,b))

theorem oldP_inj : Function.Injective (oldP B I) :=
  fun _ _ h => Sum.inl.inj (Sum.inl.inj h)

theorem oldL_inj : Function.Injective (oldL (V:=V) I) :=
  fun _ _ h => Sum.inl.inj h

theorem attached (j : L) (b : Bool) : incidence B I (extra B I j b) (oldL I j) := rfl

theorem original_path {p : P} {j : L} (h : I p j) :
    (final B I).Reachable (.inl (oldP B I p)) (.inr (oldL I j)) := by
  let e : Edge I := ⟨(p,j),h⟩
  have hp : (final B I).Reachable (.inl (oldP B I p)) (.inl (extra B I j false)) :=
    travel B spoke (pins I) (pins_inj I) e 0 1
  have hj : (final B I).Adj (.inl (extra B I j false)) (.inr (oldL I j)) := attached B I j false
  exact hp.trans hj.reachable

theorem final_conn (hc : (Inc.graph I).Connected) (p : P) :
    (final B I).Connected := by
  let f : P ⊕ L → (FP B I) ⊕ (FL (V:=V) I) := Sum.map (oldP B I) (oldL I)
  have h : ∀ x y, (Inc.graph I).Adj x y → (final B I).Reachable (f x) (f y) := by
    rintro (x|j) (y|k) h
    · exact False.elim h
    · exact original_path B I (p:=x) (j:=k) h
    · exact (original_path B I (p:=y) (j:=j) h).symm
    · exact False.elim h
  have r := fun z => extend_reach f h (hc (.inl p) z)
  apply connected B spoke (pins I) (pins_inj I) (.inl p)
  · rintro (x|⟨j,b⟩)
    · exact r (.inl x)
    have hj : (final B I).Adj (.inl (extra B I j b)) (.inr (oldL I j)) := attached B I j b
    exact (r (.inr j)).trans hj.symm.reachable
  · exact fun j => r (.inr j)

theorem final_shape (hc : (Inc.graph I).Connected) (e : Edge I) : Shape (final B I) :=
  ⟨final_conn B I hc e.val.1,Inc.bipartite _,
    Inc.c4_free (linear B spoke (pins I) spoke_linear (pins_inj I)),
    (hex B spoke (pins I) (pins_inj I) e).cyclic⟩

variable {K W : Type*} [Field K] [AddCommGroup W] [Module K W]

/-- Recover only the incidences on the old vertices. -/
theorem recover (hf : Forces B K W) (r : Reps K W (FP B I) (FL (V:=V) I))
    (dim : finrank K W=3) (hon : ∀ x j, incidence B I x j → onLine r x j)
    (x : P) (j : L) (hx : I x j) : onLine r (oldP B I x) (oldL I j) := by
  let e : Edge I := ⟨(x,j),hx⟩
  obtain ⟨a,b,h⟩ := Forces.restrict B hf spoke (pins I) (pins_inj I) r dim hon e
  change r.pt (extra B I j true) = a • r.pt (oldP B I x) + b • r.pt (extra B I j false) at h
  have hn : a ≠ 0 := by
    intro he
    rw [he,zero_smul,zero_add] at h
    have eq := r.pt_inj _ _ b h
    simp [extra] at eq
  have h₁ := hon _ _ (attached B I j true)
  have h₂ := hon _ _ (attached B I j false)
  unfold onLine at h₁ h₂ ⊢
  rw [h,map_add,map_smul,map_smul,h₂,smul_zero,add_zero,smul_eq_mul] at h₁
  exact (mul_eq_zero.mp h₁).resolve_left hn

end Turaudit.Glue
