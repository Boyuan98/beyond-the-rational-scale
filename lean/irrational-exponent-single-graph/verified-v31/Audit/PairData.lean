module

public import Audit.Boundary

/-! The actual 11 entries of an ordered pair of steps in §§14.3–14.6.
The centre, base points and common row are recorded in each edge. The
two independent bits choose the end and the prescribed witness. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Pairing
open Finset
open scoped Classical

variable {X I A B E : Type*}

/-- A disjoint union over the first entry, with an ordinary product type. -/
def choices (S : Finset A) (T : A → Finset B) : Finset (A × B) :=
  S.biUnion fun a => {a} ×ˢ T a

theorem mem_choices {S : Finset A} {T : A → Finset B} {a : A} {b : B} :
    (a,b) ∈ choices S T ↔ a ∈ S ∧ b ∈ T a := by
  simp [choices]

theorem card_choices (S : Finset A) (T : A → Finset B) :
    (choices S T).card = ∑ a ∈ S, (T a).card := by
  unfold choices
  rw [card_biUnion]
  · simp
  · intro a _ b _ hab
    exact disjoint_left.mpr (by
      rintro ⟨x,y⟩ hx hy
      exact hab ((mem_singleton.mp (mem_product.mp hx).1).symm.trans
        (mem_singleton.mp (mem_product.mp hy).1)))

theorem choices_le {S : Finset A} {T : A → Finset B} {d : ℕ}
    (ht : ∀ a ∈ S, (T a).card ≤ d) : (choices S T).card ≤ S.card*d := by
  rw [card_choices]
  exact sum_le_card_nsmul _ _ _ ht

/-- The ambient bipartite incidence table. No smallness condition is
imposed on the intersection of an arbitrary row with a centre. -/
structure Board (X I : Type*) where
  N : X → Finset I
  sel : X → Finset X
  u : ℕ
  d : ℕ
  p : ℕ
  width : ∀ v, (N v).card ≤ u
  width_sel : ∀ v x, x ∈ sel v → (N v ∩ N x).card ≤ d

structure Edge (X I : Type*) where
  v : X
  z : X
  c : I
  base : Bool → I
  wit : Bool → I
  row : Bool → Bool → X

abbrev Slot := Boundary.Position
abbrev Key (X I : Type*) := X × I × I
abbrev State (X I : Type*) := X × I × I × I × X × X

def key (a : Slot) (e : Edge X I) : Key X I × X :=
  ((e.v,e.wit a.2,e.c),e.row a.1 (!a.2))

def state (b : Bool) (e : Edge X I) : State X I :=
  (e.v,e.base false,e.base true,e.c,e.row b false,e.row b true)

/-- With the key fixed, the other entries are (i',z), (A,x), (B,y,y'). -/
def rest (a : Slot) (e : Edge X I) : (I × X) × (I × X) × (I × X × X) :=
  ((e.wit (!a.2),e.z),(e.base a.1,e.row a.1 a.2),
    (e.base (!a.1),e.row (!a.1) a.2,e.row (!a.1) (!a.2)))

theorem both {f g : Bool → A} {b : Bool} (hf : f b = g b) (hg : f (!b) = g (!b)) :
    f=g := by
  funext j
  cases b <;> cases j <;> first | exact hf | exact hg

theorem key_rest {a : Slot} {e f : Edge X I}
    (hk : key a e = key a f) (hr : rest a e = rest a f) : e = f := by
  simp only [key,rest,Prod.mk.injEq] at hk hr
  obtain ⟨⟨hv,hi,hc⟩,hx'⟩ := hk
  obtain ⟨⟨hi',hz⟩,⟨ha,hx⟩,hb,hy,hy'⟩ := hr
  have hbase := both ha hb
  have hwit := both hi hi'
  have hrow := both (both hx hx') (both hy hy')
  cases e
  cases f
  congr

theorem at_state {a : Slot} {e f : Edge X I}
    (hs : state a.1 e = state a.1 f) (hi : e.wit a.2 = f.wit a.2) :
    key a e = key a f ∧ e.base = f.base ∧ e.row a.1 = f.row a.1 := by
  simp only [state,Prod.mk.injEq] at hs
  obtain ⟨hv,h₀,h₁,hc,hx,hy⟩ := hs
  have hb : e.base=f.base := both (b:=false) h₀ h₁
  have hr : e.row a.1=f.row a.1 := both (b:=false) hx hy
  exact ⟨by simp only [key,hv,hc,hi,hr],hb,hr⟩

variable [Fintype X] (D : Board X I)

def lines (i j : I) := univ.filter fun x : X => i ∈ D.N x ∧ j ∈ D.N x

/-- Out-of-class pairs are given the empty choice set. -/
def short (i j : I) : Finset X :=
  if (lines D i j).card ≤ D.p then lines D i j else ∅

theorem short_le (i j : I) : (short D i j).card ≤ D.p := by
  unfold short
  split
  · assumption
  · simp

theorem on_short {i j : I} {x : X} (h : x ∈ short D i j) :
    i ∈ D.N x ∧ j ∈ D.N x ∧ (lines D i j).card ≤ D.p := by
  unfold short at h
  split at h
  · exact ⟨(mem_filter.mp h).2.1,(mem_filter.mp h).2.2,by assumption⟩
  · simp at h

/-- Only incidences and codegree restrictions are used in the completion bound.
Extra restrictions (colours, distinctness, dyadic bins) can be arbitrary. -/
structure Legal (e : Edge X I) : Prop where
  c : e.c ∈ D.N e.v
  base : ∀ b, e.base b ∈ D.N e.v
  wit : ∀ j, e.wit j ∈ D.N e.v
  z : e.z ∈ D.sel e.v
  common : ∀ j, e.z ∈ short D (e.wit j) e.c
  chosen : ∀ b j, e.row b j ∈ D.sel e.v
  through : ∀ b j, e.row b j ∈ short D (e.wit j) (e.base b)

end Turaudit.Pairing
