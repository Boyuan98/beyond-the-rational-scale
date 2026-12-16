module

public import Audit.FailureFromMass
public import Audit.OneGraph

/-! A fixed k and a fixed ordinary graph F. The implication from the
heavy-path estimate to the cleaning proposition no longer has a
separate hypothesis about unavailable triples. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Core
open SimpleGraph Finset Glue Filter Real
open scoped Classical
variable {P L : Type*} [Fintype P] [Fintype L] {a : ℕ} (ha : R0.Legal a)
    (I : P → L → Prop) {k : ℕ} {R : Relation}

structure MassCase (k n : ℕ) (G : SimpleGraph (Fin n)) (E : ℝ) : Prop where
  exp : (n:ℝ)^alpha k ≤ E
  size : E/8 ≤ (edges G:ℝ)
  free : (final (triple (small ha)) I).Free G
  bip : G.IsBipartite
  upper : ∀ x, G.degree x ≤ Cap.cap n (degreePower k)
  lower : minimum (E/(8*n)) G

def Mass (k : ℕ) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ (G : SimpleGraph (Fin n)) (E : ℝ), MassCase ha I k n G E →
    (heavy G (threshold (small ha) I):ℝ) < (Real.sqrt n)^(4-delta k)

theorem pair_iff_mass (hk : 10^40 < k) (hl : a+1=2*k) :
    PairBounds (small ha) I k ↔ Mass ha I k := by
  constructor
  · intro h
    filter_upwards [h] with n hp
    intro G E hg
    exact (hp G E hg.exp hg.size hg.free hg.bip hg.upper hg.lower).1
  · intro h
    filter_upwards [h,LossPower.from_mass hk ha hl (4*avoidSize (small ha) I)
      (threshold (small ha) I)] with n hm hf
    intro G E hE he hfree hb hd hmin
    have H := hm G E ⟨hE,he,hfree,hb,hd,hmin⟩
    exact ⟨H,hf G E hE hd hmin H.le⟩

def UpperGoal {U V : Type*} [Fintype U] [Fintype V] (B : Block U V) (k : ℕ) :=
  Upper (ex (numbered (final (triple B) I))) (alpha k)

def CleanGoal {U V : Type*} [Fintype U] [Fintype V] (B : Block U V) (k : ℕ) :=
  Cleaning (numbered (final (triple B) I)) (numbered (Inc.graph I))
    k (threshold B I)

def PlaneGoal {U V : Type*} [Fintype U] [Fintype V] (B : Block U V) (k : ℕ) (R : Relation) :=
  Plane (numbered (Inc.graph I)) k (threshold B I) R

theorem cleaning_of_mass (hk : 10^40 < k) (hl : a+1=2*k) (e : Edge I) (hm : Mass ha I k) :
    CleanGoal I (small ha) k :=
  cleaning_of_pair_bounds (small ha) I (k:=k) (by omega) e ((pair_iff_mass ha I hk hl).mpr hm)

theorem upper_from_mass (hk : 10^40 < k) (hl : a+1=2*k) (e : Edge I)
    (hc : (Inc.graph I).Connected) (hcount : Counting k R)
    (hp : PlaneGoal I (small ha) k R)
    (hm : Mass ha I k) :
    UpperGoal I (small ha) k :=
  upper_from_pairs (small ha) I (R:=R) hk e hc hcount hp ((pair_iff_mass ha I hk hl).mpr hm)

end Turaudit.Core

namespace Turaudit.Wire
open Core Glue Selector
open scoped Classical
variable {P L A E X : Type*} [Fintype P] [Fintype L] [Fintype A] [Fintype E] [Fintype X]
    {a n k : ℕ} {R : Relation}

theorem upper (ha : R0.Legal a) (hk : 10^40 < k) (hl : a+1=2*k)
    (D : Specs n A X) (t : Forest X E P L) (h : Rooted t)
    (hcount : Counting k R)
    (hp : PlaneGoal (incidence D t) (small ha) k R)
    (hm : Mass ha (incidence D t) k) :
    UpperGoal (incidence D t) (small ha) k :=
  upper_from_mass ha (incidence D t) (R:=R) hk hl ⟨(.inl .v,.inl .A),Or.inl rfl⟩ (connected D t h) hcount hp hm

end Turaudit.Wire
