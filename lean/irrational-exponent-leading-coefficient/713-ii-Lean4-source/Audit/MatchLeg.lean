module

public import Audit.WordHost

/-! Two links into a common central pair. A half must be available against every small exclusion, so two halves can always be concatenated without any independence assumption. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Matching
open Finset Pairing Transport
open scoped Classical
variable {P V W : Type*} {K : ℕ} {U : P → Finset (Spell W)} {E : Finset P}
    {x y z a b : P} {S : Finset W} {w u v t : Spell W} {H L R : ℝ}

def cols (w : Spell W) : Finset W := univ.image w

theorem col_iff {c : W} : c ∈ cols w ↔ ∃ j, w j=c := by simp [cols]

theorem col_size (w : Spell W) : (cols w).card ≤ 4 :=
  card_image_le.trans (by simp)

theorem fresh_iff : ¬hits S w ↔ Disjoint (cols w) S := by
  constructor
  · intro h
    refine disjoint_left.mpr ?_
    intro c hc he
    obtain ⟨j,rfl⟩ := col_iff.mp hc
    exact h ⟨j,he⟩
  · rintro h ⟨j,hj⟩
    exact disjoint_left.mp h (col_iff.mpr ⟨j,rfl⟩) hj

def common (U : P → Finset (Spell W)) (x y : P) := U x ∩ U y

theorem common_iff : w ∈ common U x y ↔ w ∈ U x ∧ w ∈ U y := mem_inter

theorem common_symm (U : P → Finset (Spell W)) (x y : P) : common U x y = common U y x :=
  inter_comm _ _

def Leg (U : P → Finset (Spell W)) (K : ℕ) (x z : P) :=
  ∀ S : Finset W, S.card ≤ K+8 → ∃ a u v,
    u ∈ common U x a ∧ v ∈ common U z a ∧
    Disjoint (cols u) S ∧ Disjoint (cols v) S ∧ Disjoint (cols u) (cols v)

def Join (U : P → Finset (Spell W)) (K : ℕ) (x y : P) :=
  ∃ z, Leg U K x z ∧ Leg U K y z

def Clique (U : P → Finset (Spell W)) (K : ℕ) (E : Finset P) :=
  ∀ x ∈ E, ∀ y ∈ E, Join U K x y

theorem Clique.sub {D : Finset P} (h : Clique U K E) (hd : D ⊆ E) : Clique U K D :=
  fun _ hx _ hy => h _ (hd hx) _ (hd hy)

theorem Leg.together (hx : Leg U K x z) (hy : Leg U K y z) (hs : S.card ≤ K) :
    ∃ a b u v w t,
      u ∈ common U x a ∧ v ∈ common U z a ∧ w ∈ common U z b ∧ t ∈ common U y b ∧
      Disjoint (cols u) S ∧ Disjoint (cols v) S ∧ Disjoint (cols w) S ∧ Disjoint (cols t) S ∧
      Disjoint (cols u) (cols v) ∧ Disjoint (cols w) (cols t) ∧
      Disjoint (cols u ∪ cols v) (cols w ∪ cols t) := by
  obtain ⟨a,u,v,hu,hv,hu',hv',huv⟩ := hx S (by omega)
  have hc : (S ∪ (cols u ∪ cols v)).card ≤ K+8 :=
    (card_union_le _ _).trans (Nat.add_le_add hs
      ((card_union_le _ _).trans (Nat.add_le_add (col_size u) (col_size v))))
  obtain ⟨b,t,w,ht,hw,ht',hw',htw⟩ := hy _ hc
  obtain ⟨hts,htc⟩ := disjoint_union_right.mp ht'
  obtain ⟨hws,hwc⟩ := disjoint_union_right.mp hw'
  exact ⟨a,b,u,v,w,t,hu,hv,hw,ht,hu',hv',hws,hts,huv,htw.symm,
    disjoint_union_right.mpr ⟨hwc.symm,htc.symm⟩⟩

end Turaudit.Matching
