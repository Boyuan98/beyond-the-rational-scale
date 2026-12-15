import KWZ.ShortLayout
import KWZ.Binary

/-! # Endpoints and labels of the first short step -/
namespace KWZ.Short
open SimpleGraph Finset Uniform Transition
open KWZ.Fixed (Site)
open KWZ.Family (Active)
open scoped Classical
noncomputable section

abbrev Token := Option (Bool × Bool)

def icon : Token → Site
  | none => .extra true
  | some (r,c) => .proofAt r c

lemma icon_inj : Function.Injective icon := by
  change ∀ ⦃a b : Token⦄, icon a = icon b → a = b
  decide

lemma icon_ne (t : Token) (r : Bool) : icon t ≠ .point r := by
  rcases t with _|⟨a,b⟩ <;> simp [icon]

lemma icon_active (i : Ix) (t : Token) : Active i (icon t) := by
  rcases t with _|⟨a,b⟩ <;> simp [Active,icon]

lemma pt_active (i : Ix) (r : Bool) : Active i (.point r) := by simp [Active]

variable {X : Type} [Fintype X] {G : SimpleGraph X} {a : Joint X}

def corner (G : SimpleGraph X) (a : Joint X) (i : Ix) : X × X :=
  ((fromLeft G a).1 i,(fromRight G a).1 i)

def bead (G : SimpleGraph X) (a : Joint X) (t : Token) : X :=
  picture G a 0 (icon t)

def packet (G : SimpleGraph X) (a : Joint X) := univ.image (bead G a)

lemma pick_picture (G : SimpleGraph X) (a : Joint X) (i : Ix) (r : Bool) :
    pick (corner G a i) r = picture G a i (.point r) := by cases r <;> rfl

omit [Fintype X] in
lemma mem_resident (v : X) (u : X × X) :
    v ∈ resident u ↔ ∃ r, pick u r = v := by
  simp [resident,Bool.exists_bool,pick,eq_comm]

lemma mem_corner (v : X) (G : SimpleGraph X) (a : Joint X) (i : Ix) :
    v ∈ resident (corner G a i) ↔ ∃ r, picture G a i (.point r) = v := by
  simp only [mem_resident,pick_picture]

lemma mem_packet (v : X) (G : SimpleGraph X) (a : Joint X) :
    v ∈ packet G a ↔ ∃ t, picture G a 0 (icon t) = v := by simp [packet,bead]

lemma bead_mem (G : SimpleGraph X) (a : Joint X) (t : Token) :
    bead G a t ∈ packet G a := mem_image_of_mem _ (mem_univ _)

omit [Fintype X] in
lemma pick_mem (u : X × X) (r : Bool) : pick u r ∈ resident u :=
  (mem_resident _ _).mpr ⟨r,rfl⟩

lemma spoiled.corner_inj (h : spoiled G a) (i : Ix) : Function.Injective (pick (corner G a i)) := by
  intro r s he
  rw [pick_picture,pick_picture] at he
  exact Site.point.inj (h.unique (pt_active i r) (pt_active i s) he).2

lemma spoiled.bead_inj (h : spoiled G a) : Function.Injective (bead G a) := by
  intro t u he
  exact icon_inj (h.unique (icon_active 0 t) (icon_active 0 u) he).2

lemma spoiled.ends (h : spoiled G a) :
    Disjoint (resident (corner G a 0)) (resident (corner G a 1)) := by
  rw [Finset.disjoint_left]
  intro v hv hv'
  obtain ⟨r,hr⟩ := (mem_corner _ _ _ _).mp hv
  obtain ⟨s,hs⟩ := (mem_corner _ _ _ _).mp hv'
  exact (by decide : (0:Ix) ≠ 1) (h.unique (pt_active 0 r) (pt_active 1 s) (hr.trans hs.symm)).1

lemma spoiled.end_packet (h : spoiled G a) (i : Ix) :
    Disjoint (resident (corner G a i)) (packet G a) := by
  rw [Finset.disjoint_left]
  intro v hv hv'
  obtain ⟨r,hr⟩ := (mem_corner _ _ _ _).mp hv
  obtain ⟨s,hs⟩ := (mem_packet _ _ _).mp hv'
  exact icon_ne s r (h.unique (icon_active 0 s) (pt_active i r) (hs.trans hr.symm)).2

def core (G : SimpleGraph X) (a : Joint X) : Finset X :=
  resident (corner G a 0) ∪ resident (corner G a 1) ∪ packet G a

def allSites (G : SimpleGraph X) (a : Joint X) : Finset X :=
  (univ : Finset (Ix × Site)).image fun z => picture G a z.1 z.2

lemma allSites_card (G : SimpleGraph X) (a : Joint X) : #(allSites G a) ≤ 32 := by
  apply card_image_le.trans
  rw [card_univ,Fintype.card_prod]
  decide

lemma allSites_mem (G : SimpleGraph X) (a : Joint X) (i : Ix) (s : Site) :
    picture G a i s ∈ allSites G a := mem_image.mpr ⟨(i,s),mem_univ _,rfl⟩

lemma core_sub (G : SimpleGraph X) (a : Joint X) : core G a ⊆ allSites G a := by
  intro v hv
  rw [core,mem_union,mem_union,mem_corner,mem_corner,mem_packet] at hv
  rcases hv with ((⟨r,rfl⟩|⟨r,rfl⟩)|⟨t,rfl⟩) <;> exact allSites_mem _ _ _ _

def Tint (G : SimpleGraph X) (a : Joint X) (v : X) := decide (v ∈ core G a)

def keep (G : SimpleGraph X) (c : X → Bool) (a : Joint X) :=
  spoiled G a ∧ ∀ v ∈ allSites G a, Tint G a v = c v

variable {c : X → Bool}

lemma keep.color (h : keep G c a) {v : X} (hv : v ∈ core G a) : c v = true := by
  rw [← h.2 _ (core_sub G a hv)]
  exact decide_eq_true hv

lemma keep.no_tail (h : keep G c a) {i : Ix} {s : Site} (hi : i ≠ 0)
    (hs : Active i s) (hv : c (picture G a i s) = true) :
    i = 1 ∧ ∃ r, s = .point r := by
  rw [← h.2 _ (allSites_mem _ _ _ _)] at hv
  have ht : picture G a i s ∈ core G a := of_decide_eq_true hv
  rw [core,mem_union,mem_union,mem_corner,mem_corner,mem_packet] at ht
  rcases ht with ((⟨r,hr⟩|⟨r,hr⟩)|⟨t,ht⟩)
  · exact False.elim (hi (h.1.unique hs (pt_active 0 r) hr.symm).1)
  · have hh := h.1.unique hs (pt_active 1 r) hr.symm
    exact ⟨hh.1,r,hh.2⟩
  · exact False.elim (hi (h.1.unique hs (icon_active 0 t) ht.symm).1)

theorem color_exists [Nonempty X] {ε : ℝ} (h : ε < rate (spoiled G)) :
    ∃ c : X → Bool, ε < 2^32 * rate (keep G c) :=
  color_select (allSites G) (Tint G) (allSites_card G) h

end
end KWZ.Short
