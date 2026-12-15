import KWZ.Slots
import KWZ.Peel

/-! # The two-row transition shape -/
namespace KWZ.Transition
open SimpleGraph Finset Fixed KWZ.Walk
open scoped Classical
noncomputable section
variable {X : Type*} {G : SimpleGraph X}

abbrev Extra (X : Type*) := (X × X) × X
abbrev Payload (X : Type*) := X × Extra X × Extra X
abbrev Weight (X : Type*) := X → X → X → Extra X → ℝ

def pick {Y : Type*} (w : Y × Y) : Bool → Y
  | false => w.1
  | true => w.2

def headList (x u : X) (p : Extra X) : List X := [x,u,p.1.1,p.1.2,p.2]
def tailList (y t : X) (q : Extra X) : List X := [y,t,q.1.1,q.1.2]

def disjoint (x u y t : X) (p q : Extra X) : Prop :=
  List.Disjoint (headList x u p) (tailList y t q)

def resident (a : X × X) : Finset X := {a.1,a.2}
def colors (e : Payload X) : Finset X :=
  {e.1,e.2.1.2,e.2.1.1.1,e.2.1.1.2,e.2.2.1.1,e.2.2.1.2}

def valid (G : SimpleGraph X) (b x u : X) (p : Extra X) : Prop :=
  (b :: headList x u p).Nodup ∧
    ∀ c, G.Adj x (pick p.1 c) ∧ G.Adj u (pick p.1 c) ∧
      G.Adj b (pick p.1 c) ∧ G.Adj p.2 (pick p.1 c)

def paired (w : Weight X) : Net (X × X) (Payload X) :=
  fun a d e => if disjoint a.1 d.1 a.2 d.2 e.2.1 e.2.2
    then w e.1 a.1 d.1 e.2.1 * w e.1 a.2 d.2 e.2.2 else 0

structure Sound (G : SimpleGraph X) (w : Weight X) : Prop where
  nn : ∀ b x u p, 0 ≤ w b x u p
  rev : ∀ b x u p, w b x u p = w b u x p
  legal : ∀ b x u p, w b x u p ≠ 0 → valid G b x u p

lemma disjoint_rev (x u y t : X) (p q : Extra X) :
    disjoint x u y t p q ↔ disjoint u x t y p q := by
  simp only [disjoint,List.Disjoint,headList,tailList,List.mem_cons]
  grind

lemma pair_nn {w : Weight X} (h : Sound G w) (a d : X × X) (e : Payload X) :
    0 ≤ paired w a d e := by
  unfold paired
  split
  · exact mul_nonneg (h.nn _ _ _ _) (h.nn _ _ _ _)
  · exact le_rfl

lemma pair_symm {w : Weight X} (h : Sound G w) (a d : X × X) (e : Payload X) :
    paired w a d e = paired w d a e := by
  unfold paired
  rw [disjoint_rev a.1 d.1 a.2 d.2,h.rev _ a.1 d.1,h.rev _ a.2 d.2]

def joined (a d : X × X) (e : Payload X) : List X :=
  e.1 :: (headList a.1 d.1 e.2.1 ++ tailList a.2 d.2 e.2.2)

lemma Sound.shape {w : Weight X} (h : Sound G w) {a d : X × X} {e : Payload X}
    (hp : paired w a d e ≠ 0) :
    (joined a d e).Nodup ∧ valid G e.1 a.1 d.1 e.2.1 ∧ valid G e.1 a.2 d.2 e.2.2 := by
  unfold paired at hp
  split at hp
  · rename_i hd
    obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp hp
    have hx := h.legal _ _ _ _ h₁
    have hy := h.legal _ _ _ _ h₂
    refine ⟨?_,hx,hy⟩
    obtain ⟨hx₁,hx₂⟩ := List.nodup_cons.mp hx.1
    obtain ⟨hy₁,hy₂⟩ := List.nodup_cons.mp hy.1
    have ht : (tailList a.2 d.2 e.2.2).Nodup :=
      List.Nodup.of_append_left (l₂ := [e.2.2.2]) hy₂
    apply List.Nodup.cons _ (List.Nodup.append hx₂ ht hd)
    simp only [List.mem_append,not_or]
    exact ⟨hx₁,fun hh => hy₁ (List.mem_append_left [e.2.2.2] hh)⟩
  · contradiction

def ord : Site → Fin 10
  | .point false => 1
  | .point true => 6
  | .extra false => 5
  | .extra true => 0
  | .proofAt false false => 3
  | .proofAt false true => 4
  | .proofAt true false => 8
  | .proofAt true true => 9

lemma ord_inj : Function.Injective ord := by
  change ∀ ⦃s t : Site⦄, ord s = ord t → s = t
  decide
  
def atSite (a : X × X) (e : Payload X) : Site → X
  | .point r => pick a r
  | .extra r => pick (e.2.1.2,e.1) r
  | .proofAt r c => pick (pick e.2 r).1 c

lemma atSite_get (a d : X × X) (e : Payload X) (s : Site) :
    atSite a e s = (joined a d e).get (ord s) := by
  cases s with
  | point r => cases r <;> rfl
  | extra r => cases r <;> rfl
  | proofAt r c => cases r <;> cases c <;> rfl

lemma atSite_mem (a d : X × X) (e : Payload X) (s : Site) :
    tag resident colors (a,d,e) (atSite a e s) := by
  cases s with
  | point r => cases r <;> simp [tag,resident,atSite,pick]
  | extra r => cases r <;> simp [tag,colors,atSite,pick]
  | proofAt r c => cases r <;> cases c <;> simp [tag,colors,atSite,pick]

end
end KWZ.Transition
