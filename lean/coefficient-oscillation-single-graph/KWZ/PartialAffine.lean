import KWZ.PartialTable

/-!
# An affine law on a symmetric partial triple system
Finite form of the passage in Wang–Zhao, Lemma 4.2.
The given injection or map need not arise from a specific choice of group representatives.
-/
namespace KWZ.Stability.PartialTable
open Equiv
noncomputable section
universe w
variable {X : Type w} {K : Type*} [AddCommGroup K] {s : Table X}

def Turn (s : Table X) : Prop :=
  ∀ a b c, s a b = some c → s a c = some b

def shift (s : Table X) (e : X) : Table X :=
  fun a b => (s a b).bind (s e)

def AffineLaw (s : Table X) (U : X → Prop) (φ : X → K) (h : K) (p : X × X) : Prop :=
  ∃ c, s p.1 p.2 = some c ∧ U p.1 ∧ U p.2 ∧ U c ∧ φ c = h - φ p.1 - φ p.2

lemma turn_inj (ht : Turn s) : RowInjective s := by
  intro a x y z hx hy
  exact Option.some.inj ((ht _ _ _ hx).symm.trans (ht _ _ _ hy))

lemma shift_spec {a b e c : X} (h : shift s e a b = some c) :
    ∃ u, s a b = some u ∧ s e u = some c := by
  unfold shift at h
  cases hv : s a b with
  | none => simp [hv] at h
  | some u => exact ⟨u,rfl,by simpa [hv] using h⟩

lemma shift_inj (ht : Turn s) (e : X) : RowInjective (shift s e) := by
  intro a x y z hx hy
  obtain ⟨u,hu,hu'⟩ := shift_spec hx
  obtain ⟨v,hv,hv'⟩ := shift_spec hy
  have h := turn_inj ht e _ _ _ hu' hv'
  exact turn_inj ht a _ _ u hu (h.symm ▸ hv)

def fill (s : Table X) (x y : X) : X := (s x y).getD y

lemma fill_spec {a b c : X} (h : s a b = some c) : fill s a b = c := by
  simp [fill,h]

lemma inv_fill (ht : Turn s) (x y : X) : fill s x (fill s x y) = y := by
  cases h : s x y with
  | none => simp [fill,h]
  | some c => rw [fill_spec h,fill_spec (ht _ _ _ h)]

def perm (ht : Turn s) (x : X) : Perm X where
  toFun := fill s x
  invFun := fill s x
  left_inv := inv_fill ht x
  right_inv := inv_fill ht x

variable [Fintype X]

theorem affine_of_sum (ht : Turn s) (hs : ∀ a b, s a b = s b a)
    (e : X) (U : X → Prop) (φ : X → K) :
    ∃ h : K, err (AffineLaw s U φ h) ≤ 3*err (Defined s) + 6*err (AddLaw (shift s e) U φ) := by
  let T := perm ht
  have he : Extends s T := fun _ _ _ h => fill_spec h
  have hi : ∀ x y, T x (T x y) = y := inv_fill ht
  have hsy := symmetry he hs
  have hsum : err (sumLaw φ U T (T e)) ≤ err (AddLaw (shift s e) U φ) := by
    apply err_mono
    rintro p ⟨u,hu,hp⟩
    obtain ⟨v,hv,hv'⟩ := shift_spec hu
    rw [sumLaw,he _ _ _ hv,he _ _ _ hv']
    exact hp
  haveI : Nonempty X := ⟨e⟩
  obtain ⟨h,hh⟩ := affine_count φ U T (T e) hi Fintype.card_pos
  refine ⟨h,?_⟩
  apply le_trans (err_mono ?_) ((err_and (Defined s) (tripleLaw φ U T h)).trans (by omega))
  rintro p ⟨⟨c,hc⟩,ha,hb,htc,_,hv⟩
  exact ⟨c,hc,ha,hb,he _ _ _ hc ▸ htc,he _ _ _ hc ▸ hv⟩

theorem partial_affine_recovery (ht : Turn s) (hs : ∀ a b, s a b = s b a)
    (e : X) {t : ℕ} (hn : 192*t < Fintype.card X)
    (hd : err (Defined (shift s e)) ≤ t^2) (ha : err (Assoc (shift s e)) ≤ t^3) :
    ∃ (G : Type w) (_ : AddCommGroup G) (_ : Finite G)
      (U : X → Prop) (φ : X → G) (h : G), err U ≤ 3*t ∧ Set.InjOn φ {x | U x} ∧
      Fintype.card X ≤ Nat.card G + 3*t ∧
      Nat.card G * Fintype.card X ≤ Fintype.card X * Fintype.card X + Nat.card G * (6*t) ∧
      err (AddLaw (shift s e) U φ) ≤ 12*t*Fintype.card X + t^2 ∧
      err (AffineLaw s U φ h) ≤ 72*t*Fintype.card X + 9*t^2 := by
  have hsym : ∀ a b, shift s e a b = shift s e b a := by
    intro a b
    rw [shift,shift,hs a b]
  obtain ⟨G,g,f,U,φ,hu,hi,hl,hr,hadd⟩ := partial_recovery (shift_inj ht e) hsym hn hd ha
  obtain ⟨h,hh⟩ := affine_of_sum ht hs e U φ
  have hd' : err (Defined s) ≤ t^2 := by
    apply le_trans (err_mono ?_) hd
    rintro p ⟨u,hu⟩
    obtain ⟨v,hv,_⟩ := shift_spec hu
    exact ⟨v,hv⟩
  refine ⟨G,g,f,U,φ,h,hu,hi,hl,hr,hadd,hh.trans ?_⟩
  nlinarith only [hd',hadd]

end
end KWZ.Stability.PartialTable
