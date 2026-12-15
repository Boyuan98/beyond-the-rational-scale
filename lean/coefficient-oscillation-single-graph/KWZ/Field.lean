import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.GroupTheory.Coset.Card
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination

/-!
# The finite-field graph, with loops removed
The three-point law is proved from the two nonzero kernel values, without
enumerating the common neighbourhood of each pair in the simple graph.
-/

namespace KWZ.FieldModel
open SimpleGraph Finset

variable {F B : Type*} [Field F] [AddCommGroup B] (π : F →+ B)

def Rel (u v : F × B) : Prop := u.2 + v.2 = π (u.1 * v.1)

lemma rel_symm {u v : F × B} (h : Rel π u v) : Rel π v u := by
  unfold Rel at *
  rw [add_comm, mul_comm]
  exact h

def graph : SimpleGraph (F × B) where
  Adj u v := Rel π u v ∧ u ≠ v
  symm _ _ h := ⟨rel_symm π h.1, Ne.symm h.2⟩
  loopless _ h := h.2 rfl

instance [DecidableEq F] [DecidableEq B] : DecidableRel (graph π).Adj := by
  intro u v
  change Decidable (u.2 + v.2 = π (u.1 * v.1) ∧ u ≠ v)
  infer_instance

lemma fst_ne {w u v : F × B} (hu : Rel π w u) (hv : Rel π w v) (hne : u ≠ v) :
    u.1 ≠ v.1 := by
  intro he
  apply hne
  apply Prod.ext he
  apply add_left_cancel (a := w.2)
  unfold Rel at *
  rw [hu, hv, he]

lemma kernel_diff {w z u v : F × B}
    (hw₁ : Rel π w u) (hw₂ : Rel π w v)
    (hz₁ : Rel π z u) (hz₂ : Rel π z v) :
    π ((w.1 - z.1) * (u.1 - v.1)) = 0 := by
  unfold Rel at *
  rw [sub_mul, mul_sub, mul_sub, map_sub, map_sub, map_sub,
      ← hw₁, ← hw₂, ← hz₁, ← hz₂]
  abel

def SmallKernel : Prop := ∀ x : F, π x = 0 → x = 0 ∨ x = 1 ∨ x = -1

lemma triple [CharP F 3] (hk : SmallKernel π) (hB : ∀ b : B, b + b + b = 0)
    {w z u v t : F × B} (hwz : w ≠ z) (huv : u ≠ v) (hut : u ≠ t) (hvt : v ≠ t)
    (hw₁ : Rel π w u) (hw₂ : Rel π w v) (hw₃ : Rel π w t)
    (hz₁ : Rel π z u) (hz₂ : Rel π z v) (hz₃ : Rel π z t) :
    u + v + t = 0 := by
  have h0 := sub_ne_zero.mpr (fst_ne π (rel_symm π hw₁) (rel_symm π hz₁) hwz)
  have h1 := sub_ne_zero.mpr (fst_ne π hw₁ hw₂ huv)
  have h2 := sub_ne_zero.mpr (fst_ne π hw₁ hw₃ hut)
  have h3 := sub_ne_zero.mpr (fst_ne π hw₂ hw₃ hvt)
  let a := (w.1-z.1) * (u.1-v.1)
  let b := (w.1-z.1) * (u.1-t.1)
  have ha : a = 1 ∨ a = -1 :=
    (hk _ (kernel_diff π hw₁ hw₂ hz₁ hz₂)).resolve_left (mul_ne_zero h0 h1)
  have hb : b = 1 ∨ b = -1 :=
    (hk _ (kernel_diff π hw₁ hw₃ hz₁ hz₃)).resolve_left (mul_ne_zero h0 h2)
  have hab : a ≠ b := by
    intro he
    have hdiff := mul_left_cancel₀ h0 he
    exact h3 (sub_eq_zero.mpr (sub_right_inj.mp hdiff))
  have hs : a+b = 0 := by
    rcases ha with ha|ha <;> rcases hb with hb|hb
    · exact (hab (ha.trans hb.symm)).elim
    · rw [ha,hb,add_neg_cancel]
    · rw [ha,hb,neg_add_cancel]
    · exact (hab (ha.trans hb.symm)).elim
  have hfst : u.1 + v.1 + t.1 = 0 := by
    unfold a b at hs
    rw [← mul_add] at hs
    have he := (mul_eq_zero.mp hs).resolve_left h0
    have hc : (3 : F) = 0 := by simpa using CharP.cast_eq_zero F 3
    linear_combination u.1 * hc - he
  apply Prod.ext hfst
  change u.2 + v.2 + t.2 = 0
  calc
    _ = (w.2 + u.2) + (w.2 + v.2) + (w.2 + t.2) - (w.2 + w.2 + w.2) := by abel
    _ = 0 := by
      unfold Rel at *
      rw [hw₁, hw₂, hw₃, hB, sub_zero, ← map_add, ← map_add, ← mul_add, ← mul_add,
        hfst, mul_zero, map_zero]

section Count

variable [Fintype F] [Fintype B] [DecidableEq F] [DecidableEq B]

private def full (u : F × B) : Finset (F × B) :=
  univ.image (fun a : F => (a, π (u.1*a) - u.2))

omit [Fintype B] in
private lemma mem_full (u v : F × B) : v ∈ full π u ↔ Rel π u v := by
  obtain ⟨x,Y⟩ := u
  obtain ⟨a,Z⟩ := v
  simp [full, Rel, eq_comm]
  rw [eq_sub_iff_add_eq, add_comm]

omit [Fintype B] in
private lemma card_full (u : F × B) : #(full π u) = Fintype.card F := by
  rw [full, card_image_of_injective _ (by
    intro a b h; exact congrArg Prod.fst h), card_univ]

omit [Fintype F] [Fintype B] [DecidableEq F] [DecidableEq B] in
private lemma diag (hB : ∀ b : B, b+b+b = 0) (u : F × B) :
    Rel π u u ↔ u.2 = -π (u.1*u.1) := by
  have h : u.2 + u.2 = -u.2 := eq_neg_of_add_eq_zero_left (hB _)
  unfold Rel
  rw [h, neg_eq_iff_eq_neg]

private lemma degree (hB : ∀ b : B, b+b+b = 0) (u : F × B) :
    (graph π).degree u + (if u.2 = -π (u.1*u.1) then 1 else 0) = Fintype.card F := by
  have hn : (graph π).neighborFinset u = (full π u).erase u := by
    ext v
    rw [mem_neighborFinset, mem_erase, mem_full]
    change (Rel π u v ∧ u ≠ v) ↔ _
    rw [and_comm, ne_comm]
  rw [← card_neighborFinset_eq_degree, hn, ← card_full π u]
  split
  · rename_i h
    exact card_erase_add_one ((mem_full π u u).mpr ((diag π hB u).mpr h))
  · rename_i h
    have h' := mt ((mem_full π u u).trans (diag π hB u)).mp h
    rw [erase_eq_of_notMem h', add_zero]

theorem edges (hB : ∀ b : B, b+b+b = 0) :
    2 * #(graph π).edgeFinset + Fintype.card F =
      Fintype.card (F × B) * Fintype.card F := by
  have hd : (∑ u : F × B, if u.2 = -π (u.1*u.1) then 1 else 0 : ℕ) =
      Fintype.card F := by
    rw [Fintype.sum_prod_type]
    simp
  rw [← sum_degrees_eq_twice_card_edges]
  calc
    _ = (∑ u : F × B, (graph π).degree u) +
        ∑ u : F × B, if u.2 = -π (u.1*u.1) then 1 else 0 := by rw [hd]
    _ = _ := by
      rw [← sum_add_distrib]
      simp_rw [degree π hB]
      simp

end Count

section Quot

variable (E : Type) [Field E] [Algebra (ZMod 3) E]

noncomputable def line : AddSubgroup E := (algebraMap (ZMod 3) E).toAddMonoidHom.range

abbrev Coset := E ⧸ line E
noncomputable def proj : E →+ Coset E := QuotientAddGroup.mk' (line E)

lemma card_line : Nat.card (line E) = 3 := by
  have hi : Function.Injective (algebraMap (ZMod 3) E).toAddMonoidHom :=
    (algebraMap (ZMod 3) E).injective
  rw [line, ← Nat.card_congr (AddMonoidHom.ofInjective hi).toEquiv,
      Nat.card_eq_fintype_card, ZMod.card]

lemma card_coset : Nat.card E = Nat.card (Coset E) * 3 := by
  simpa only [card_line] using (line E).card_eq_card_quotient_mul_card_addSubgroup

lemma small : SmallKernel (proj E) := by
  intro x h
  have hm : x ∈ line E := (QuotientAddGroup.eq_zero_iff (N := line E) x).mp h
  obtain ⟨i,rfl⟩ := AddMonoidHom.mem_range.mp hm
  change algebraMap (ZMod 3) E i = 0 ∨ algebraMap (ZMod 3) E i = 1 ∨
    algebraMap (ZMod 3) E i = -1
  have : i = 0 ∨ i = 1 ∨ i = -1 := (show ∀ z : ZMod 3, z = 0 ∨ z = 1 ∨ z = -1 from by decide) i
  rcases this with rfl|rfl|rfl <;> simp

lemma char_three [CharP E 3] (b : Coset E) : b+b+b = 0 := by
  obtain ⟨x,hx⟩ := QuotientAddGroup.mk'_surjective (line E) b
  rw [← hx, ← map_add, ← map_add]
  have hx' : x+x+x = 0 := by
    have hc : (3:E) = 0 := by simpa using CharP.cast_eq_zero E 3
    linear_combination x * hc
  rw [hx', map_zero]

end Quot

end KWZ.FieldModel
