import KWZ.FamilyGraph
import KWZ.Field

/-!
# A graph of codegree at most two over any finite field of odd characteristic
Vertices are a field element and a nonzero square. The relation is
Y * B = (x + a)^2, with loops removed.
-/
namespace KWZ.Two
open SimpleGraph Finset
open scoped Classical
noncomputable section

abbrev Square (F : Type*) [Field F] := {x : F // x ≠ 0 ∧ ∃ a : F, a^2 = x}
abbrev Pair (F : Type*) [Field F] := F × Square F

variable {F : Type*} [Field F]

def root (x : Square F) := Classical.choose x.property.2

lemma root_sq (x : Square F) : (root x)^2 = x.val := Classical.choose_spec x.property.2

lemma root_ne (x : Square F) : root x ≠ 0 := by
  intro he
  apply x.property.1
  rw [← root_sq x,he]
  norm_num

def signed (a : Square F × Bool) : {x : F // x ≠ 0} :=
  ⟨if a.2 then root a.1 else -root a.1,by split <;> simp [root_ne]⟩

lemma signed_sq (a : Square F × Bool) : (signed a).val^2 = a.1.val := by
  rcases a with ⟨a,_|_⟩ <;> simp [signed,root_sq]

lemma signed_bij (h₂ : (2:F) ≠ 0) : Function.Bijective (signed (F := F)) := by
  constructor
  · rintro ⟨x,c⟩ ⟨y,b⟩ he
    have hx : x = y := Subtype.ext (by
      rw [← show (signed (x,c)).val^2 = x.val from signed_sq _,
        ← show (signed (y,b)).val^2 = y.val from signed_sq _,he])
    subst y
    have hn : root x ≠ -root x := fun e => (mul_ne_zero h₂ (root_ne x))
      (by rw [two_mul,← eq_neg_iff_add_eq_zero]; exact e)
    cases c <;> cases b <;> simp [signed,Subtype.ext_iff,hn,Ne.symm hn] at he ⊢
  · rintro ⟨a,ha⟩
    let x : Square F := ⟨a^2,pow_ne_zero 2 ha,⟨a,rfl⟩⟩
    have h : a^2 = (root x)^2 := (root_sq x).symm
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h|h
    · exact ⟨(x,true),Subtype.ext h.symm⟩
    · exact ⟨(x,false),Subtype.ext h.symm⟩

lemma card_square [Fintype F] (h₂ : (2:F) ≠ 0) :
    Fintype.card (Square F) * 2 = Fintype.card F - 1 := by
  have h := Fintype.card_congr (Equiv.ofBijective signed (signed_bij h₂))
  rw [Fintype.card_prod,Fintype.card_bool] at h
  refine h.trans ?_
  simpa only [Fintype.card_subtype_eq] using Fintype.card_subtype_compl (fun a : F => a = 0)

def Related (u v : Pair F) := u.2.val*v.2.val = (u.1+v.1)^2

def graph (F : Type*) [Field F] : SimpleGraph (Pair F) where
  Adj u v := Related u v ∧ u ≠ v
  symm u v h := ⟨by unfold Related; rw [mul_comm,add_comm]; exact h.1,h.2.symm⟩
  loopless _ h := h.2 rfl

variable {w z u v t : Pair F}

lemma fst_ne (hu : Related w u) (hv : Related w v) (hn : u ≠ v) : u.1 ≠ v.1 := by
  intro he
  apply hn
  refine Prod.ext he (Subtype.ext (mul_left_cancel₀ w.2.property.1 ?_))
  rw [hu,hv,he]

lemma same (hw : Related w u) (hz : Related z u) :
    z.2.val * (w.1 + u.1)^2 = w.2.val * (z.1 + u.1)^2 := by
  rw [← hw,← hz,mul_left_comm]

lemma slope (hw : Related w u) (hz : Related z u)
    (hw' : Related w v) (hz' : Related z v) (hn : u ≠ v) :
    z.2.val * (2*w.1 + u.1 + v.1) = w.2.val * (2*z.1 + u.1 + v.1) := by
  apply mul_right_cancel₀ (sub_ne_zero.mpr (fst_ne hw hw' hn))
  linear_combination (same hw hz) - (same hw' hz')

theorem no_three (h₂ : (2:F) ≠ 0) (hwz : w ≠ z) (huv : u ≠ v) (hut : u ≠ t) (hvt : v ≠ t)
    (hw : Related w u) (hw' : Related w v) (hw'' : Related w t)
    (hz : Related z u) (hz' : Related z v) (hz'' : Related z t) : False := by
  have h := slope hw hz hw' hz' huv
  have h' := slope hw hz hw'' hz'' hut
  have ha : z.2.val = w.2.val := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr (fst_ne hw' hw'' hvt))
    linear_combination h - h'
  rw [ha] at h
  have he := mul_left_cancel₀ w.2.property.1 h
  exact hwz (Prod.ext (mul_left_cancel₀ h₂ (add_right_cancel (add_right_cancel he)))
    (Subtype.ext ha.symm))

end
end KWZ.Two
