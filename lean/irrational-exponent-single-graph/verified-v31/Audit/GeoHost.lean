module

public import Audit.GeoMixing

/-! Only a map preserving incidences is required. Extra projective incidences can increase the projective sum. Dualization and restriction preserve this one-sided hypothesis. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.GeoMix
open SimpleGraph Finset PG Module
open scoped Classical
open LeafSupply Pairing Transport
variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
    {G : SimpleGraph W} {P L S : Finset W} {r : Reps K V ↥P ↥L}
    {h N : ℝ} {q : ℕ}

def Realizes (G : SimpleGraph W) (P L : Finset W) (r : Reps K V ↥P ↥L) :=
  ∀ x : ↥P, ∀ l : ↥L, G.Adj x.val l.val → onLine r x l

theorem Realizes.dual (hh : Realizes G P L r) : Realizes G L P r.dual :=
  fun l x ha => hh x l ha.symm

def includeSet (hs : S ⊆ P) (x : ↥S) : ↥P := ⟨x.val,hs x.property⟩

theorem incl (hs : S ⊆ P) : Function.Injective (includeSet hs) :=
  fun _ _ h => Subtype.ext (congrArg (fun y : ↥P => y.val) h)

theorem Realizes.rows (hh : Realizes G P L r) (hs : S ⊆ P) :
    Realizes G S L (r.restrict (includeSet hs) id (incl hs) Function.injective_id) :=
  fun x l ha => hh (includeSet hs x) l ha

theorem Realizes.degree (hh : Realizes G P L r) (x : ↥P) :
    ((near G L x.val).card:ℝ) ≤ load r (r.pt x) := by
  unfold near load
  rw [← sum_boole,← sum_coe_sort L]
  apply sum_le_sum
  intro l _
  by_cases ha : G.Adj x.val l.val
  · have hz := hh x l ha
    unfold onLine at hz
    simp [hit,ha,hz]
  · simp [hit,ha]
    split <;> norm_num

theorem Realizes.total (hh : Realizes G P L r) :
    ((choices P (near G L)).card:ℝ) ≤ edges r := by
  rw [choice_sum,← sum_coe_sort P]
  exact sum_le_sum fun x _ => hh.degree x

theorem Realizes.deviation [Fintype K] [FiniteDimensional K V]
    (hh : Realizes G P L r) (hd : finrank K V=3) (hm : Dense G h P L)
    (hl : (L.card:ℝ)<h*Fintype.card K/2) (hp : 0<h) :
    ((P.card:ℝ)*(h/4))^2 < (P.card:ℝ)*((Fintype.card K:ℝ)*L.card) ∨ P=∅ := by
  by_cases hz : P=∅
  · exact .inr hz
  left
  have hu : (0:ℝ)<P.card := by exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr hz)
  have hk : (0:ℝ)<Fintype.card K := by exact_mod_cast Fintype.card_pos
  have he := mixing r hd
  rw [Fintype.card_coe,Fintype.card_coe] at he
  have hv : (P.card:ℝ)*(h/4) < edges r - (P.card:ℝ)*L.card/Fintype.card K := by
    have h₁ : (P.card:ℝ)*L.card/Fintype.card K < P.card*(h/2) := by
      rw [div_lt_iff₀ hk]
      linarith only [mul_lt_mul_of_pos_left hl hu]
    linarith only [h₁,hm.trans hh.total]
  exact (pow_lt_pow_left₀ hv (by positivity) (by decide : (2:ℕ)≠0)).trans_le he

end Turaudit.GeoMix
