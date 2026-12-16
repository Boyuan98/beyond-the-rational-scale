module

public import Audit.HeavyPaths

/-! Count ordered failures with a broad point pair or with an incidence
supporting too many broad choices of an extra base. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Low
open Finset Pairing FinCount SimpleGraph
open scoped Classical
variable {W U V : Type*} [Fintype W] (B : Glue.Block U V) (G : SimpleGraph W) (K k q : ℕ)

theorem third : ∀ a b : Option Bool, a≠b → ∃ c, ∀ j, j=a ∨ j=b ∨ j=c := by decide
theorem rest : ∀ a : Option Bool, ∃ b c, ∀ j, j=a ∨ j=b ∨ j=c := by decide

def broadLoss (ab : Option Bool × Option Bool) :=
  (losses B G K).filter fun e =>
    ab.1≠ab.2 ∧ broad G k (point e ab.1) (point e ab.2)

def denseLoss (a : Option Bool) :=
  (losses B G K).filter fun e => (e.w,point e a) ∈ crowded G k q

def remainder := (losses B G K).filter fun e =>
  (∀ a b, a≠b → ¬ broad G k (point e a) (point e b)) ∧
  ∀ a, (e.w,point e a) ∉ crowded G k q

variable {D : ℕ}

theorem broad_bound (deg : ∀ w, G.degree w ≤ D) (ab : Option Bool × Option Bool) :
    (broadLoss B G K k ab).card ≤ (paths G k).card*D := by
  rcases ab with ⟨a,b⟩
  by_cases hab : a=b
  · simp [broadLoss,hab]
  obtain ⟨c,hc⟩ := third a b hab
  apply upper (f:=fun e => ((point e a,point e b),e.w))
  · intro e he
    obtain ⟨ht,_,hb⟩ := mem_filter.mp he
    have hs := ((in_losses _ _ _).mp ht).1
    exact (path_mem _ _).mpr ⟨hb,(hs a).symm,(hs b).symm⟩
  rintro ⟨⟨x,y⟩,j⟩ _
  apply le_trans _ (deg j)
  rw [← G.card_neighborFinset_eq_degree]
  apply card_le_card_of_injOn fun e => point e c
  · intro e he
    obtain ⟨hf,heq⟩ := mem.mp he
    have hs := ((in_losses _ _ _).mp (mem_filter.mp hf).1).1
    change point e c ∈ G.neighborFinset j
    rw [G.mem_neighborFinset,← (Prod.mk.inj heq).2]
    exact hs c
  · intro e he f hf h
    obtain ⟨hab,hw⟩ := Prod.mk.inj ((mem.mp he).2.trans (mem.mp hf).2.symm)
    exact move_eq hw (Prod.mk.inj hab).1 (Prod.mk.inj hab).2 h hc

theorem dense_bound (deg : ∀ w, G.degree w ≤ D) (a : Option Bool) :
    (denseLoss B G K k q a).card ≤ (crowded G k q).card*D^2 := by
  obtain ⟨b,c,hc⟩ := rest a
  apply upper (f:=fun e => (e.w,point e a)) (fun _ he => (mem_filter.mp he).2)
  rintro ⟨j,x⟩ _
  apply le_trans _ (Nat.pow_le_pow_left (deg j) 2)
  rw [← G.card_neighborFinset_eq_degree,sq,← card_product]
  apply card_le_card_of_injOn fun e => (point e b,point e c)
  · intro e he
    obtain ⟨hf,heq⟩ := mem.mp he
    have hs := ((in_losses _ _ _).mp (mem_filter.mp hf).1).1
    change (point e b,point e c) ∈ G.neighborFinset j ×ˢ G.neighborFinset j
    rw [mem_product,G.mem_neighborFinset,G.mem_neighborFinset,← (Prod.mk.inj heq).1]
    exact ⟨hs _,hs _⟩
  · intro e he f hf h
    obtain ⟨hw,ha⟩ := Prod.mk.inj ((mem.mp he).2.trans (mem.mp hf).2.symm)
    exact move_eq hw ha (Prod.mk.inj h).1 (Prod.mk.inj h).2 hc

theorem many {A Z : Type*} [Fintype Z] [DecidableEq A] (R : Z → Finset A) {t : ℕ}
    (h : ∀ z, (R z).card ≤ t) : (univ.biUnion R).card ≤ Fintype.card Z*t :=
  card_biUnion_le.trans ((sum_le_card_nsmul _ _ _ (fun z _ => h z)).trans
    (by simp))

theorem discards (deg : ∀ w, G.degree w ≤ D) :
    Core.failures B G K ≤ (remainder B G K k q).card +
      9*((paths G k).card*D) + 3*((crowded G k q).card*D^2) := by
  let L := remainder B G K k q
  let U := univ.biUnion (broadLoss B G K k)
  let V' := univ.biUnion (denseLoss B G K k q)
  have hu : U.card ≤ 9*((paths G k).card*D) := by simpa using many _ (broad_bound B G K k deg)
  have hv : V'.card ≤ 3*((crowded G k q).card*D^2) := by
    simpa using many _ (dense_bound B G K k q deg)
  have h : losses B G K ⊆ L ∪ U ∪ V' := by
    intro e he
    by_cases hv' : ∀ a, (e.w,point e a) ∉ crowded G k q
    · apply mem_union_left
      by_cases hu' : ∀ a b, a≠b → ¬ broad G k (point e a) (point e b)
      · exact mem_union_left _ (mem_filter.mpr ⟨he,hu',hv'⟩)
      push Not at hu'
      obtain ⟨a,b,hne,hb⟩ := hu'
      exact mem_union_right _ (mem_biUnion.mpr ⟨(a,b),mem_univ _,mem_filter.mpr ⟨he,hne,hb⟩⟩)
    · push Not at hv'
      obtain ⟨a,ha⟩ := hv'
      exact mem_union_right _ (mem_biUnion.mpr ⟨a,mem_univ _,mem_filter.mpr ⟨he,ha⟩⟩)
  rw [failures_eq]
  exact ((card_le_card h).trans (card_union_le _ _)).trans
    (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add_left hu _)) hv)

end Turaudit.Low
