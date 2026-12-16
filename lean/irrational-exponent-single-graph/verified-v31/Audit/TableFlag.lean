module

public import Audit.TableFans

/-! Record a forbidden ordered pair of internal points, the terminal line, the base vertex, and the third point. At threshold two, these data determine all three intervening lines. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Boards
open SimpleGraph Finset Pairing Low FinCount
open scoped Classical
variable {W : Type*} [Fintype W] {G : SimpleGraph W} {D d q : ℕ}

theorem fan_ext {r s : Fan W} (hr : r ∈ fans G q) (hs : s ∈ fans G q)
    (hv : r.1.1=s.1.1) (hj : r.1.2=s.1.2) (ha : ∀ i, (r.2 i).2=(s.2 i).2) : r=s := by
  refine Prod.ext (Prod.ext hv hj) (funext fun i => Prod.ext ?_ (ha i))
  have ht := fan_mem.mp hr i
  have hu := fan_mem.mp hs i
  exact ht.points.unique ht.base ht.mid (hv.symm ▸ hu.base) (by rw [ha];exact hu.mid)

def flagged (G : SimpleGraph W) (q : ℕ) (i j : Fin 3) :=
  (fans G q).filter fun r => i≠j ∧ broad G 2 (r.2 i).2 (r.2 j).2

theorem flag_bound (hd : ∀ x, G.degree x ≤ D) (i j : Fin 3) :
    (flagged G q i j).card ≤ (paths G 2).card*(Fintype.card W*D) := by
  by_cases he : i=j
  · simp [flagged,he]
  obtain ⟨k,hk⟩ := (show ∀ i j : Fin 3, i≠j → ∃ k, ∀ t, t=i ∨ t=j ∨ t=k by decide) i j he
  let T : (W × W) × W → Finset (W × W) := fun p => univ ×ˢ G.neighborFinset p.2
  have hh : ∀ p, (T p).card ≤ Fintype.card W*D := by
    intro p
    unfold T
    rw [card_product,card_univ,card_neighborFinset_eq_degree]
    exact Nat.mul_le_mul_left _ (hd _)
  apply le_trans _ (choices_le (S:=paths G 2) (T:=T) fun z _ => hh z)
  apply card_le_card_of_injOn fun r => ((((r.2 i).2,(r.2 j).2),r.1.2),r.1.1,(r.2 k).2)
  · intro r h
    obtain ⟨ht,_,hp⟩ := mem_filter.mp h
    have ha := fan_mem.mp ht
    exact mem_choices.mpr ⟨(path_mem G 2).mpr ⟨hp,(ha i).tip,(ha j).tip⟩,
      mem_product.mpr ⟨mem_univ _,(G.mem_neighborFinset _ _).mpr (ha k).tip.symm⟩⟩
  · intro r hr s hs heq
    simp only [Prod.mk.injEq] at heq
    apply fan_ext (mem_filter.mp hr).1 (mem_filter.mp hs).1 heq.2.1 heq.1.2
    intro t
    rcases hk t with rfl|rfl|rfl
    · exact heq.1.1.1
    · exact heq.1.1.2
    · exact heq.2.2

end Turaudit.Boards
