module

public import Audit.TableLoss

/-! The surviving paths retain two light pairs and one incidence with few heavy partners. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Boards
open SimpleGraph Finset Pairing Low FinCount
open scoped Classical
variable {W : Type*} [Fintype W] {G : SimpleGraph W} {D d q : ℕ}

def arms (G : SimpleGraph W) (q : ℕ) := (walks G).filter fun r =>
  light G r.1 r.2.2.1 ∧ light G r.2.1 r.2.2.2 ∧ (r.2.2.1,r.2.2.2) ∉ crowded G 2 q

structure Arm (G : SimpleGraph W) (q : ℕ) (v j A a : W) : Prop where
  base : G.Adj v A
  mid : G.Adj a A
  tip : G.Adj a j
  points : light G v a
  lines : light G A j
  few : (a,j) ∉ crowded G 2 q

theorem arm_mem {v j A a : W} :
    (v,A,a,j) ∈ arms G q ↔ Arm G q v j A a := by
  rw [arms,mem_filter,walk_mem]
  exact ⟨fun ⟨⟨l,m,r⟩,p,t,h⟩ => ⟨l,m.symm,r,p,t,h⟩,
    fun h => ⟨⟨h.base,h.mid.symm,h.tip⟩,h.points,h.lines,h.few⟩⟩

theorem Arm.off {v j A a : W} (h : Arm G q v j A a) : ¬ G.Adj v j :=
  fun he => h.points.ne (h.lines.unique h.base.symm he.symm h.mid.symm h.tip.symm)

theorem arm_count (hl : ∀ x, d ≤ G.degree x) (hd : ∀ x, G.degree x ≤ D) :
    2*G.edgeFinset.card*(d*d) ≤ (arms G q).card + 2*(paths G 2).card*D +
      (crowded G 2 q).card*(D*D) := by
  have hs : walks G ⊆ arms G q ∪ near G ∪ far G ∪ loaded G q := by
    intro r hr
    by_cases h₁ : broad G 2 r.1 r.2.2.1
    · exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hr,h₁⟩)))
    by_cases h₂ : broad G 2 r.2.1 r.2.2.2
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hr,h₂⟩))
    by_cases h₃ : (r.2.2.1,r.2.2.2) ∈ crowded G 2 q
    · exact mem_union_right _ (mem_filter.mpr ⟨hr,h₃⟩)
    exact mem_union_left _ (mem_union_left _ (mem_union_left _
      (mem_filter.mpr ⟨hr,h₁,h₂,h₃⟩)))
  exact (walk_count hl).trans ((card_le_card hs).trans (by
    have ha := (card_union_le (arms G q) (near G))
    have hb := (card_union_le (arms G q ∪ near G) (far G))
    have hc := (card_union_le (arms G q ∪ near G ∪ far G) (loaded G q))
    linarith only [ha,hb,hc,near_le hd,far_le hd,loaded_le (q:=q) hd]))

end Turaudit.Boards
