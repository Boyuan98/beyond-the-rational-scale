module

public import Audit.PublicQuestion
public import Audit.IrrationalSharp

/-! Open up both inequalities, including attainment on Fin n, and convert ordinary copies in both directions. No induced condition is imposed. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Result
open SimpleGraph
open scoped Classical
theorem copy_iff {m n : ℕ} (F : SimpleGraph (Fin m)) (G : SimpleGraph (Fin n)) :
    F ⊑ G ↔ ∃ f : Fin m → Fin n, Function.Injective f ∧
      ∀ x y, F.Adj x y → G.Adj (f x) (f y) := by
  constructor
  · rintro ⟨g⟩
    exact ⟨g.toHom,g.injective,fun _ _ => g.toHom.map_adj⟩
  · rintro ⟨f,hf,he⟩
    exact ⟨⟨⟨f,fun {x y} => he x y⟩,hf⟩⟩

theorem attained {m : ℕ} {F : SimpleGraph (Fin m)} (h : ¬F.IsAcyclic) (n : ℕ) :
    ∃ G : SimpleGraph (Fin n), F.Free G ∧ extremalNumber n F ≤ G.edgeFinset.card := by
  have hF : F ≠ ⊥ := by
    intro he
    exact h (he.symm ▸ (isAcyclic_bot : (⊥ : SimpleGraph (Fin m)).IsAcyclic))
  obtain ⟨G,d,hG⟩ := exists_isExtremal_free (V:=Fin n) hF
  let : DecidableRel G.Adj := d
  have he := (extremalNumber_le_iff (V:=Fin n) F G.edgeFinset.card).mpr hG.2
  rw [Fintype.card_fin] at he
  refine ⟨G,hG.1,?_⟩
  convert he using 1
  congr 2
  exact Subsingleton.elim _ _

theorem ordinary_hosts : OrdinaryProblem := by
  obtain ⟨K,hK⟩ := theorem_1_1
  refine ⟨K,?_⟩
  intro k hk hp hr a
  obtain ⟨hi,hl,hu,m,F,hc,hb,h4,hy,c,C,N,hc',hC,hN,he⟩ := hK k hk hp hr
  refine ⟨hi,hl,hu,m,F,hc,hb,mt (copy_iff _ _).mpr h4,
    not_isAcyclic_iff_exists_isCycle.mp hy,c,C,N,hc',hC,hN,?_⟩
  intro n hn
  obtain ⟨hl',hu'⟩ := he n hn
  obtain ⟨G,hG,hed⟩ := attained hy n
  refine ⟨⟨G,mt (copy_iff _ _).mpr hG,hl'.trans (by exact_mod_cast hed)⟩,?_⟩
  intro H hH
  apply (copy_iff _ _).mp
  apply IsContained.of_extremalNumber_lt_card_edgeFinset
  rw [Fintype.card_fin]
  exact_mod_cast hu'.trans_lt hH

end Turaudit.Result
