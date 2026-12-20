module

public import Audit.CommonPair

/-! Sampling neighbours in §11.4, with multiplicity via a finite
sample space. The two samples are ordered and may coincide; such
outcomes are failures. No independence of the three failure events. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Glue
open SimpleGraph Finset
open scoped Classical
variable {U V W Ω : Type*} [Fintype Ω] {B : Block U V} {G : SimpleGraph W} {K b : ℕ}
    {t : Fin 3 → W}

def bad (B : Block U V) (G : SimpleGraph W) (K : ℕ) (x : Ω → W) (p : W) :=
  univ.filter fun a : Ω × Ω => ¬ Available B G K ![p,x a.1,x a.2]

theorem forbidden_card (x : Ω → W) (S : Finset W) {d : ℕ}
    (m : ∀ v, (univ.filter (fun a => x a=v)).card ≤ d) :
    (univ.filter (fun a => x a ∈ S)).card ≤ S.card*d := by
  let T := fun v => univ.filter (fun a => x a=v)
  have he : univ.filter (fun a => x a ∈ S) ⊆ S.biUnion T := by
    intro a h
    exact mem_biUnion.mpr ⟨x a,(mem_filter.mp h).2,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  exact ((card_le_card he).trans card_biUnion_le).trans
    (sum_le_card_nsmul _ _ _ (fun v _ => m v))

theorem find_pair (x : Ω → W) {d : ℕ} (S : Finset W) (hs : S.card ≤ b)
    (m : ∀ v, (univ.filter (fun a => x a=v)).card ≤ d)
    (small : 8*b*d < Fintype.card Ω)
    (good : ∀ i, 4*(bad B G K x (t i)).card ≤ (Fintype.card Ω)^2) :
    ∃ u, (∀ a, u a ∉ S) ∧ Common B G K t u := by
  let T := univ.filter fun a => x a ∈ S
  let F := (T ×ˢ (univ : Finset Ω)) ∪ (univ ×ˢ T)
  let A := univ.biUnion (fun i => bad B G K x (t i))
  have hT : T.card ≤ b*d := (forbidden_card x S m).trans (Nat.mul_le_mul_right d hs)
  have hF : 4*F.card < (Fintype.card Ω)^2 := by
    have hp : 0 < Fintype.card Ω := (Nat.zero_le _).trans_lt small
    calc
      _ ≤ 4*((T ×ˢ (univ : Finset Ω)).card + ((univ : Finset Ω) ×ˢ T).card) :=
        Nat.mul_le_mul_left _ (card_union_le _ _)
      _ = 8*T.card*Fintype.card Ω := by rw [card_product,card_product,card_univ];ring
      _ < _ := by
        rw [sq]
        apply Nat.mul_lt_mul_of_pos_right _ hp
        rw [mul_assoc] at small
        omega
  have hA : 4*A.card ≤ 3*(Fintype.card Ω)^2 := by
    apply (Nat.mul_le_mul_left 4 (card_biUnion_le (s:=univ)
      (t:=fun i => bad B G K x (t i)))).trans
    rw [mul_sum]
    simpa using (sum_le_sum (s:=univ) (f:=fun i => 4*(bad B G K x (t i)).card)
      (g:=fun _ => (Fintype.card Ω)^2) (fun i _ => good i))
  have h : ¬ (univ : Finset (Ω × Ω)) ⊆ A ∪ F := by
    intro he
    have hh := (card_le_card he).trans (card_union_le _ _)
    rw [card_univ,Fintype.card_prod,← sq] at hh
    omega
  obtain ⟨⟨v,w⟩,_,hh⟩ := not_subset.mp h
  refine ⟨fun a => if a then x w else x v,?_,?_⟩
  · rintro (_|_) he
    · exact hh (mem_union_right _ (mem_union_left _ (mem_product.mpr
        ⟨mem_filter.mpr ⟨mem_univ _,he⟩,mem_univ _⟩)))
    · exact hh (mem_union_right _ (mem_union_right _ (mem_product.mpr
        ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,he⟩⟩)))
  · intro i
    by_contra hi
    exact hh (mem_union_left _ (mem_biUnion.mpr
      ⟨i,mem_univ _,mem_filter.mpr ⟨mem_univ _,hi⟩⟩))

theorem sample [Fintype U] [Fintype V] (x : Ω → W) {d : ℕ}
    (budget : b+Fintype.card (vertices (triple B)) ≤ K)
    (ht : Function.Injective t) (m : ∀ v, (univ.filter (fun a => x a=v)).card ≤ d)
    (small : 8*b*d < Fintype.card Ω)
    (good : ∀ i, 4*(bad B G K x (t i)).card ≤ (Fintype.card Ω)^2) :
    Available (triple B) G b t :=
  common_pair budget ht (fun S hs _ => find_pair x S hs m small good)

end Turaudit.Glue
