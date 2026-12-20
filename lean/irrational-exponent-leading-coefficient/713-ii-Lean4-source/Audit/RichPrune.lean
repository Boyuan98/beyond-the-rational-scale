module

public import Audit.RichBase
public import Audit.TwoCuts

/-! The common third point belongs to both projections. Remove thin projected fibres globally, paying for the two supports only once. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Rich
open Finset SimpleGraph Cubic
open scoped Classical
variable {W : Type*} {T : Finset (Tri W)} {M d k : ℕ}

def fan (T : Finset (Tri W)) (b : Bool) (q : W × W) := FinCount.slice T (proj b) q

def Dense (T : Finset (Tri W)) (k : ℕ) :=
  ∀ b, ∀ u ∈ T, k ≤ (fan T b (proj b u)).card

theorem prune (h : Groups T M d) (ht : 0<T.card) (hc : 10*(M*d)*k ≤ T.card) :
    ∃ U : Finset (Tri W), U ⊆ T ∧ U.Nonempty ∧ 3*T.card ≤ 5*U.card ∧ Dense U k := by
  have sums : ∀ F : Finset (Tri W), (∑ _ ∈ F, (1:ℝ)) = F.card := by simp
  let d₀ : DecidableEq (W × W) := inferInstance
  have hl : ∀ b (δ : DecidableEq (W × W)),
      10*((@Finset.image _ _ δ (proj b) T).card:ℝ)*k ≤ ∑ _ ∈ T, (1:ℝ) := by
    intro b δ
    rw [sums,Subsingleton.elim δ d₀]
    exact_mod_cast (Nat.mul_le_mul_right k (Nat.mul_le_mul_left 10 (h.menu_size b))).trans hc
  have ht' : 2*(∑ _ ∈ T, (1:ℝ)) < 5*(∑ _ ∈ T, (1:ℝ)) := by
    rw [sums]
    exact_mod_cast (show 2*T.card < 5*T.card by omega)
  obtain ⟨U,hu,hn,he,ht₀,ht₁⟩ := Peel.two_tests (proj false) (proj true)
    (fun _ => 1) (Subset.refl T) (fun _ _ => zero_le_one) (Nat.cast_nonneg k)
    (Nat.cast_nonneg k) (hl false _) (hl true _) ht'
  rw [sums,sums] at he
  have hi : 3*(T.card:ℝ) ≤ 5*U.card := by linarith
  refine ⟨U,hu,hn,by exact_mod_cast hi,?_⟩
  intro b u h₀
  have ha : (k:ℝ) ≤ Peel.degree (proj b) (fun _ => 1) U (proj b u) := by
    have hi' : ∀ δ, proj b u ∈ @Finset.image _ _ δ (proj b) U := by
      intro δ
      exact mem_image_of_mem _ h₀
    cases b
    · exact (ht₀ _ (hi' _)).1
    · exact (ht₁ _ (hi' _)).1
  unfold Peel.degree at ha
  rw [sums] at ha
  exact Nat.cast_le.mp ha

theorem fan_small (h : Groups T M d) (b : Bool) (q : W × W) :
    (fan T b q).card ≤ M := by
  apply le_trans _ (h.size (!b))
  apply card_le_card_of_injOn (pt (!b))
  · exact fun _ hu => mem_image_of_mem _ (FinCount.mem.mp hu).1
  · intro u hu v hv he
    have hj := (FinCount.mem.mp hu).2.trans (FinCount.mem.mp hv).2.symm
    cases b <;> exact proj_ext he hj

theorem fan_large (h : Dense T k) (b : Bool) (q : W × W) :
    (fan T b q).card*k ≤ (FinCount.slice T label q.2).card := by
  let A := fan T b q
  let L := fun u => fan T (!b) (proj (!b) u)
  apply le_trans (Low.choices_ge A L le_rfl (fun u hu => h _ _ (FinCount.mem.mp hu).1))
  apply card_le_card_of_injOn Prod.snd
  · rintro ⟨u,v⟩ huv
    obtain ⟨hu,hv⟩ := Pairing.mem_choices.mp huv
    have h₁ := congrArg Prod.snd (FinCount.mem.mp hv).2
    change label v = label u at h₁
    have h₂ := congrArg Prod.snd (FinCount.mem.mp hu).2
    change label u = q.2 at h₂
    exact FinCount.mem.mpr ⟨(FinCount.mem.mp hv).1,h₁.trans h₂⟩
  · rintro ⟨u,v⟩ hu ⟨u',v'⟩ hu' (he : v=v')
    subst v'
    obtain ⟨hx,hy⟩ := Pairing.mem_choices.mp hu
    obtain ⟨hx',hy'⟩ := Pairing.mem_choices.mp hu'
    have h₁ := congrArg Prod.fst ((FinCount.mem.mp hx).2.trans (FinCount.mem.mp hx').2.symm)
    have h₂ := (FinCount.mem.mp hy).2.symm.trans (FinCount.mem.mp hy').2
    exact Prod.ext (proj_ext (b:=b) h₁ h₂) rfl

end Turaudit.Rich
