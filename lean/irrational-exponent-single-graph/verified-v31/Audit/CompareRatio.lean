module

public import Audit.CompareSums

/-! Count intersecting ratio labels via ordered pairs of cells. For fixed second row and fixed two retained coordinates, row cancellation recovers the missing coordinate. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Compare
open Finset Catalog
open scoped Classical
open Transport FinCount
variable {U Z I : Type} {f : Labels U Z} {b : Bool} {p q : U × U} {x y : U}
    {S : Finset (Atom U)} {n m k : ℕ} {w : World U} {P Q R : World U → Prop}
variable {o : U} {B : Finset U} {j : ℕ} {Λ : ℝ}
variable {V : Finset U} {c d : U}

def domain (f : Labels U Z) (B : Finset U) (c x : U) :=
  B.filter fun u => ∃ v∈B, f true (x,v)=f true (c,u)

theorem domain_iff {u : U} : u∈domain f B c x ↔ u∈B ∧ ∃ v∈B, f true (x,v)=f true (c,u) :=
  on_filter

theorem domain_sub (f : Labels U Z) (B : Finset U) (c x : U) : domain f B c x ⊆ B :=
  fun _ hu => (domain_iff.mp hu).1

theorem same_domain (f : Labels U Z) (B : Finset U) (c : U) : domain f B c c=B := by
  apply Subset.antisymm (domain_sub _ _ _ _)
  exact fun v hv => domain_iff.mpr ⟨hv,v,hv,rfl⟩

def row {U : Type} (z : (U × U) × U × U) := z.2.1

theorem keep (hf : Proper f) (c : U) (B : Finset U) :
    (slice (twins (B ×ˢ B) (f true)) row c).card ≤
    (Pairing.choices B (domain f B c)).card := by
  apply card_le_card_of_injOn (fun z => (z.1.1,z.2.2))
  · rintro ⟨⟨x,v⟩,⟨h,u⟩⟩ he
    obtain ⟨ht,hc⟩ := FinCount.mem.mp he
    obtain ⟨⟨hv,hu⟩,he⟩ := twins_mem.mp ht
    obtain ⟨hx,hv⟩ := mem_product.mp hv
    change h=c at hc
    subst h
    exact Pairing.mem_choices.mpr ⟨hx,domain_iff.mpr ⟨(mem_product.mp hu).2,v,hv,he⟩⟩
  · rintro ⟨⟨x,v⟩,⟨h,u⟩⟩ he ⟨⟨y,v'⟩,⟨h',u'⟩⟩ he' hxy
    obtain ⟨ht,hc⟩ := FinCount.mem.mp he
    obtain ⟨ht',hc'⟩ := FinCount.mem.mp he'
    change h=c at hc
    change h'=c at hc'
    subst h
    subst h'
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (show (x,u)=(y,u') from hxy)
    have hh := hf.left true x v v' ((twins_mem.mp ht).2.trans (twins_mem.mp ht').2.symm)
    subst v'
    rfl

theorem best [Fintype Z] (hf : Proper f) (hb : B.Nonempty) :
    ∃ c∈B, B.card^4 ≤ Fintype.card Z*(B.card*(Pairing.choices B (domain f B c)).card) := by
  have hv : ∀ z ∈ twins (B ×ˢ B) (f true), row z∈B := by
    rintro ⟨p,q⟩ hz
    exact (mem_product.mp (twins_mem.mp hz).1.2).1
  obtain ⟨c,hc,hs⟩ := average hv hb
  have he := sharing (S:=B ×ˢ B) (f:=f true) (fun z _ => mem_univ _)
  rw [card_product,card_univ,show (B.card*B.card)^2=B.card^4 by ring] at he
  exact ⟨c,hc,he.trans (Nat.mul_le_mul_left _ (hs.trans (Nat.mul_le_mul_left _ (keep hf c B))))⟩

end Turaudit.Compare
