module

public import Exact.Clean

/-! Uniform clearance for every bipartite subgraph of a capped ordinary host and every choice of nonnegative vertex fees. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Exact
open SimpleGraph Finset Glue Core PlaneModel Filter Real
open scoped Classical

set_option exponentiation.threshold 50000
variable {k n b : ℕ} {u : ℝ} {Y : Condition k}
def Capped (hk : Admissible k) (Y : Condition k) (b : ℕ) {n : ℕ} (G : SimpleGraph (Fin n)) :=
  (PlaneModel.fixed hk Y b).Free G ∧ ∀ x, G.degree x ≤ Cap.cap n (degreePower k)

namespace Trim
variable {P L : Type} [Fintype P] [Fintype L] {I : P → L → Prop} {a : ℕ}

theorem clear (hk : 10^40<k) (ha : R0.Legal a) (he : a+1=2*k) (e : Edge I)
    (law : Mass.Law.{0,0} k) (hu : 0<u) :
    ∀ᶠ n : ℕ in atTop, ∀ (J : SimpleGraph (Fin n)) (c : Fin n → ℝ),
      (final (triple (small ha)) I).Free J → J.IsBipartite →
      (∀ x, J.degree x ≤ Cap.cap n (degreePower k)) → (∀ x,0≤c x) →
      2*u*mass k n + ∑ x,c x ≤ (edges J:ℝ) →
      ∃ (m : ℕ) (H : SimpleGraph (Fin m)) (j : H.Copy J),
        CleanHost (numbered (Inc.graph I)) k 2 n (u*degree k n) H ∧
        (∀ x, u*degree k n+c (j x) ≤ H.degree x) := by
  let B := small ha
  have h₀ : 0<alpha k-1 := sub_pos.mpr (alpha_bounds (by omega : 119≤k)).1
  filter_upwards [eventually_gt_atTop 0,law a ha he _ _ I e,
    Trim.from_mass hk ha he (4*avoidSize B I) 2,cover hk hu,
    dominates (8*(avoidSize B I:ℝ)) hu h₀] with n hn hm hf hc hb
  intro J c hJ hj hd hw hs
  let h := u*degree k n
  let E := 8*n*h
  have hh : 0<h := mul_pos hu (degree_pos k hn)
  have heh : E/(8*n)=h := by unfold E;field_simp
  rw [rpow_zero,mul_one] at hb
  obtain ⟨G,hg⟩ := first_exists J hh.le
  have hg' : ∀ x, G.degree x ≤ Cap.cap n (degreePower k) :=
    fun x => (degree_le_of_le hg.sub).trans (hd x)
  have hm' := hm G (fun q => hJ (q.trans_le hg.sub)) (Colorable.mono_left hg.sub hj) hg'
  have hf' := hf G E hc hg'
  rw [heh] at hf'
  have he' : E/4=2*u*mass k n := by unfold E h;rw [← prod_degree k hn];ring
  rw [← he'] at hs
  exact Trim.to_clean B (I:=I) (k:=k) (n:=n) (T:=2) (J:=J) (G:=G) (h:=h) (E:=E) e hn c hw hs (by unfold E;ring) hb hJ hj hd hg hm' (hf' hg.min hm'.le)

open Catalog
theorem free_label {U V : Type} [Fintype U] [Fintype V] (B : Block U V)
    (I : P → L → Prop) {J G : SimpleGraph (Fin n)} (h : (labelGraph B I).Free G)
    (hs : J ≤ G) : (final (triple B) I).Free J :=
  fun q => free_numbered.mp h (q.trans_le hs)

theorem clearance (hk : Admissible k) (Y : Condition k) (b : ℕ)
    (law : Mass.Law.{0,0} k) (hu : 0<u) :
    ∀ᶠ n : ℕ in atTop, ∀ (G J : SimpleGraph (Fin n)) (c : Fin n → ℝ),
      Capped hk Y b G → J≤G → J.IsBipartite → (∀ x,0≤c x) →
      2*u*mass k n + ∑ x,c x ≤ (edges J:ℝ) →
      ∃ (m : ℕ) (H : SimpleGraph (Fin m)) (j : H.Copy J),
        CleanHost (Shore.test Y b) k 2 n (u*degree k n) H ∧
        (∀ x, u*degree k n+c (j x) ≤ H.degree x) := by
  have h := hk.1
  let ha := Wire.legal_of_k k (by omega)
  let A := list (classOf Y) (Certificate.allowance b)
  let I := Wire.incidence (claims A) (trees A)
  let e : Edge I := ⟨(.inl .v,.inl .A),Or.inl rfl⟩
  filter_upwards [Trim.clear (I:=I) (k:=k) (u:=u) h ha (by omega) e law hu] with n hn
  intro G J c hg hs hb
  have hJ := free_label (small ha) I hg.1 hs
  have hd : ∀ x, J.degree x ≤ Cap.cap n (degreePower k) := fun x => (degree_le_of_le hs).trans (hg.2 x)
  exact hn J c hJ hb hd

end Trim
end Turaudit.Exact
