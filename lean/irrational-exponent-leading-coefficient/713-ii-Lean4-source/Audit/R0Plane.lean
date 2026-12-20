module

public import Audit.R0
public import Audit.Transversal

/-! All denominators for the uniform linear proof of collinearity
come from actual incidences of R₀. No non-incidence is assumed. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.R0
open PG Module
open scoped Classical
variable {n : ℕ} {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

structure Real (r : Reps K V (Pt n) (Ln n)) : Prop where
  legal : Legal n
  dim : finrank K V=3
  hit : ∀ x j, inc x j → onLine r x j

variable {r : Reps K V (Pt n) (Ln n)}

def axis (r : Reps K V (Pt n) (Ln n)) (i : Fin (n+1)) :=
  r.ln (.base (some (side i)))

def other (r : Reps K V (Pt n) (Ln n)) (i : Fin (n+1)) :=
  r.ln (.base (some (!side i)))

def cLine (r : Reps K V (Pt n) (Ln n)) := r.ln (.base none)
def row (r : Reps K V (Pt n) (Ln n)) (b : Bool) (i : Fin (n+1)) := r.pt (.row b i)
def z (r : Reps K V (Pt n) (Ln n)) (i : Fin (n+1)) := r.pt (.z i)

def scaled (r : Reps K V (Pt n) (Ln n)) (b : Bool) (i : Fin (n+1)) :=
  (other r i (row r b i))⁻¹ • row r b i

theorem Real.step_side (H : Real r) (i : Fin (n+1)) :
    side (after i) = !side i := by
  have h := alt H.legal i
  exact (by decide : ∀ a b : Bool, a ≠ b → b = !a) _ _ h

theorem Real.step_axes (H : Real r) (i : Fin (n+1)) :
    axis r (after i) = other r i ∧ other r (after i) = axis r i := by
  simp [axis,other,H.step_side i]

theorem Real.misses (H : Real r) (j : Link n) (f : Option Bool)
    {x y : Pt n} (ne : x ≠ y)
    (hx : inc x (.cross j)) (hy : inc y (.cross j)) (h : inc y (.base f)) :
    r.ln (.base f) (r.pt x) ≠ 0 := by
  intro e
  have eq := PG.linear r H.dim ne (H.hit _ _ hx) (H.hit _ _ hy) e (H.hit _ _ h)
  cases eq

theorem Real.row_cross (H : Real r) (b : Bool) (i : Fin (n+1)) :
    ∃ j : Link n, ∃ k : Fin (n+1),
      inc (.row b i) (.cross j) ∧ inc (.row b k) (.cross j) ∧ side k = !side i := by
  by_cases h : i.val<n
  · let a : Fin n := ⟨i.val,h⟩
    exact ⟨link b a,after i,⟨rfl,Or.inl rfl⟩,⟨rfl,Or.inr rfl⟩,H.step_side i⟩
  · have hn := H.legal.1
    let a : Fin n := ⟨n-1,by omega⟩
    have he : after a.castSucc = i := by
      rw [after_succ]
      apply Fin.ext
      simp [a];omega
    refine ⟨link b a,a.castSucc,⟨rfl,.inr he.symm⟩,⟨rfl,.inl rfl⟩,?_⟩
    rw [← he,H.step_side,Bool.not_not]

theorem Real.row_other (H : Real r) (b : Bool) (i : Fin (n+1)) :
    other r i (row r b i) ≠ 0 := by
  obtain ⟨j,k,hx,hy,hs⟩ := H.row_cross b i
  have ne : Pt.row b i ≠ Pt.row b k := by
    intro he
    have e := (Pt.row.inj he).2
    rw [e] at hs
    cases h : side k <;> simp [h] at hs
  exact H.misses j (some (!side i)) ne hx hy (congrArg some hs)

theorem Real.row_off (H : Real r) (b : Bool) (i : Fin (n+1)) :
    cLine r (row r b i) ≠ 0 := by
  obtain ⟨j,k,hx,_,_⟩ := H.row_cross b i
  exact H.misses j none (x:=.row b i) (y:=.z j.val.2) (by simp) hx rfl rfl

theorem Real.z_off (H : Real r) (i : Fin (n+1)) :
    other r (after i) (z r i) ≠ 0 := by
  rw [(H.step_axes i).2]
  exact H.misses (full i) (some (side i)) (x:=.z i) (y:=.row true i)
    (by simp) rfl ⟨rfl,.inl rfl⟩ rfl

theorem Real.z_on (H : Real r) (i : Fin (n+1)) : cLine r (z r i) = 0 :=
  H.hit (.z i) (.base none) rfl

variable [FiniteDimensional K V]

theorem Real.step (H : Real r) (b : Bool) (i : Fin (n+1)) (hi : b=true ∨ i ≠ Fin.last n) :
    z r i = other r i (z r i) • scaled r b i +
      other r (after i) (z r i) • scaled r b (after i) := by
  let j : Link n := ⟨(b,i),hi⟩
  have h₁ := H.hit (.row b i) (.cross j) ⟨rfl,.inl rfl⟩
  have h₂ := H.hit (.row b (after i)) (.cross j) ⟨rfl,.inr rfl⟩
  have h₃ := H.hit (.z i) (.cross j) rfl
  have ha : axis r i (row r b i)=0 := H.hit (.row b i) (.base (some (side i))) rfl
  have hb : other r i (row r b (after i))=0 := by
    rw [← (H.step_axes i).1]
    exact H.hit (.row b (after i)) (.base (some (side (after i)))) rfl
  have hy := H.row_other b (after i)
  rw [(H.step_axes i).2] at hy
  unfold scaled
  rw [(H.step_axes i).2]
  exact transversal H.dim _ _ _ _ _ _ ha (H.row_other _ _) hy hb
    (r.ln0 (.cross j)) h₁ h₂ h₃

theorem Real.align (H : Real r) :
    ∃ T, ∀ i, adjust (cLine r) T (scaled r true i) = scaled r false i := by
  have h0 : cLine r (scaled r true 0) ≠ 0 := by
    simp [scaled,H.row_other,H.row_off]
  obtain ⟨T,hT⟩ := adjust_exists (cLine r) (scaled r false 0) (scaled r true 0) h0
  refine ⟨T,?_⟩
  intro i
  induction i using Fin.induction with
  | zero => exact hT
  | succ i ih =>
    have ne : i.castSucc ≠ Fin.last n := by
      intro e
      have := congrArg Fin.val e
      simp at this
      omega
    have he := advance (H.z_on i.castSucc) (H.z_off i.castSucc)
      (H.step false i.castSucc (.inr ne)) (H.step true i.castSucc (.inl rfl)) ih
    rwa [after_succ] at he

theorem Real.collinear (H : Real r) :
    ∃ a b : K, r.pt (tag 2) = a • r.pt (tag 0) + b • r.pt (tag 1) := by
  obtain ⟨T,hT⟩ := H.align
  let i := Fin.last n
  have h := PG.close (H.z_on i) (H.step true i (.inl rfl)) (hT i) (hT (after i))
  rw [show after i=0 from last_after,add_comm] at h
  unfold scaled at h
  rw [smul_smul,smul_smul] at h
  exact ⟨_,_,h⟩

end Turaudit.R0
