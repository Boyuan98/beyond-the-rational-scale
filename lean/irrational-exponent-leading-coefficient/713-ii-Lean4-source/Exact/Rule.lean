module

public import Exact.PullTrace

/-! Strengthened rigidity, with cardinality bounds in both orientations and all budgets selected before the order of the host. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Exact
open Finset Matrix Vectors PlaneModel Project Local PlaneField OrbitRows Projective Separation
open scoped Classical


variable {k n b B p : ℕ} {R I J : Type} [Field R] {x : I → Vec R} {j : J → Vec R}
    {Y : Condition k}

def Rule (k B : ℕ) [Fintype R] [Fintype J] (x : I → Vec R) (j : J → Vec R) :=
  (Fintype.card J:ℝ)≤(Fintype.card R:ℝ)^(den k (xi k)/k) ∧
    ∃ m : ℕ, Fintype.card R=m^k ∧ Sparse x (B*m^(k-117)+1) ∧ Pencils j (m^(k-1))

def Strong (Y : Condition k) (b B : ℕ) : Prop :=
  ∃ q₀ : ℕ, ∀ (R I J : Type) [Field R] [Fintype R] [Fintype I] [Fintype J]
    (x : I → Vec R) (j : J → Vec R) (l : J),
    q₀≤Fintype.card R → Faithful x → Faithful j →
    (∀ i, Vectors.Normal (x i)) → (∀ i, Vectors.Normal (j i)) →
    Rich k x j l → Cons (base Y x j) b → Unified Y x j (limit k) ∧ Rule k B x j

theorem Strong.rigidity (h : Strong Y b B) : Rigidity Y b := by
  obtain ⟨q,hq⟩ := h
  exact ⟨q,fun R I J _ _ _ _ x j l hh hx hj hn hm hr hc =>
    (hq R I J x j l hh hx hj hn hm hr hc).1⟩

namespace Pull
variable {f : Param k n → ℤ}

theorem full [NeZero k] (hk : Admissible k) (hf : Chosen f p) {C : ℕ} (hp : p≤C) :
    ∃ L B : ℕ, ∀ {R I J : Type} [Field R] [Fintype R] [Fintype J]
      {x : I → Vec R} {j : J → Vec R} (_ : J), Faithful x → Faithful j →
      Unified (Level.same (toSystem f) C) x j L →
      Unified (Level.same (toSystem f) C) x j (limit k) ∧ Rule k B x j := by
  obtain ⟨B,hB⟩ := sparse hk f
  obtain ⟨M,hM⟩ := same_score (toSystem f)
  let L := limit k+M+2*(31+(1+k+k*k))+1+(2+2*C)+Outer.budget k
  refine ⟨L,B,?_⟩
  intro R I J _ _ _ x j i hx hj hu
  obtain ⟨Γ,τ,V,hs,hc,ht,hv⟩ := hu
  have h' : Unified (Level.same (toSystem f) C) x j (limit k) :=
    ⟨Γ,τ,V,hs,hc.reduce (by unfold L;omega),ht,hv⟩
  have hper := (phase hs ht).period (hc.reduce (by unfold L;omega))
  have hout : ∃ z, τ z≠z := by
    have h := carry (field hs) hv (line_at hs i)
    have hh := choose_pair (field hs) (nonvertical (field hs) hc (by unfold L;omega) h) h
    let z := (pair (adjoint V (j i))).1
    refine ⟨z,fun he => ?_⟩
    obtain ⟨w,hw,hw'⟩ := (hh.both ((phase hs ht).name_eq ⟨z,he⟩)).realize hc (by unfold L;omega)
    exact (w.T.decode hw).1 _ hw'
  obtain ⟨hd,he⟩ := outer_size hk.2.1 τ hper hout
  have hp' : p<ringChar R := (field hs).characteristic hc
    (by unfold L;omega) (fun w => hp.trans_lt w.ok.1)
  have hg : Slice.Good (QE.up R ∘ (Int.castRingHom R ∘ f)) := by
    rw [show QE.up R ∘ (Int.castRingHom R ∘ f) = Int.castRingHom (AlgebraicClosure R) ∘ f
      from funext fun i => by simp]
    exact (hf _ (by rw [Perturb.up_char];exact hp')).1
  exact ⟨h',h'.bound hk i hj,_,he,
    hB hper hout hg hx (open_point hs hv hc (by unfold L;omega))
      (hM hs ht hv (hc.reduce (by unfold L;omega))),
    pencils hs hv ht hc (by unfold L;omega) hd hk.2.1.pos⟩

theorem strong [NeZero k] (hk : Admissible k) (hf : Chosen f p) :
    ∃ C b B, Strong (Level.same (toSystem f) C) b B := by
  have h₀ : 118≤k := by have := hk.1;omega
  obtain ⟨c,hc⟩ := RichLine.reads hk hf.sliced
  let C := max c p
  obtain ⟨L,B,hfull⟩ := full hk hf (show p≤C from le_max_right _ _)
  obtain ⟨m,hm⟩ := sample f
  obtain ⟨l,hl⟩ := comparison f m (verify k m) L
  obtain ⟨b,q,hb⟩ := hc C (le_max_left _ _) (max l (2+2*p))
  obtain ⟨Q,hQ⟩ := unique h₀ hk.2.1 n
  obtain ⟨r,hr⟩ := threshold h₀ 0
  refine ⟨C,b,B,max q (max Q r),?_⟩
  intro R I J _ _ _ _ x j i hsize hx hj hn _ hRich hcons
  obtain ⟨hq,hQ',hr'⟩ := (show q≤Fintype.card R ∧ Q≤Fintype.card R ∧ r≤Fintype.card R by
    simpa only [max_le_iff] using hsize)
  obtain ⟨Γ,τ,hs,hu,ht,ho,hz⟩ := hb R I J x j i hq hx hj hRich hcons
  have hp : p<ringChar R := (field hs).characteristic hu (le_max_right _ _)
    (fun w => lt_of_le_of_lt (le_max_right c p) w.ok.1)
  have hd := hQ _ τ (QE.up R) x (hf _ (by rw [Perturb.up_char];exact hp)).2
    ho hz hQ' hx hn hRich.1
  have he := (PlaneField.outer_size hk.2.1 τ ho hz).2
  have ha := (hr _ (he ▸ hr')).2
  rw [←he,zero_mul] at ha
  obtain ⟨v,hv,hi⟩ := hm _ _ _ (affine_nonempty hx hn hRich.1 ha) hd
  apply hfull i hx hj
  exact hl _ hs (hu.reduce (le_max_left _ _)) ht (actual hs ht v hv) hi

theorem choose (hk : Admissible k) : ∃ (f : Level.System k) (C b B : ℕ), Strong (Level.same f C) b B := by
  let : NeZero k := ⟨hk.2.1.ne_zero⟩
  obtain ⟨n,f,p,hf⟩ := Separation.choose (k:=k) (by have := hk.1;omega)
  exact ⟨toSystem f,strong hk hf⟩

end Pull
end Turaudit.Exact
