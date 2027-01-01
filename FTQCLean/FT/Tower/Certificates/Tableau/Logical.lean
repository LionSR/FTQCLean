/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Certificates.Tableau.Sound
import FTQCLean.FT.Tower.Certificates.Tableau.Norm

/-!
# Junk states and detector-consistent records from a tableau run

The fields of `Gadgets.IsLogical` say that a fragment maps an encoded input to its encoded output
with its ancillas discarded in a *junk state*. This file derives such identities from stabilizer
data, for an arbitrary fragment and an arbitrary encoder, without computing an amplitude.

* **Constraints from signed Pauli operators** (`Tableau.SPauli.stabData`). Signed Pauli operators
  without `X` part give diagonal constraints, the others translations; with readers selecting the
  pivots of the translations they form a set of constraints in echelon form
  (`Tableau.SPauli.isEchelon_stabData`), checked on finite data.
* **Slices** (`Tableau.slice`). The slice of a vector at an ancilla configuration `α` is its
  restriction to the configurations with ancillas `α`, moved to ancillas `0`. A signed Pauli
  operator that acts trivially on the ancillas and fixes the vector fixes every slice
  (`Tableau.SPauli.Fixes.slice`); a diagonal one supported on the ancillas fixes every slice
  (`Tableau.SPauli.fixes_slice_diag`).
* **Factorization** (`Tableau.eq_junkMat_of_fixes`). If every slice of the Choi vector of `M`
  satisfies the complete constraints satisfied by the Choi vector of `E`, then `M` is `E` with
  its ancillas discarded in the junk state `Tableau.tabJunk`: the ratio of the slices to `E` at
  one base configuration (Gottesman, Section 3.2: a complete stabilizer fixes one state up to a
  scalar).
* **Detector-consistent records** (`Tableau.detRecords`). The records of a fragment at which
  every product of elements of its tableau run with Pauli part `±1` has the sign of its Pauli
  part. A record at which the branch operator of the fragment does not annihilate the input is
  detector-consistent (`Tableau.mem_detRecords_of_ne_zero`), and so is the record corrected by
  the flip of an input frame (`Tableau.add_flipIn_mem_detRecords`) (Gottesman, Section 6.4:
  detectors are parities of outcomes fixed in the absence of faults).

## Main definitions

* `FTQCLean.Tower.Tableau.SPauli.stabData`, `FTQCLean.Tower.Tableau.slice`,
  `FTQCLean.Tower.Tableau.tabJunk`, `FTQCLean.Tower.Tableau.detRecords`.

## Main statements

* `FTQCLean.Tower.Tableau.SPauli.isEchelon_stabData`,
  `FTQCLean.Tower.Tableau.SPauli.fixes_stabData`.
* `FTQCLean.Tower.Tableau.eq_junkMat_of_fixes`, `FTQCLean.Tower.Tableau.exists_junk_of_cert`.
* `FTQCLean.Tower.Tableau.factorCert_of_run`, `FTQCLean.Tower.Tableau.factorCert_of_target`.
* `FTQCLean.Tower.Tableau.sgnBit_eq_zero_of_mem_detRecords`,
  `FTQCLean.Tower.Tableau.mem_detRecords_of_ne_zero`,
  `FTQCLean.Tower.Tableau.add_flipIn_mem_detRecords`.
-/

open Finset Matrix FTQCLean.Semantics

namespace FTQCLean.Tower.Tableau

open Noiseless

variable {Q : Type} [Fintype Q] [DecidableEq Q]

/-! ### Constraints from signed Pauli operators -/

/-- The dot product with `z`, as an additive map. -/
def dotHom (z : Q → F2) : (Q → F2) →+ F2 where
  toFun u := z ⬝ᵥ u
  map_zero' := dotProduct_zero z
  map_add' := dotProduct_add z

namespace SPauli

variable {r s : ℕ}

/-- The constraints of the diagonal signed Pauli operators `dg` (with phases `i^{2 a_i}`) and the
translations `tr` at the record `τ`, with readers `rd` for the translations. -/
noncomputable def stabData (dg : Fin r → SPauli Q) (a : Fin r → F2) (tr : Fin s → SPauli Q)
    (rd : Fin s → Q → F2) (τ : ℕ → F2) : StabData (Q → F2) r s where
  z i := dotHom (dg i).p.z
  zs i := a i + sgnBit (dg i).r τ
  x j := (tr j).p.x
  φ j := (tr j).factor τ
  c j := dotHom (rd j)

variable (dg : Fin r → SPauli Q) (a : Fin r → F2) (tr : Fin s → SPauli Q) (rd : Fin s → Q → F2)

/-- A vector fixed by the signed Pauli operators satisfies their constraints. -/
theorem fixes_stabData (hdx : ∀ i, (dg i).p.x = 0)
    (hda : ∀ i, (dg i).p.phase = 2 * ((a i).val : ZMod 4)) {τ : ℕ → F2} {ψ : (Q → F2) → ℂ}
    (hd : ∀ i, (dg i).Fixes τ ψ) (ht : ∀ j, (tr j).Fixes τ ψ) :
    (stabData dg a tr rd τ).Fixes ψ :=
  ⟨fun i u hu => (hd i).diag (hdx i) (a i) (hda i) u hu, fun j u => (ht j).translate u⟩

/-- **Echelon form**, from finite checks: the readers select the pivots of the translations, the
diagonal operators vanish on the translations, and every coordinate is a combination (with
coefficients `α`, `β`) of the diagonal operators and the readers. -/
theorem isEchelon_stabData (τ : ℕ → F2)
    (hcx : ∀ j k, rd j ⬝ᵥ (tr k).p.x = if j = k then 1 else 0)
    (hzx : ∀ i j, (dg i).p.z ⬝ᵥ (tr j).p.x = 0)
    (α : Q → Fin r → F2) (β : Q → Fin s → F2)
    (hspan : ∀ q q', (∑ i, α q i * (dg i).p.z q') + ∑ j, β q j * rd j q' =
      if q' = q then 1 else 0) :
    (stabData dg a tr rd τ).IsEchelon where
  c_x j k := hcx j k
  z_x i j := hzx i j
  sep u u' hz hc := by
    have hz' : ∀ i, (dg i).p.z ⬝ᵥ (u - u') = 0 := fun i => by
      rw [dotProduct_sub, sub_eq_zero]; exact hz i
    have hc' : ∀ j, rd j ⬝ᵥ (u - u') = 0 := fun j => by
      rw [dotProduct_sub, sub_eq_zero]; exact hc j
    rw [← sub_eq_zero]
    funext q
    have h : (u - u') q = ∑ q', (if q' = q then 1 else 0) * (u - u') q' := by simp
    rw [h, Pi.zero_apply]
    simp_rw [← hspan q, add_mul, sum_add_distrib, sum_mul, mul_assoc]
    rw [sum_comm, Finset.sum_comm (s := univ) (t := univ) (f := fun x y => β q y * (rd y x *
      (u - u') x))]
    simp only [← mul_sum]
    have e1 : ∀ i, ∑ x, (dg i).p.z x * (u x - u' x) = 0 := fun i => hz' i
    have e2 : ∀ j, ∑ x, rd j x * (u x - u' x) = 0 := fun j => hc' j
    simp only [Pi.sub_apply, e1, e2, mul_zero, sum_const_zero, add_zero]

end SPauli

/-! ### Slices along the ancillas -/

variable {J : Type} [Fintype J] [DecidableEq J]

/-- The slice of `ψ` at the ancilla configuration `α`: `ψ` at the configurations with ancillas
`α`, moved to ancillas `0`, and `0` elsewhere. -/
noncomputable def slice (a : J ↪ Q) (α : J → F2) (ψ : (Q → F2) → ℂ) : (Q → F2) → ℂ :=
  fun u => if ∀ j, u (a j) = 0 then ψ (u + Function.extend a α 0) else 0

omit [DecidableEq Q] [Fintype J] [DecidableEq J] in
theorem dotProduct_extend (a : J ↪ Q) (α : J → F2) (z : Q → F2) (hz : ∀ j, z (a j) = 0) :
    z ⬝ᵥ Function.extend a α 0 = 0 := by
  classical
  refine Finset.sum_eq_zero fun q _ => ?_
  by_cases h : ∃ j, a j = q
  · obtain ⟨j, rfl⟩ := h
    rw [hz, zero_mul]
  · rw [Function.extend_apply' _ _ _ h, Pi.zero_apply, mul_zero]

omit [DecidableEq J] in
/-- **A signed Pauli operator acting trivially on the ancillas fixes every slice** of a vector
it fixes. -/
theorem SPauli.Fixes.slice {e : SPauli Q} {τ : ℕ → F2} {ψ : (Q → F2) → ℂ} (he : e.Fixes τ ψ)
    (a : J ↪ Q) (hx : ∀ j, e.p.x (a j) = 0) (hz : ∀ j, e.p.z (a j) = 0) (α : J → F2) :
    e.Fixes τ (Tableau.slice a α ψ) := by
  funext u
  rw [SPauli.toMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul]
  simp only [Tableau.slice, Pi.add_apply, hx, add_zero]
  split_ifs with hu
  · have h := congrFun he (u + Function.extend a α 0)
    rw [SPauli.toMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul] at h
    rw [← h, show u + Function.extend a α 0 + e.p.x = u + e.p.x + Function.extend a α 0 by abel,
      dotProduct_add (e.p.z) (u + e.p.x), dotProduct_extend a α _ hz, add_zero]
  · rw [mul_zero, mul_zero]

omit [DecidableEq J] in
/-- **A diagonal signed Pauli operator supported on the ancillas, with phase `1` and sign `+1`,
fixes every slice.** -/
theorem SPauli.fixes_slice_diag {e : SPauli Q} (a : J ↪ Q) (hx : e.p.x = 0)
    (hph : e.p.phase = 0) (hr : e.r = []) (hz : ∀ q, (∀ j, a j ≠ q) → e.p.z q = 0)
    (τ : ℕ → F2) (α : J → F2) (ψ : (Q → F2) → ℂ) : e.Fixes τ (Tableau.slice a α ψ) := by
  funext u
  rw [SPauli.toMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul, hx, add_zero, hph, hr,
    sgnBit_nil, F2.sign_zero]
  by_cases hu : ∀ j, u (a j) = 0
  · have h0 : e.p.z ⬝ᵥ u = 0 := by
      refine Finset.sum_eq_zero fun q _ => ?_
      by_cases h : ∃ j, a j = q
      · obtain ⟨j, rfl⟩ := h
        rw [hu, mul_zero]
      · push Not at h
        rw [hz q h, zero_mul]
    rw [h0]
    simp [F2.sign_zero]
  · simp [Tableau.slice, hu]

/-! ### Factorization through a complete set of constraints -/

variable {R : Type} [Fintype R] [DecidableEq R]

/-- The junk state of `M` relative to `E` at the base configuration `c`: the ratio of the slices
of the Choi vector of `M` to the Choi vector of `E` at `c`. -/
noncomputable def tabJunk (a : J ↪ Q) (M E : Matrix (Q → F2) (R → F2) ℂ) (c : Q ⊕ R → F2) :
    (J → F2) → ℂ :=
  fun α => slice (a.trans Function.Embedding.inl) α (vec M) c / vec E c

omit [Fintype Q] [Fintype R] [DecidableEq R] in
/-- **Factorization**: if the Choi vector of `E` and every slice of the Choi vector of `M` along
the ancillas `a` satisfy the same complete constraints `D`, then `M` is `E` with its ancillas
discarded in the junk state `tabJunk a M E c` (Gottesman, Section 3.2). -/
theorem eq_junkMat_of_fixes {r s : ℕ} (D : StabData (Q ⊕ R → F2) r s) (hD : D.IsEchelon)
    (a : J ↪ Q) (M E : Matrix (Q → F2) (R → F2) ℂ) (hE : D.Fixes (vec E))
    (hM : ∀ α, D.Fixes (slice (a.trans Function.Embedding.inl) α (vec M)))
    (c : Q ⊕ R → F2) (hcz : ∀ i, D.z i c = D.zs i) (hcc : ∀ j, D.c j c = 0)
    (hEc : vec E c ≠ 0) :
    M = junkMat a (tabJunk a M E c) E := by
  ext y x
  set b := a.trans (Function.Embedding.inl : Q ↪ Q ⊕ R)
  have key := congrFun (D.eq_smul hD (hM (y ∘ a)) hE c hcz hcc hEc)
    (Sum.elim (Finset.piecewise (univ.map a) 0 y) x)
  have hz : ∀ j, Sum.elim (Finset.piecewise (univ.map a) 0 y) x (b j) = 0 := fun j => by
    simp [b, Finset.piecewise]
  have hsum : Sum.elim (Finset.piecewise (univ.map a) 0 y) x + Function.extend b (y ∘ a) 0 =
      Sum.elim y x := by
    funext t
    rcases t with q | q
    · by_cases h : ∃ j, a j = q
      · obtain ⟨j, rfl⟩ := h
        have : b j = Sum.inl (a j) := rfl
        rw [Pi.add_apply, ← this, b.injective.extend_apply]
        simp [b, Finset.piecewise]
      · have h' : ¬∃ j, b j = Sum.inl q := fun ⟨j, hj⟩ => h ⟨j, Sum.inl_injective hj⟩
        rw [Pi.add_apply, Function.extend_apply' _ _ _ h']
        simp only [Sum.elim_inl, Pi.zero_apply, add_zero, Finset.piecewise]
        rw [ite_eq_right_iff.2 fun hq => absurd (by simpa using hq) h]
    · have h' : ¬∃ j, b j = Sum.inr q := fun ⟨j, hj⟩ => Sum.inl_ne_inr hj
      rw [Pi.add_apply, Function.extend_apply' _ _ _ h']
      simp
  rw [Pi.smul_apply, smul_eq_mul] at key
  simp only [slice, hz, implies_true, ite_true, hsum] at key
  simp only [vec, Sum.elim_inl, Sum.elim_inr] at key
  rw [junkMat]
  convert key using 2
  rfl

/-- A **certificate of factorization** of `M` through `W` along the ancillas `a`: complete
constraints in echelon form satisfied by the Choi vector of `W` and by every slice of the Choi
vector of `M`, with a base configuration at which `W` does not vanish. -/
structure FactorCert (a : J ↪ Q) (M W : Matrix (Q → F2) (R → F2) ℂ) where
  /-- The number of diagonal constraints. -/
  r : ℕ
  /-- The number of translations. -/
  s : ℕ
  /-- The constraints. -/
  D : StabData (Q ⊕ R → F2) r s
  /-- The base configuration. -/
  c : Q ⊕ R → F2
  /-- The constraints are in echelon form. -/
  isEchelon : D.IsEchelon
  /-- The Choi vector of `W` satisfies the constraints. -/
  fixes_W : D.Fixes (vec W)
  /-- Every slice of the Choi vector of `M` satisfies the constraints. -/
  fixes_slice : ∀ α, D.Fixes (slice (a.trans Function.Embedding.inl) α (vec M))
  /-- The base configuration satisfies the diagonal constraints. -/
  z_c : ∀ i, D.z i c = D.zs i
  /-- The readers vanish at the base configuration. -/
  c_c : ∀ j, D.c j c = 0
  /-- `W` does not vanish at the base configuration. -/
  W_c : vec W c ≠ 0

omit [Fintype R] [DecidableEq R] in
/-- **Junk states of a fragment from certificates**: if at every record at which the branch
operator of `P` does not annihilate the input `E` there is a certificate of factorization through
the output `W t`, then every branch operator maps `E` to `W t` with the ancillas `a` discarded in
a junk state. -/
theorem exists_junk_of_cert (P : Frag Q) (a : J ↪ Q) (E : Matrix (Q → F2) (R → F2) ℂ)
    (W : (P.Loc → F2) → Matrix (Q → F2) (R → F2) ℂ)
    (hcert : ∀ t, P.locOp t * E ≠ 0 → Nonempty (FactorCert a (P.locOp t * E) (W t))) :
    ∃ χ : (P.Loc → F2) → (J → F2) → ℂ, ∀ t, P.locOp t * E = junkMat a (χ t) (W t) := by
  classical
  refine ⟨fun t => if h : P.locOp t * E ≠ 0 then
    tabJunk a (P.locOp t * E) (W t) (Classical.choice (hcert t h)).c else 0, fun t => ?_⟩
  by_cases h : P.locOp t * E ≠ 0
  · simp only [h, ne_eq, not_false_eq_true, dite_true]
    set C := Classical.choice (hcert t h)
    exact eq_junkMat_of_fixes C.D C.isEchelon a _ _ C.fixes_W C.fixes_slice C.c C.z_c C.c_c C.W_c
  · simp only [h, dite_false]
    push Not at h
    rw [h]
    ext y x
    simp [junkMat]

/-- An element of a final tableau is *usable* for slices along the ancillas `a` if it acts
trivially on the ancillas and has the Pauli part and the sign bits of a product of elements of
the tableau run, or if it is a diagonal operator supported on the ancillas with phase `1` and no
sign positions. -/
def Usable (P : Frag Q) (a : J ↪ Q) (S : List (SPauli (Q ⊕ R))) (e : SPauli (Q ⊕ R)) : Prop :=
  ((∃ l : List (SPauli (Q ⊕ R)), (∀ f ∈ l, f ∈ run (fragCirc P R) 0 S) ∧
      (SPauli.prod l).p = e.p ∧ ∀ u, sgnBit (SPauli.prod l).r u = sgnBit e.r u) ∧
      (∀ j, e.p.x (.inl (a j)) = 0) ∧ ∀ j, e.p.z (.inl (a j)) = 0) ∨
    (e.p.x = 0 ∧ e.p.phase = 0 ∧ e.r = [] ∧ ∀ q, (∀ j, Sum.inl (a j) ≠ q) → e.p.z q = 0)

omit [DecidableEq J] in
theorem Usable.fixes_slice {P : Frag Q} {a : J ↪ Q} {S : List (SPauli (Q ⊕ R))}
    {e : SPauli (Q ⊕ R)} (he : Usable P a S e) (t : P.Loc → F2) (E : Matrix (Q → F2) (R → F2) ℂ)
    (hE : ∀ e ∈ S, e.Fixes (Frag.posOfLoc P t) (vec E)) (α : J → F2) :
    e.Fixes (Frag.posOfLoc P t) (slice (a.trans Function.Embedding.inl) α (vec (P.locOp t * E))) :=
        by
  rcases he with ⟨⟨l, hl, hp, hr⟩, hx, hz⟩ | ⟨hx, hph, hr, hz⟩
  · have h := SPauli.fixes_prod fun f hf => frag_sound P t S E hE f (hl f hf)
    exact (h.of_sgnBit hp (hr _)).slice _ hx hz α
  · exact SPauli.fixes_slice_diag _ hx hph hr (fun q hq => hz q hq) _ α _

omit [DecidableEq J] in
/-- **A certificate of factorization from the tableau run**: diagonal operators `dg` and
translations `tr` that are usable for slices, in echelon form with readers `rd`, fixing the Choi
vector of the output `W` at the record, with a base configuration at which `W` does not
vanish. Every hypothesis but `hW` and `hc` is about the Pauli parts of the final tableau, a finite
check on the mirrored run (`Reflect.decP_runM`). -/
theorem factorCert_of_run {r s : ℕ} (P : Frag Q) (a : J ↪ Q) (S : List (SPauli (Q ⊕ R)))
    (E W : Matrix (Q → F2) (R → F2) ℂ) (t : P.Loc → F2)
    (hE : ∀ e ∈ S, e.Fixes (Frag.posOfLoc P t) (vec E))
    (dg : Fin r → SPauli (Q ⊕ R)) (av : Fin r → F2) (tr : Fin s → SPauli (Q ⊕ R))
    (rd : Fin s → Q ⊕ R → F2)
    (hdu : ∀ i, Usable P a S (dg i)) (htu : ∀ j, Usable P a S (tr j))
    (hdx : ∀ i, (dg i).p.x = 0) (hda : ∀ i, (dg i).p.phase = 2 * ((av i).val : ZMod 4))
    (hcx : ∀ j k, rd j ⬝ᵥ (tr k).p.x = if j = k then 1 else 0)
    (hzx : ∀ i j, (dg i).p.z ⬝ᵥ (tr j).p.x = 0)
    (α : Q ⊕ R → Fin r → F2) (β : Q ⊕ R → Fin s → F2)
    (hspan : ∀ q q', (∑ i, α q i * (dg i).p.z q') + ∑ j, β q j * rd j q' =
      if q' = q then 1 else 0)
    (hW : (∀ i, (dg i).Fixes (Frag.posOfLoc P t) (vec W)) ∧ ∀ j, (tr j).Fixes (Frag.posOfLoc P t)
        (vec W))
    (c : Q ⊕ R → F2) (hc : (∀ i, (dg i).p.z ⬝ᵥ c = av i + sgnBit (dg i).r (Frag.posOfLoc P t)) ∧
      (∀ j, rd j ⬝ᵥ c = 0) ∧ vec W c ≠ 0) :
    Nonempty (FactorCert a (P.locOp t * E) W) :=
  ⟨{ r := r
     s := s
     D := SPauli.stabData dg av tr rd (Frag.posOfLoc P t)
     c := c
     isEchelon := SPauli.isEchelon_stabData dg av tr rd _ hcx hzx α β hspan
     fixes_W := SPauli.fixes_stabData dg av tr rd hdx hda hW.1 hW.2
     fixes_slice := fun α' => SPauli.fixes_stabData dg av tr rd hdx hda
       (fun i => (hdu i).fixes_slice t E hE α') (fun j => (htu j).fixes_slice t E hE α')
     z_c := hc.1
     c_c := hc.2.1
     W_c := hc.2.2 }⟩

omit [DecidableEq J] in
/-- **A certificate of factorization from the tableau run and a description of the output**:
`Tableau.factorCert_of_run` with the output `W` described by the operators `dg` and `tr`
themselves, and the diagonal constraints at the base configuration read off from them
(`Tableau.SPauli.Fixes.diag`). -/
theorem factorCert_of_target {r s : ℕ} (P : Frag Q) (a : J ↪ Q) (S : List (SPauli (Q ⊕ R)))
    (E W : Matrix (Q → F2) (R → F2) ℂ) (t : P.Loc → F2)
    (hE : ∀ e ∈ S, e.Fixes (Frag.posOfLoc P t) (vec E))
    (dg : Fin r → SPauli (Q ⊕ R)) (av : Fin r → F2) (tr : Fin s → SPauli (Q ⊕ R))
    (rd : Fin s → Q ⊕ R → F2)
    (hdu : ∀ i, Usable P a S (dg i)) (htu : ∀ j, Usable P a S (tr j))
    (hdx : ∀ i, (dg i).p.x = 0) (hda : ∀ i, (dg i).p.phase = 2 * ((av i).val : ZMod 4))
    (hcx : ∀ j k, rd j ⬝ᵥ (tr k).p.x = if j = k then 1 else 0)
    (hzx : ∀ i j, (dg i).p.z ⬝ᵥ (tr j).p.x = 0)
    (α : Q ⊕ R → Fin r → F2) (β : Q ⊕ R → Fin s → F2)
    (hspan : ∀ q q', (∑ i, α q i * (dg i).p.z q') + ∑ j, β q j * rd j q' =
      if q' = q then 1 else 0)
    (hdW : ∀ i, (dg i).Fixes (Frag.posOfLoc P t) (vec W)) (htW : ∀ j,
        (tr j).Fixes (Frag.posOfLoc P t) (vec W))
    (c : Q ⊕ R → F2) (hrc : ∀ j, rd j ⬝ᵥ c = 0) (hc : vec W c ≠ 0) :
    Nonempty (FactorCert a (P.locOp t * E) W) :=
  factorCert_of_run P a S E W t hE dg av tr rd hdu htu hdx hda hcx hzx α β hspan ⟨hdW, htW⟩ c
    ⟨fun i => (hdW i).diag (hdx i) (av i) (hda i) c hc, hrc, hc⟩

/-- The **generic junk state** of a fragment `P` on the input `E` with outputs `W t`: the ratio
`tabJunk` at the base configuration of a chosen certificate of factorization, and `0` at a record
without certificate. -/
noncomputable def certJunk (P : Frag Q) (a : J ↪ Q) (E : Matrix (Q → F2) (R → F2) ℂ)
    (W : (P.Loc → F2) → Matrix (Q → F2) (R → F2) ℂ) (t : P.Loc → F2) : (J → F2) → ℂ :=
  open scoped Classical in
  if h : Nonempty (FactorCert a (P.locOp t * E) (W t)) then
    tabJunk a (P.locOp t * E) (W t) (Classical.choice h).c else 0

omit [Fintype Q] [DecidableEq Q] [DecidableEq J] [Fintype R] [DecidableEq R] in
theorem tabJunk_of_eq_zero (a : J ↪ Q) {M : Matrix (Q → F2) (R → F2) ℂ} (hM : M = 0)
    (W : Matrix (Q → F2) (R → F2) ℂ) (c : Q ⊕ R → F2) : tabJunk a M W c = 0 := by
  subst hM
  funext α
  simp [tabJunk, slice, vec]

omit [Fintype R] [DecidableEq R] in
/-- **The generic junk state factorizes the fragment**, given certificates at every record at
which the branch operator does not annihilate the input. -/
theorem certJunk_spec (P : Frag Q) (a : J ↪ Q) (E : Matrix (Q → F2) (R → F2) ℂ)
    (W : (P.Loc → F2) → Matrix (Q → F2) (R → F2) ℂ)
    (hcert : ∀ t, P.locOp t * E ≠ 0 → Nonempty (FactorCert a (P.locOp t * E) (W t)))
    (t : P.Loc → F2) : P.locOp t * E = junkMat a (certJunk P a E W t) (W t) := by
  classical
  unfold certJunk
  split_ifs with h
  · set C := Classical.choice h
    exact eq_junkMat_of_fixes C.D C.isEchelon a _ _ C.fixes_W C.fixes_slice C.c C.z_c C.c_c C.W_c
  · have h0 : P.locOp t * E = 0 := by
      by_contra h0
      exact h (hcert t h0)
    rw [h0]
    ext y x
    simp [junkMat]

omit [DecidableEq J] [Fintype R] [DecidableEq R] in
/-- **A nonzero generic junk state comes from a branch that does not annihilate the input.** -/
theorem locOp_mul_ne_zero_of_certJunk (P : Frag Q) (a : J ↪ Q) (E : Matrix (Q → F2) (R → F2) ℂ)
    (W : (P.Loc → F2) → Matrix (Q → F2) (R → F2) ℂ) (t : P.Loc → F2)
    (h : certJunk P a E W t ≠ 0) : P.locOp t * E ≠ 0 := by
  classical
  intro h0
  apply h
  unfold certJunk
  split_ifs
  · exact tabJunk_of_eq_zero a h0 _ _
  · rfl

/-- **The weights of the junk states**: if every branch operator maps `E` to `W t` with the
ancillas discarded in `χ t`, then `∑ t, ‖χ t‖² ‖W t ψ‖² = ‖E ψ‖²` (completeness of the branch
operators, `Frag.sum_conjTranspose_locOp_mul`). -/
theorem sum_vecNormSq_junk_mul {X : Type} [Fintype X] (P : Frag Q) (a : J ↪ Q)
    (E : Matrix (Q → F2) X ℂ) (χ : (P.Loc → F2) → (J → F2) → ℂ)
    (W : (P.Loc → F2) → Matrix (Q → F2) X ℂ) (h : ∀ t, P.locOp t * E = junkMat a (χ t) (W t))
    (ψ : X → ℂ) (hv : ∀ t, VanishOff (univ.map a) (W t *ᵥ ψ)) :
    ∑ t, vecNormSq (χ t) * vecNormSq (W t *ᵥ ψ) = vecNormSq (E *ᵥ ψ) := by
  rw [← sum_vecNormSq_locOp_mulVec P (E *ᵥ ψ)]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [mulVec_mulVec, h, junkMat_mulVec, vecNormSq_junk _ _ _ (hv t)]

/-! ### Detector-consistent records -/

/-- The **detector-consistent records** of a fragment `P` for the initial tableau `S`: the records
at which every product of elements of the tableau run of the flat circuit of `P` with Pauli part
`1` has sign bit `0`, and every such product with Pauli part `-1` has sign bit `1`. -/
def detRecords (P : Frag Q) (R : Type) [Fintype R] [DecidableEq R] (S : List (SPauli (Q ⊕ R))) :
    Set (P.Loc → F2) :=
  {t | ∀ l : List (SPauli (Q ⊕ R)), (∀ f ∈ l, f ∈ run (fragCirc P R) 0 S) →
    ((SPauli.prod l).p = 1 → sgnBit (SPauli.prod l).r (Frag.posOfLoc P t) = 0) ∧
    ((SPauli.prod l).p = -1 → sgnBit (SPauli.prod l).r (Frag.posOfLoc P t) = 1)}

/-- **A detector vanishes on the detector-consistent records**: a product of elements of the
tableau run with Pauli part `1` has sign bit `0`. -/
theorem sgnBit_eq_zero_of_mem_detRecords {P : Frag Q} {S : List (SPauli (Q ⊕ R))}
    {t : P.Loc → F2} (ht : t ∈ detRecords P R S) (l : List (SPauli (Q ⊕ R)))
    (hl : ∀ f ∈ l, f ∈ run (fragCirc P R) 0 S) (hp : (SPauli.prod l).p = 1) :
    sgnBit (SPauli.prod l).r (Frag.posOfLoc P t) = 0 :=
  (ht l hl).1 hp

/-- **A record at which the branch operator does not annihilate the input is
detector-consistent.** -/
theorem mem_detRecords_of_ne_zero (P : Frag Q) (S : List (SPauli (Q ⊕ R)))
    (A : Matrix (Q → F2) (R → F2) ℂ) (t : P.Loc → F2)
    (hA : ∀ e ∈ S, e.Fixes (Frag.posOfLoc P t) (vec A)) (h : P.locOp t * A ≠ 0) :
    t ∈ detRecords P R S := by
  have hv : vec (P.locOp t * A) ≠ 0 := by
    intro h0
    apply h
    ext y x
    simpa [vec] using congrFun h0 (Sum.elim y x)
  intro l hl
  have hf := SPauli.fixes_prod fun f hf => frag_sound P t S A hA f (hl f hf)
  refine ⟨fun hp => ?_, fun hp => ?_⟩
  · rcases F2.eq_zero_or_eq_one (sgnBit (SPauli.prod l).r (Frag.posOfLoc P t)) with h0 | h1
    · exact h0
    · exact absurd (hf.eq_zero_of_detector hp h1) hv
  · rcases F2.eq_zero_or_eq_one (sgnBit (SPauli.prod l).r (Frag.posOfLoc P t)) with h0 | h1
    · exact absurd (hf.eq_zero_of_detector_neg hp h0) hv
    · exact h1

/-- **Frame correction of detector-consistent records**: if the branch operator at `t` does not
annihilate the input `A` with the Pauli frame `v` applied, the record `t` corrected by the flip of
`v` is detector-consistent for the initial tableau of `A`. -/
theorem add_flipIn_mem_detRecords (P : Frag Q) (S : List (SPauli (Q ⊕ R)))
    (A : Matrix (Q → F2) (R → F2) ℂ) (hA : ∀ e ∈ S, ∀ τ, e.Fixes τ (vec A)) (v : Symp Q F2)
    (t : P.Loc → F2)
    (h : P.locOp t * (Pauli.toMatrix (GenPauli.ofSymp v) * A) ≠ 0) :
    t + P.flipIn v 0 ∈ detRecords P R S := by
  refine mem_detRecords_of_ne_zero P S A _ (fun e he => hA e he _) fun h0 => h ?_
  obtain ⟨c, hc⟩ := P.locOp_mul_toMatrix v t
  rw [← Matrix.mul_assoc, hc, Matrix.smul_mul, Matrix.mul_assoc, h0, Matrix.mul_zero, smul_zero]

end FTQCLean.Tower.Tableau
