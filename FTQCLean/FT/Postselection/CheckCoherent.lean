/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Postselection.CheckOverRotation

/-!
# The `Z`-flagged `d = 3` check with coherent noise at every location: wrong magic `O(q³)`

The circuit of `CheckFlagged` (Chan, Strikis, Sun, Cai, arXiv:2609.17706 v3, Section 6,
Figure 8; uniform `T` layers, see `FlaggedCertificate`, "The `T` convention"). A *location*
`ℓ : Fin L` sits at a fault position `pos ℓ` and carries an operator
`U ℓ = a ℓ • 1 + ∑_{k ∈ tm ℓ} b ℓ k • P_k`, a combination of the fault terms `tm ℓ` of
`FlaggedCertificate.faults` at that position. At each position the operators of its locations
are multiplied (in the order of `Fin L`) and inserted into the circuit (`circ`).

`coherent_bound`: if `‖a ℓ‖ ≤ 1`, `‖b ℓ k‖ ≤ q` and `M q ≤ 1` with `M = ∑_ℓ #(tm ℓ)`, the
accepted output has, along any code vector `φ ⊥ m̄`, a component at most
`e (M q)³ ‖φ‖ ‖m̄‖`. The proof expands `circ` as a multilinear function of the `U ℓ`
(`MultilinearMap.map_sum`); a choice of at most two fault terms leaves no wrong component by the
certificates of `FlaggedCertificate` (frames are linear).

Instances (not formalized here): at every position, one location per CNOT of the layer before
it with its 15 two-qubit Pauli terms, and one per other live qubit with `X`, `Y`, `Z`, give an
arbitrary coherent one- and two-qubit operator at every location, written in the Pauli basis
(`a ℓ` the identity coefficient). The over-rotations `e^{iεZ} = cos ε + i sin ε Z` of the `T`
gates are one more location per data qubit at `(true, 0)` and at `(false, 16)` with the single
term `Z` (as in `CheckOverRotation`), so with `q` replaced by `max(q, |sin ε|)` they are covered
by the same theorem. The `T` layers are uniform; see `FlaggedCertificate`, "The `T` convention",
for the pattern of Figure 8.

Limits: the noise sits at the fault positions of `faults` (after each layer); a unitary on a
location is assumed written with its identity coefficient bounded by 1, which holds for unitaries
by orthogonality of the Pauli basis but is not proved here; the location data are a
parameter (`coherent_bound` holds for any); one round; exact magic input;
normalized against `‖m̄‖`.
-/

open Matrix hiding vec
open Finset Pauli Cultivation ColorCode2D CheckCircuit FlaggedCertificate CheckFlagged
  CheckFlaggedBound CheckOverRotation

namespace CheckCoherent

variable {L : ℕ} (pos : Fin L → Bool × ℕ)

/-- The product of the location operators at the position `(b, n)`. -/
def atPos (U : Fin L → CheckFlagged.Op) (b : Bool) (n : ℕ) : CheckFlagged.Op :=
  (((List.finRange L).filter fun ℓ => pos ℓ = (b, n)).map U).prod

/-- **The check with the location operators `U`.** -/
noncomputable def circ (U : Fin L → CheckFlagged.Op) : CheckFlagged.Op :=
  CheckGSJBound.run gB (atPos pos U false) * p6 1 * CheckGSJBound.run gA (atPos pos U true)

theorem prod_update [DecidableEq (Fin L)] (l : List (Fin L)) (hl : l.Nodup)
    (U : Fin L → CheckFlagged.Op) (ℓ : Fin L) (hℓ : ℓ ∈ l) :
    ∃ A B, ∀ X, (l.map (Function.update U ℓ X)).prod = A * X * B := by
  induction l with
  | nil => simp at hℓ
  | cons m l ih =>
    obtain ⟨hm, hl'⟩ := List.nodup_cons.1 hl
    by_cases h : m = ℓ
    · subst h
      refine ⟨1, (l.map U).prod, fun X => ?_⟩
      rw [List.map_cons, List.prod_cons, Function.update_self, one_mul]
      congr 2
      exact List.map_congr_left fun k hk => Function.update_of_ne (by rintro rfl; exact hm hk) _ _
    · obtain ⟨A, B, hAB⟩ := ih hl' (by simpa [Ne.symm h] using hℓ)
      exact ⟨U m * A, B, fun X => by
        rw [List.map_cons, List.prod_cons, hAB, Function.update_of_ne h, Matrix.mul_assoc,
          Matrix.mul_assoc, Matrix.mul_assoc]⟩

theorem run_update [DecidableEq ℕ] (L' : CliffordCircuit (Fin 15)) (ins : ℕ → CheckFlagged.Op)
    (n₀ : ℕ) (h : n₀ ≤ L'.length) :
    ∃ P Q, ∀ Y, CheckGSJBound.run L' (Function.update ins n₀ Y) = P * Y * Q := by
  induction L' generalizing ins n₀ with
  | nil =>
    obtain rfl : n₀ = 0 := by simpa using h
    exact ⟨1, 1, fun Y => by simp [CheckGSJBound.run]⟩
  | cons g L' ih =>
    rcases n₀ with _ | n₀
    · exact ⟨CheckGSJBound.run L' (fun n => ins (n + 1)) * g.toMatrix, 1, fun Y => by
        simp [CheckGSJBound.run]⟩
    · obtain ⟨P, Q, hPQ⟩ := ih (fun n => ins (n + 1)) n₀ (by simpa using h)
      refine ⟨P, Q * g.toMatrix * ins 0, fun Y => ?_⟩
      have : (fun n => Function.update ins (n₀ + 1) Y (n + 1)) =
          Function.update (fun n => ins (n + 1)) n₀ Y := by
        funext n; by_cases hn : n = n₀ <;> simp [hn]
      simp only [CheckGSJBound.run, this, hPQ, Function.update_of_ne (Nat.succ_ne_zero n₀).symm,
        Matrix.mul_assoc]

theorem atPos_update [DecidableEq (Fin L)] (U : Fin L → CheckFlagged.Op) (ℓ : Fin L) (X)
    {b : Bool} {n : ℕ} (h : pos ℓ ≠ (b, n)) :
    atPos pos (Function.update U ℓ X) b n = atPos pos U b n :=
  congrArg List.prod (List.map_congr_left fun k hk => Function.update_of_ne (by
    rintro rfl; exact h (by simpa using (List.mem_filter.1 hk).2)) _ _)

theorem circ_update [DecidableEq (Fin L)] (hpos : ∀ ℓ, (pos ℓ).2 ≤ 16)
    (U : Fin L → CheckFlagged.Op) (ℓ : Fin L) :
    ∃ A B, ∀ X, circ pos (Function.update U ℓ X) = A * X * B := by
  obtain ⟨A0, B0, h0⟩ := prod_update (((List.finRange L).filter fun k => pos k = pos ℓ))
    ((List.nodup_finRange L).filter _) U ℓ (by simp)
  have hat : ∀ b X, atPos pos (Function.update U ℓ X) b = if b = (pos ℓ).1 then
      Function.update (atPos pos U b) (pos ℓ).2 (A0 * X * B0) else atPos pos U b := fun b X => by
    funext n
    by_cases hb : b = (pos ℓ).1
    · by_cases hn : n = (pos ℓ).2
      · subst hb hn; simp only [↓reduceIte, Function.update_self]; exact h0 X
      · simp only [hb, ↓reduceIte]
        rw [Function.update_of_ne hn, atPos_update pos U ℓ X (fun e => hn (by rw [e]))]
    · simp only [hb, ↓reduceIte]
      rw [atPos_update pos U ℓ X (fun e => hb (by rw [e]))]
  rcases hp : pos ℓ with ⟨b0, n0⟩
  have hn0 : n0 ≤ 16 := by have := hpos ℓ; rwa [hp] at this
  cases b0
  · obtain ⟨P, Q, hPQ⟩ := run_update gB (atPos pos U false) n0 (by rw [gB_length]; exact hn0)
    refine ⟨P * A0, B0 * Q * p6 1 * CheckGSJBound.run gA (atPos pos U true), fun X => ?_⟩
    simp only [circ, hat, hp, ↓reduceIte, Bool.true_eq_false, hPQ, Matrix.mul_assoc]
  · obtain ⟨P, Q, hPQ⟩ := run_update gA (atPos pos U true) n0 (by rw [gA_length]; exact hn0)
    refine ⟨CheckGSJBound.run gB (atPos pos U false) * p6 1 * P * A0, B0 * Q, fun X => ?_⟩
    simp only [circ, hat, hp, ↓reduceIte, Bool.false_eq_true, hPQ, Matrix.mul_assoc]

/-- **The accepted output is multilinear in the location operators.** -/
noncomputable def Φ (hpos : ∀ ℓ, (pos ℓ).2 ≤ 16) :
    MultilinearMap (RingHom.id ℂ) (fun _ : Fin L => CheckFlagged.Op) ((Fin 7 → F2) → ℂ) where
  toFun U := outL (circ pos U)
  map_update_add' U ℓ X Y := by
    obtain ⟨A, B, h⟩ := circ_update pos hpos U ℓ
    rw [h, h, h, Matrix.mul_add, Matrix.add_mul, map_add]
  map_update_smul' U ℓ c X := by
    obtain ⟨A, B, h⟩ := circ_update pos hpos U ℓ
    rw [h, h, Matrix.mul_smul, Matrix.smul_mul, map_smul]; rfl

/-! ### The expansion -/

variable (tm : Fin L → Finset (Fin N)) (a : Fin L → ℂ) (b : Fin L → Fin N → ℂ)

/-- The Pauli of a choice: the identity or a fault term. -/
def Qm : Option (Fin N) → Pauli (Fin 15)
  | none => 1
  | some k => (fault k).2

/-- The coefficient of a choice at the location `ℓ`. -/
def w (ℓ : Fin L) : Option (Fin N) → ℂ
  | none => a ℓ
  | some k => if k ∈ tm ℓ then b ℓ k else 0

/-- **The location operator** `a ℓ • 1 + ∑_{k ∈ tm ℓ} b ℓ k • P_k`. -/
noncomputable def Uop (ℓ : Fin L) : CheckFlagged.Op :=
  a ℓ • 1 + ∑ k ∈ tm ℓ, b ℓ k • toMatrix (fault k).2

theorem Uop_eq (ℓ : Fin L) : Uop tm a b ℓ = ∑ o, w tm a b ℓ o • toMatrix (Qm o) := by
  rw [Fintype.sum_option]
  simp only [Uop, w, Qm, map_one, ite_smul, zero_smul, ← sum_filter, filter_mem_eq_inter,
    univ_inter]

/-- **The accepted output as a sum over the choices of terms.** -/
theorem outL_expand (hpos : ∀ ℓ, (pos ℓ).2 ≤ 16) :
    outL (circ pos (Uop tm a b)) = ∑ r : Fin L → Option (Fin N),
      (∏ ℓ, w tm a b ℓ (r ℓ)) • outL (circ pos fun ℓ => toMatrix (Qm (r ℓ))) := by
  have hU : Uop tm a b = fun ℓ => ∑ o, w tm a b ℓ o • toMatrix (Qm o) := funext (Uop_eq tm a b)
  change Φ pos hpos (Uop tm a b) = _
  rw [hU, (Φ pos hpos).map_sum fun ℓ o => w tm a b ℓ o • toMatrix (Qm o)]
  exact sum_congr rfl fun r _ => (Φ pos hpos).map_smul_univ _ _

/-! ### The frame of a choice -/

/-- The Paulis inserted at `(bb, n)` by the choice `r`. -/
def eP (r : Fin L → Option (Fin N)) (bb : Bool) (n : ℕ) : Pauli (Fin 15) :=
  (((List.finRange L).filter fun ℓ => pos ℓ = (bb, n)).map fun ℓ => Qm (r ℓ)).prod

theorem atPos_r (r : Fin L → Option (Fin N)) (bb : Bool) :
    atPos pos (fun ℓ => toMatrix (Qm (r ℓ))) bb = fun n => toMatrix (eP pos r bb n) := by
  funext n; simp only [atPos, eP, map_list_prod, List.map_map, Function.comp_def]

theorem apply_one (C : CliffordCircuit (Fin 15)) : C.apply 1 = 1 := by
  rw [← CliffordCircuit.toPauliAut_apply, map_one]

theorem sum_filter_list {M : Type*} [AddCommMonoid M] (p : Fin L → Prop) [DecidablePred p]
    (f : Fin L → M) : (((List.finRange L).filter p).map f).sum = ∑ ℓ, if p ℓ then f ℓ else 0 := by
  rw [Fin.sum_univ_def]
  induction List.finRange L with
  | nil => rfl
  | cons x l ih => by_cases hx : p x <;> simp [hx, ih]

theorem symp_halfR (hpos : ∀ ℓ, (pos ℓ).2 ≤ 16) (L' : CliffordCircuit (Fin 15))
    (hL : L'.length = 16) (r : Fin L → Option (Fin N)) (bb : Bool) :
    (frun L' (eP pos r bb)).toSymp = ∑ ℓ, if (pos ℓ).1 = bb then
      (CliffordCircuit.apply (L'.drop (pos ℓ).2) (Qm (r ℓ))).toSymp else 0 := by
  rw [symp_frun, hL]
  simp only [eP, symp_apply_prod, List.map_map, Function.comp_def, sum_filter_list]
  rw [sum_comm]
  refine sum_congr rfl fun ℓ _ => ?_
  split_ifs with h
  · rw [sum_eq_single (pos ℓ).2 (fun n _ hn => by
      simp only [ite_eq_right_iff]; exact fun e => absurd (by rw [e]) hn)
      (fun h' => absurd (mem_range.2 (Nat.lt_succ_of_le (hpos ℓ))) h')]
    exact ite_eq_left_iff.2 fun hc => absurd (Prod.ext h rfl : pos ℓ = (bb, (pos ℓ).2)) hc
  · exact sum_eq_zero fun n _ => by
      simp only [ite_eq_right_iff]; exact fun e => absurd (by rw [e]) h

/-- The contribution of a choice at one location. -/
def gam : Option (Fin N) → Symp (Fin 15) F2
  | none => 0
  | some k => (frame (fault k).1 (fault k).2).2.toSymp

/-- Its root syndrome. -/
def rho : Option (Fin N) → F2
  | none => 0
  | some k => (frame (fault k).1 (fault k).2).1

/-- The final frame of a choice. -/
def finR (r : Fin L → Option (Fin N)) : Pauli (Fin 15) :=
  frun gB (eP pos r false) * gB.apply (clr (frun gA (eP pos r true)))

variable {pos tm} in
theorem frame_r (htm : ∀ ℓ, ∀ k ∈ tm ℓ, (fault k).1 = pos ℓ) (hpos : ∀ ℓ, (pos ℓ).2 ≤ 16)
    {r : Fin L → Option (Fin N)} (hr : ∀ ℓ k, r ℓ = some k → k ∈ tm ℓ) :
    (finR pos r).toSymp = ∑ ℓ, gam (r ℓ) ∧ (frun gA (eP pos r true)).z 6 = ∑ ℓ, rho (r ℓ) := by
  have hA := symp_halfR pos hpos gA gA_length r true
  refine ⟨?_, ?_⟩
  · rw [finR, GenPauli.toSymp_mul, symp_gB, symp_clr, hA, symp_halfR pos hpos gB gB_length,
      map_sum, mulVec_sum, ← sum_add_distrib]
    refine sum_congr rfl fun ℓ _ => ?_
    rcases hrℓ : r ℓ with _ | k
    · simp [Qm, gam, apply_one]
    · have hp := htm ℓ k (hr ℓ k hrℓ)
      rcases hk : (fault k).1 with ⟨bb, i⟩
      rw [hk] at hp; rw [← hp]
      cases bb <;> simp [Qm, gam, frame, hk, symp_gB, symp_clr]
  · have h := congrFun hA (Sum.inr 6)
    simp only [Finset.sum_apply] at h
    rw [show (frun gA (eP pos r true)).z 6 = (frun gA (eP pos r true)).toSymp (Sum.inr 6) from rfl,
      h]
    refine sum_congr rfl fun ℓ _ => ?_
    rcases hrℓ : r ℓ with _ | k
    · simp [Qm, rho, apply_one]
    · have hp := htm ℓ k (hr ℓ k hrℓ)
      rcases hk : (fault k).1 with ⟨bb, i⟩
      rw [hk] at hp; rw [← hp]
      cases bb <;> simp [Qm, rho, frame, hk, GenPauli.toSymp, Symp.mk]

/-! ### At most two chosen terms -/

variable {φ : (Fin 7 → F2) → ℂ}

theorem zero_of_masks (eA eB : ℕ → Pauli (Fin 15)) {rr : Bool} {x z : ℕ}
    (ha : accept rr x z = true) (hr : (frun gA eA).z 6 = if rr then 1 else 0)
    (hs : (frun gB eB * gB.apply (clr (frun gA eA))).toSymp = Symp.mk (vec x) (vec z))
    (hφ : φ ∈ tri7.toStabCode.codeSpace) (hφm : star φ ⬝ᵥ mag = 0) :
    star φ ⬝ᵥ outL (CheckGSJBound.run gB (fun n => toMatrix (eB n)) * p6 1 *
      CheckGSJBound.run gA (fun n => toMatrix (eA n))) = 0 := by
  change star φ ⬝ᵥ ((1 / 64 : ℂ) • (tN *ᵥ readout (_ *ᵥ lift (tNᴴ *ᵥ mag)))) = 0
  rw [full_lift, dotProduct_smul]
  split_ifs with h
  · rw [show readout (0 : V) = 0 from funext fun x => by simp [readout]]; simp
  · have hr' : rr = false := by cases rr <;> simp_all
    rw [wrong_eq_zero_accept ha (congrArg Symp.x hs) (congrArg Symp.z hs) hr' hφ hφm, smul_zero]

theorem fm_mem (k : Fin N) : fm k ∈ frs := by
  rw [fm, List.getD_eq_getElem _ _ (by rw [frs_length]; exact k.isLt)]; exact List.getElem_mem _

theorem gam_some (k : Fin N) : gam (some k) = Symp.mk (vec (fm k).2.1) (vec (fm k).2.2) ∧
    rho (some k) = if (fm k).1 then 1 else 0 := ⟨(frame_fault k).2, (frame_fault k).1⟩

theorem symp_add (x z x' z' : ℕ) :
    Symp.mk (vec x) (vec z) + Symp.mk (vec x') (vec z') = Symp.mk (vec (x ^^^ x'))
      (vec (z ^^^ z') : Fin 15 → F2) := by
  rw [vec_xor, vec_xor]; funext t; rcases t with t | t <;> rfl

variable {pos tm} in
/-- **At most two chosen fault terms leave no wrong magic component.** -/
theorem zero_r (htm : ∀ ℓ, ∀ k ∈ tm ℓ, (fault k).1 = pos ℓ) (hpos : ∀ ℓ, (pos ℓ).2 ≤ 16)
    {r : Fin L → Option (Fin N)} (hr : ∀ ℓ k, r ℓ = some k → k ∈ tm ℓ)
    (hP : (univ.filter fun ℓ => r ℓ ≠ none).card ≤ 2)
    (hφ : φ ∈ tri7.toStabCode.codeSpace) (hφm : star φ ⬝ᵥ mag = 0) :
    star φ ⬝ᵥ outL (circ pos fun ℓ => toMatrix (Qm (r ℓ))) = 0 := by
  obtain ⟨h1, h2⟩ := frame_r htm hpos hr
  rw [circ, atPos_r, atPos_r]
  set P := univ.filter fun ℓ => r ℓ ≠ none
  have hsum : ∀ {M : Type} [AddCommMonoid M] (f : Option (Fin N) → M), f none = 0 →
      ∑ ℓ, f (r ℓ) = ∑ ℓ ∈ P, f (r ℓ) := fun f h0 => by
    rw [sum_filter]; exact sum_congr rfl fun ℓ _ => by split_ifs with h <;> simp_all
  rw [hsum _ rfl] at h1; rw [hsum _ rfl] at h2
  have h0 : accept false 0 0 = true := by decide +kernel
  have hz : Symp.mk (vec 0) (vec 0 : Fin 15 → F2) = 0 := by
    funext t; rcases t with t | t <;> simp [Symp.mk, vec]
  rcases Nat.lt_or_ge P.card 1 with c0 | c1
  · rw [card_eq_zero.1 (show P.card = 0 by omega), sum_empty] at h1 h2
    exact zero_of_masks _ _ h0 (by rw [h2]; rfl) (h1.trans hz.symm) hφ hφm
  rcases Nat.lt_or_ge P.card 2 with c1' | c2
  · obtain ⟨ℓ, hℓ⟩ := card_eq_one.1 (show P.card = 1 by omega)
    obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.1 (by
      have h : ℓ ∈ P := hℓ ▸ mem_singleton_self ℓ; simpa [P] using h)
    rw [hℓ, sum_singleton, hk, (gam_some k).1] at h1
    rw [hℓ, sum_singleton, hk, (gam_some k).2] at h2
    exact zero_of_masks _ _ (singles_ok _ (fm_mem k)) h2 h1 hφ hφm
  · obtain ⟨ℓ, ℓ', hne, hP2⟩ := card_eq_two.1 (show P.card = 2 by omega)
    obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.1 (by
      have h : ℓ ∈ P := hP2 ▸ mem_insert_self ℓ {ℓ'}; simpa [P] using h)
    obtain ⟨k', hk'⟩ := Option.ne_none_iff_exists'.1 (by
      have h : ℓ' ∈ P := hP2 ▸ (by simp : ℓ' ∈ ({ℓ, ℓ'} : Finset (Fin L))); simpa [P] using h)
    rw [hP2, sum_pair hne, hk, hk', (gam_some k).1, (gam_some k').1, symp_add] at h1
    rw [hP2, sum_pair hne, hk, hk', (gam_some k).2, (gam_some k').2] at h2
    by_cases hkk : k = k'
    · subst hkk
      rw [Nat.xor_self, Nat.xor_self] at h1
      exact zero_of_masks _ _ h0 (by rw [h2, CharTwo.add_self_eq_zero]; rfl) h1 hφ hφm
    · exact zero_of_masks _ _ (pair_ok k.isLt k'.isLt (Fin.val_ne_of_ne hkk))
        (by rw [h2]; cases (fm k).1 <;> cases (fm k').1 <;> rfl) h1 hφ hφm

/-! ### The bound -/

/-- The number of fault terms of the locations. -/
def M : ℕ := ∑ ℓ, (tm ℓ).card

/-- The bound of the coefficient of a choice at one location. -/
def v (q : ℝ) (ℓ : Fin L) (o : Option (Fin N)) : ℝ :=
  Option.elim o 1 fun k => if k ∈ tm ℓ then q else 0

theorem v_nonneg {q : ℝ} (hq : 0 ≤ q) (ℓ : Fin L) (o : Option (Fin N)) : 0 ≤ v tm q ℓ o := by
  rcases o with _ | k
  · simp [v]
  · simp only [v, Option.elim]; split_ifs <;> simp [hq]

/-- The tail: choices of at least three terms. -/
theorem tail_choice {q : ℝ} (hq0 : 0 ≤ q) (hM : 0 < M tm) (hq : M tm * q ≤ 1) :
    ∑ r : Fin L → Option (Fin N), (if 3 ≤ (univ.filter fun ℓ => r ℓ ≠ none).card then
      ∏ ℓ, v tm q ℓ (r ℓ) else 0) ≤ Real.exp 1 * (M tm * q) ^ 3 := by
  have hm : (0 : ℝ) < M tm := by exact_mod_cast hM
  set m : ℝ := (M tm : ℝ)
  have hstep : ∀ r : Fin L → Option (Fin N), (if 3 ≤ (univ.filter fun ℓ => r ℓ ≠ none).card then
      ∏ ℓ, v tm q ℓ (r ℓ) else 0) ≤ (m * q) ^ 3 * ∏ ℓ, v tm (1 / m) ℓ (r ℓ) := fun r => by
    split_ifs with h
    · have h1 : ∏ ℓ, v tm q ℓ (r ℓ) = ∏ ℓ, ((m * q) ^ (if r ℓ ≠ none then 1 else 0) *
          v tm (1 / m) ℓ (r ℓ)) := prod_congr rfl fun ℓ _ => by
        rcases r ℓ with _ | k
        · simp [v]
        · simp only [v, Option.elim, ne_eq, reduceCtorEq, not_false_eq_true, ↓reduceIte, pow_one]
          split_ifs
          · field_simp
          · ring
      rw [h1, prod_mul_distrib, prod_pow_eq_pow_sum, sum_boole, Nat.cast_id]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (by positivity) hq h)
        (prod_nonneg fun ℓ _ => v_nonneg tm (by positivity) ℓ _)
    · exact mul_nonneg (by positivity) (prod_nonneg fun ℓ _ => v_nonneg tm (by positivity) ℓ _)
  have hsum : ∀ ℓ, ∑ o, v tm (1 / m) ℓ o = (tm ℓ).card / m + 1 := fun ℓ => by
    rw [Fintype.sum_option]; simp [v, div_eq_mul_inv, add_comm]
  calc _ ≤ ∑ r : Fin L → Option (Fin N), (m * q) ^ 3 * ∏ ℓ, v tm (1 / m) ℓ (r ℓ) :=
        sum_le_sum fun r _ => hstep r
    _ = (m * q) ^ 3 * ∏ ℓ, ((tm ℓ).card / m + 1) := by
        rw [← mul_sum, ← Fintype.prod_sum]; simp only [hsum]
    _ ≤ (m * q) ^ 3 * Real.exp 1 := by
        gcongr
        calc ∏ ℓ, ((tm ℓ).card / m + 1) ≤ ∏ ℓ, Real.exp ((tm ℓ).card / m) :=
              prod_le_prod₀ (fun _ _ => by positivity) fun _ _ => Real.add_one_le_exp _
          _ = Real.exp 1 := by
              rw [← Real.exp_sum, ← sum_div, show (∑ ℓ, ((tm ℓ).card : ℝ)) = m by
                simp [m, M]]; rw [div_self hm.ne']
    _ = _ := mul_comm _ _

theorem circ_sq (r : Fin L → Option (Fin N)) (w' : V) :
    CheckGSJBound.sq ((circ pos fun ℓ => toMatrix (Qm (r ℓ))) *ᵥ w') ≤ CheckGSJBound.sq w' := by
  have hu : ∀ bb n, atPos pos (fun ℓ => toMatrix (Qm (r ℓ))) bb n ∈ unitaryGroup _ ℂ :=
    fun bb n => Submonoid.list_prod_mem _ fun _ hM => by
      obtain ⟨ℓ, -, rfl⟩ := List.mem_map.1 hM; exact toMatrix_mem_unitaryGroup _
  exact CheckGSJBound.sq_proj_le (CheckGSJBound.run_mem gB _ (hu false))
    (CheckGSJBound.run_mem gA _ (hu true)) (by ext i <;> simp [x6, CharTwo.add_self_eq_zero]) w'

variable {pos tm} in
/-- **The `Z`-flagged `d = 3` check with coherent noise at every location: wrong magic is
`O(q³)`.** With the location operators `U ℓ = a ℓ • 1 + ∑_{k ∈ tm ℓ} b ℓ k • P_k`
(`‖a ℓ‖ ≤ 1`, `‖b ℓ k‖ ≤ q`, every term of `tm ℓ` a fault term at `pos ℓ`), `M = ∑ #(tm ℓ)`
and `M q ≤ 1`: for every code vector `φ ⊥ m̄`, `|⟨φ, out⟩| ≤ e (M q)³ ‖φ‖ ‖m̄‖`. -/
theorem coherent_bound (htm : ∀ ℓ, ∀ k ∈ tm ℓ, (fault k).1 = pos ℓ) (hpos : ∀ ℓ, (pos ℓ).2 ≤ 16)
    {q : ℝ} (ha : ∀ ℓ, ‖a ℓ‖ ≤ 1) (hb : ∀ ℓ k, ‖b ℓ k‖ ≤ q) (hq0 : 0 ≤ q) (hM : 0 < M tm)
    (hq : M tm * q ≤ 1) (hφ : φ ∈ tri7.toStabCode.codeSpace) (hφm : star φ ⬝ᵥ mag = 0) :
    ‖star φ ⬝ᵥ outL (circ pos (Uop tm a b))‖ ≤ Real.exp 1 * (M tm * q) ^ 3 *
      Real.sqrt (CheckGSJBound.sq φ * CheckGSJBound.sq mag) := by
  set R := Real.sqrt (CheckGSJBound.sq φ * CheckGSJBound.sq mag)
  have hv : ∀ r : Fin L → Option (Fin N), 0 ≤ ∏ ℓ, v tm q ℓ (r ℓ) := fun r =>
    prod_nonneg fun ℓ _ => v_nonneg tm hq0 ℓ _
  rw [outL_expand pos tm a b hpos, dotProduct_sum]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun r _ => ?_).trans
    ((sum_mul _ _ R).symm.le.trans (mul_le_mul_of_nonneg_right (tail_choice tm hq0 hM hq)
      (Real.sqrt_nonneg _))))
  rw [dotProduct_smul, smul_eq_mul, norm_mul]
  by_cases hadm : ∀ ℓ k, r ℓ = some k → k ∈ tm ℓ
  · split_ifs with h3
    · refine mul_le_mul ?_ ((CheckGSJBound.norm_dot_le _ _).trans (Real.sqrt_le_sqrt
        (mul_le_mul_of_nonneg_left (sq_outM_le _ (circ_sq pos r))
        (sum_nonneg fun _ _ => by positivity)))) (norm_nonneg _) (hv r)
      rw [norm_prod]
      exact prod_le_prod₀ (fun _ _ => norm_nonneg _) fun ℓ _ => by
        rcases hr : r ℓ with _ | k
        · simpa [w, v] using ha ℓ
        · simp only [w, v, Option.elim]; split_ifs <;> simp [hb]
    · rw [zero_r htm hpos hadm (by omega) hφ hφm]; simp
  · push Not at hadm
    obtain ⟨ℓ, k, hk, hnk⟩ := hadm
    rw [prod_eq_zero (mem_univ ℓ) (by simp [w, hk, hnk]), norm_zero, zero_mul]
    exact mul_nonneg (by split_ifs; exacts [hv r, le_rfl]) (Real.sqrt_nonneg _)

end CheckCoherent
