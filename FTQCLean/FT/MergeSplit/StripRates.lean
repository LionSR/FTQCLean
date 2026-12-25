/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.MergeSplit.StripCircuit

/-!
# One circuit with several merges: the rates of the links

As in `SeamRates.lean`, for the circuit with several seams. If no two seams are adjacent
(`Windows.Apart`), then a link has at most one wire with an additional rate.
-/

open Finset Matrix FTQCLean.Semantics QuantumCircuit ComposableFT

namespace FowlerCircuit.Strip

variable {m T : ℕ} {a b : CheckBasis} {W : Windows}

/-- **No two seams are adjacent**, and every seam has a merge of at least one round. So every patch
between two seams has distance at least two. -/
structure Windows.Apart (W : Windows) : Prop where
  /-- Two adjacent columns are not both seams. -/
  apart : ∀ k, W.cut k → ¬ W.cut (k + 1)
  /-- The merges are not empty. -/
  lt : ∀ k, W.cut k → W.t₁ k < W.t₂ k

/-! ### Comparison with the memory experiment -/

open Classical in
/-- The additional rate, in units of `1/15`, of the operation of the new circuit in the place of
`op`: a qubit without partner waits, or a qubit of the seam is prepared or measured instead of
waiting. -/
noncomputable def extraRate (a b : CheckBasis) (W : Windows) (n : ℕ) (e : Sym2 (ℤ × ℤ × ℤ)) :
    TimedOp (Qubit m T) → ℝ
  | .cnot c t => if Absent b W n c ∧ ¬ Absent b W n t ∧
        link a (n + 1) (t.role a) = some e then 6
      else if Absent b W n t ∧ ¬ Absent b W n c ∧
        link a (n + 1) (c.role a) = some e then 6 else 0
  | .idle q => if a = b ∧ IsSeamQubit b W q ∧ (n = 8 * W.start b q ∨ n + 1 = 8 * W.stop b q) ∧
      link a (n + 1) (q.role a) = some e then 5 else 0
  | _ => 0

theorem extraRate_nonneg (n : ℕ) (e : Sym2 (ℤ × ℤ × ℤ)) (op : TimedOp (Qubit m T)) :
    0 ≤ extraRate a b W n e op := by
  cases op <;> simp only [extraRate] <;> (try split_ifs) <;> norm_num

/-- The link of a qubit of the seam does not change at the end of the merge. -/
theorem link_seam {n : ℕ} {q : Qubit m T} (hs : IsSeamQubit b W q) (hn : n + 1 = 8 * W.stop b q)
    (hT : n + 1 ≤ 8 * T + 7) : link b n (q.role b) = link b (n + 1) (q.role b) := by
  have hl := lag_mem b
  unfold IsSeamQubit at hs
  cases hq : q.role b with
  | v i Y =>
    simp only [link, ite_eq_left hT, ite_eq_left (show n ≤ 8 * T + 7 by omega)]
    rw [show (n + (5 - lag b)) / 8 = (n + 1 + (5 - lag b)) / 8 by omega,
      show (n + (2 + lag b)) / 8 = (n + 1 + (2 + lag b)) / 8 by omega]
  | _ => rw [hq] at hs; exact hs.elim

/-- **One operation of the new circuit** has at most the rate of the operation in the memory
experiment of the basis `a`, plus the additional rate. -/
theorem opRate_convert_le {n : ℕ} (e : Sym2 (ℤ × ℤ × ℤ))
    {op : TimedOp (Qubit m T)} (hop : HasOp b n op) :
    (convert b W n op).elim 0 (opRate a n e) ≤
      opRate a n e (rebase a op) + extraRate a b W n e op / 15 := by
  have h0 := opRate_nonneg (a := a) n e (rebase a op)
  have h1 := extraRate_nonneg (a := a) (b := b) (W := W) n e op
  have hnone : (none : Option (TimedOp (Qubit m T))).elim 0 (opRate a n e) ≤
      opRate a n e (rebase a op) + extraRate a b W n e op / 15 := by
    rw [Option.elim_none]
    positivity
  have hsame : ∀ {op'}, op' = rebase a op → opRate a n e op' ≤
      opRate a n e (rebase a op) + extraRate a b W n e op / 15 := by
    rintro _ rfl
    linarith
  cases op with
  | prep b' q =>
    by_cases hd : IsData q
    · have hr : rebase a (.prep b' q) = .prep a q := by cases q <;> first | rfl | exact hd.elim
      have hval : opRate a n e (rebase a (.prep b' q)) =
          if link a (n + 1) (q.role a) = some e then 1 else 0 := by
        rw [hr, opRate_prep, frame_of_isData hd, ite_eq_left rfl]
      simp only [convert]
      split_ifs
      · exact hnone
      · rw [Option.elim_some, hval, opRate_idle]
        split_ifs <;> linarith
      · rw [Option.elim_some, hval, opRate_prep]
        split_ifs <;> linarith
    · have hr : rebase a (.prep b' q) = .prep b' q := by
        cases q <;> first | rfl | exact (hd trivial).elim
      simp only [convert, ite_eq_right fun h : IsData q ∧ _ => hd h.1]
      split_ifs
      · exact hnone
      · exact hsame hr.symm
  | idle q =>
    have hidle : opRate a n e (rebase a (.idle q)) =
        if link a (n + 1) (q.role a) = some e then 2 / 3 else 0 := opRate_idle n e q
    have hx : ∀ {x : ℝ}, IsSeamQubit b W q → n = 8 * W.start b q ∨ n + 1 = 8 * W.stop b q →
        (x ≤ if link a (n + 1) (q.role a) = some e then (if a = b then 1 else 0) else 0) →
        x ≤ opRate a n e (rebase a (.idle q)) + extraRate a b W n e (.idle q) / 15 := by
      intro x hs hn' hx
      rw [hidle]
      simp only [extraRate, hs, hn', true_and]
      split_ifs at hx ⊢ <;> first | linarith | (exfalso; tauto)
    simp only [convert]
    split_ifs with h2 h3 h4
    · exact hnone
    · refine hx h3.1 (Or.inl h3.2) ?_
      rw [Option.elim_some, opRate_prep, frame_of_isData h3.1.isData]
    · refine hx h4.1 (Or.inr h4.2) ?_
      rw [Option.elim_some, opRate_meas, frame_of_isData h4.1.isData]
      by_cases hab : a = b
      · subst hab
        have hT : n + 1 ≤ 8 * T + 7 := by
          have := h4.1.isData
          cases q <;> first | exact hop.2.1 | exact this.elim
        rw [link_seam h4.1 h4.2 hT]
      · rw [ite_eq_right hab, ite_self, ite_self]
    · exact hsame rfl
  | had q =>
    simp only [convert]
    split_ifs
    · exact hnone
    · exact hsame rfl
  | cnot c t =>
    have hct : c ≠ t := HasCNOT.ne (n := n) hop
    have hx : ∀ q : Qubit m T, q = c ∨ q = t → (link a (n + 1) (q.role a) = some e →
        extraRate a b W n e (.cnot c t) = 6) →
        opRate a n e (.idle q) ≤ opRate a n e (rebase a (.cnot c t)) +
          extraRate a b W n e (.cnot c t) / 15 := by
      intro q hq hx
      have h2 : _ ≤ opRate a n e (rebase a (.cnot c t)) := le_opRate_cnot (a := a) (e := e) hct hq
      rw [opRate_idle]
      split_ifs at h2 ⊢ with h3
      · rw [hx h3]
        linarith
      · linarith
    by_cases hAc : Absent b W n c <;> by_cases hAt : Absent b W n t
    · simp only [convert, ite_eq_left hAc, ite_eq_left hAt]
      exact hnone
    · simp only [convert, ite_eq_left hAc, ite_eq_right hAt]
      exact hx t (Or.inr rfl) fun h2 => ite_eq_left ⟨hAc, hAt, h2⟩
    · simp only [convert, ite_eq_right hAc, ite_eq_left hAt]
      exact hx c (Or.inl rfl) fun h2 =>
        (ite_eq_right fun h3 => hAc h3.1).trans (ite_eq_left ⟨hAt, hAc, h2⟩)
    · simp only [convert, ite_eq_right hAc, ite_eq_right hAt]
      exact hsame rfl
  | meas b' q =>
    by_cases hd : IsData q
    · have hr : rebase a (.meas b' q) = .meas a q := by cases q <;> first | rfl | exact hd.elim
      have hval : opRate a n e (rebase a (.meas b' q)) =
          if link a n (q.role a) = some e then 1 else 0 := by
        rw [hr, opRate_meas, frame_of_isData hd, ite_eq_left rfl]
      simp only [convert]
      split_ifs
      · exact hnone
      · exact hnone
      · rw [Option.elim_some, hval, opRate_meas]
        split_ifs <;> linarith
    · have hr : rebase a (.meas b' q) = .meas b' q := by
        cases q <;> first | rfl | exact (hd trivial).elim
      simp only [convert, ite_eq_right fun h : IsData q ∧ _ => hd h.1]
      split_ifs
      · exact hnone
      · exact hsame hr.symm

/-! ### The additional rate of a link -/

/-- **The wires with an additional rate**, by the roles in the basis `a`: the wire of the qubit `q`
after step `n`. For the preserved basis these are the ancillas of the checks at the seam, the data
qubits next to the seam, and the qubits of the seam when they are prepared and measured. For the
measured basis these are the data qubits and the ancillas next to the seam. -/
def IsExtraWire (a b : CheckBasis) (W : Windows) (n : ℕ) (q : Qubit m T) : Prop :=
  if a = b then match q with
    | .za r _ Y => ∃ k, W.cut k ∧ ¬ (W.t₁ k ≤ r.val ∧ r.val < W.t₂ k) ∧
        ((Y.val = k + 1 ∧ n = 8 * r + (5 - lag a)) ∨ (Y.val = k ∧ n = 8 * r + (2 + lag a)))
    | .h _ Y => ∃ k, W.cut k ∧ ¬ (W.t₁ k ≤ n / 8 ∧ n / 8 < W.t₂ k) ∧
        ((Y.val = k ∧ n % 8 = 5 - lag a) ∨ (Y.val = k + 1 ∧ n % 8 = 2 + lag a))
    | .v _ Y => ∃ k, W.cut k ∧ Y.val = k ∧ (n = 8 * W.t₁ k ∨ n + 1 = 8 * W.t₂ k)
    | .xa _ _ _ => False
  else match q with
    | .h X _ => ∃ k, W.cut k ∧ ¬ (W.t₁ k ≤ n / 8 ∧ n / 8 < W.t₂ k) ∧
        ((X.val = k ∧ n % 8 = lag a) ∨ (X.val = k + 1 ∧ n % 8 = 7 - lag a))
    | .xa r X _ => ∃ k, W.cut k ∧ ¬ (W.t₁ k ≤ r.val ∧ r.val < W.t₂ k) ∧
        ((X.val = k + 1 ∧ n = 8 * r + lag a) ∨ (X.val = k ∧ n = 8 * r + (7 - lag a)))
    | _ => False

/-- The gates between a qubit of a seam and an ancilla in the same column. -/
theorem absent_iff_of_cnot {n : ℕ} {c t : Qubit m T} (h : HasCNOT n c t)
    (hc : (∃ r X Y, c.role b = .xa r X Y) ∧ (∃ i Y, t.role b = .v i Y) ∨
      (∃ i Y, c.role b = .v i Y) ∧ ∃ r X Y, t.role b = .xa r X Y) :
    Absent b W n c ↔ Absent b W n t := by
  cases b <;> cases c <;> cases t <;> try exact h.elim
  all_goals
    first
    | exact absent_iff_of_col rfl rfl (by simp only [HasCNOT] at h; omega)
        (by simp only [HasCNOT] at h; omega)
    | exact (absent_iff_of_col rfl rfl (by simp only [HasCNOT] at h; omega)
        (by simp only [HasCNOT] at h; omega)).symm
    | (exfalso; simp [Qubit.role, Qubit.transpose] at hc)

/-- A gate with one absent qubit gives an additional rate on the wire of the other one. -/
theorem isExtraWire_of_cnot {n : ℕ} {c t : Qubit m T} (h : HasCNOT n c t) :
    (Absent b W n c → ¬ Absent b W n t → IsExtraWire a b W n (t.role a)) ∧
      (Absent b W n t → ¬ Absent b W n c → IsExtraWire a b W n (c.role a)) := by
  by_cases hp : Absent b W n c ↔ Absent b W n t
  · exact ⟨fun h1 h2 => absurd (hp.1 h1) h2, fun h1 h2 => absurd (hp.2 h1) h2⟩
  have hp' := mt (absent_iff_of_cnot (W := W) (b := b) h) hp
  clear hp
  constructor <;> intro h1 h2 <;> clear h2 <;>
    cases a <;> cases b <;> cases c <;> cases t <;> simp only [HasCNOT] at h <;>
    simp only [Absent, IsSeamQubit, IsIdleSeamAncilla, Windows.start, Windows.stop, col,
      Qubit.role, Qubit.transpose, false_and, false_or, or_false] at h1 <;>
    first
    | exact absurd (Or.inl ⟨⟨_, _, _, rfl⟩, _, _, rfl⟩) hp'
    | exact absurd (Or.inr ⟨⟨_, _, rfl⟩, _, _, _, rfl⟩) hp'
    | (simp only [IsExtraWire, Qubit.role, Qubit.transpose, lag, ite_true, reduceCtorEq, ite_false]
       exact ⟨_, h1.1, by omega, by omega⟩)

theorem isExtraWire_of_extraRate {n : ℕ} {e : Sym2 (ℤ × ℤ × ℤ)} {op : TimedOp (Qubit m T)}
    (hop : HasOp b n op) (h : extraRate a b W n e op ≠ 0) :
    ∃ q ∈ op.support, IsExtraWire a b W n (q.role a) ∧
      link a (n + 1) (q.role a) = some e := by
  cases op with
  | cnot c t =>
    simp only [extraRate] at h
    split_ifs at h with h1 h2
    · exact ⟨t, by simp [TimedOp.support], (isExtraWire_of_cnot hop).1 h1.1 h1.2.1, h1.2.2⟩
    · exact ⟨c, by simp [TimedOp.support], (isExtraWire_of_cnot hop).2 h2.1 h2.2.1, h2.2.2⟩
    · exact absurd rfl h
  | idle q =>
    simp only [extraRate] at h
    split_ifs at h with h1
    · obtain ⟨rfl, hs, hn, hl⟩ := h1
      refine ⟨q, mem_singleton_self _, ?_, hl⟩
      unfold IsSeamQubit at hs
      unfold IsExtraWire
      rw [ite_eq_left rfl]
      cases hq : q.role a with
      | v i Y =>
        simp only [Windows.start, Windows.stop, col, hq] at hn
        rw [hq] at hs
        exact ⟨_, hs, rfl, hn⟩
      | _ => rw [hq] at hs; exact hs.elim
    · exact absurd rfl h
  | _ => exact absurd rfl h

/-- Coordinates of the ends of a link, for a given basis. -/
local macro "link_coords" "at" hs:(ppSpace colGt ident)+ : tactic =>
  `(tactic| simp only [link_h_eq_some, link_v_eq_some, link_za_eq_some, link_xa_Z_eq_some,
    link_xa_X_eq_some, lag, Nat.reduceSub, Nat.reduceAdd, Sym2.eq_iff, Prod.mk.injEq] at $hs*)

set_option maxHeartbeats 1600000 in
-- Many cases by the kinds of the two qubits and the two bases.
/-- **A link has at most one wire with an additional rate.** -/
theorem IsExtraWire.unique (hW : W.Apart) {n n' : ℕ} {q q' : Qubit m T}
    (h : IsExtraWire a b W n q) (h' : IsExtraWire a b W n' q')
    {e : Sym2 (ℤ × ℤ × ℤ)} (he : link a (n + 1) q = some e) (he' : link a (n' + 1) q' = some e) :
    n = n' ∧ q = q' := by
  induction e with
  | _ u v =>
    obtain ⟨u₁, u₂, u₃⟩ := u
    obtain ⟨v₁, v₂, v₃⟩ := v
    cases a <;> cases b <;> cases q <;> cases q' <;>
      simp only [IsExtraWire, lag, ite_true, ite_false, reduceCtorEq] at h h' <;>
      link_coords at he he' <;>
      simp only [Qubit.h.injEq, Qubit.v.injEq, Qubit.xa.injEq, Qubit.za.injEq, reduceCtorEq,
        Fin.ext_iff, and_false] <;>
      obtain ⟨k, hk, h⟩ := h <;> obtain ⟨k', hk', h'⟩ := h' <;>
      have h1 : k' ≠ k + 1 := (fun h => hW.apart k hk (h ▸ hk')) <;>
      have h2 : k ≠ k' + 1 := (fun h => hW.apart k' hk' (h ▸ hk)) <;>
      have h3 := hW.lt k hk <;>
      rcases eq_or_ne k k' with rfl | h4 <;> omega

/-- The additional rate of a wire, in units of `1/15`. -/
def wireBoost (a b : CheckBasis) : Qubit m T → ℝ
  | .v _ _ => if a = b then 5 else 6
  | _ => 6

theorem extraRate_le {n : ℕ} {e : Sym2 (ℤ × ℤ × ℤ)} {op : TimedOp (Qubit m T)}
    (hop : HasOp b n op) (h : extraRate a b W n e op ≠ 0) :
    ∃ q ∈ op.support, IsExtraWire a b W n (q.role a) ∧
      link a (n + 1) (q.role a) = some e ∧
        extraRate a b W n e op ≤ wireBoost a b (q.role a) := by
  obtain ⟨q, hq, hw, hl⟩ := isExtraWire_of_extraRate hop h
  refine ⟨q, hq, hw, hl, ?_⟩
  cases op with
  | cnot c t =>
    have h6 : extraRate a b W n e (.cnot c t) ≤ 6 := by
      simp only [extraRate]
      split_ifs <;> norm_num
    refine h6.trans (le_of_eq ?_)
    cases hr : q.role a with
    | v i Y =>
      rw [hr] at hw
      by_cases hab : a = b
      · simp only [IsExtraWire, ite_eq_left hab] at hw
        exfalso
        cases c <;> cases t <;> simp only [HasOp, HasCNOT] at hop <;> omega
      · simp only [IsExtraWire, ite_eq_right hab] at hw
    | _ => rfl
  | idle q' =>
    simp only [extraRate] at h ⊢
    split_ifs at h ⊢
    · unfold wireBoost
      split <;> (try split_ifs) <;> norm_num
    · exact absurd rfl h
  | _ => exact absurd rfl h

/-- **The additional rate of a link** is that of its only wire with an additional rate. -/
theorem sum_extraRate_le (hW : W.Apart) {e : Sym2 (ℤ × ℤ × ℤ)} {x : ℝ} (hx0 : 0 ≤ x)
    (hx : ∀ n (q : Qubit m T), IsExtraWire a b W n q → link a (n + 1) q = some e →
      wireBoost a b q ≤ x) :
    ∑ n : Fin (8 * T + 8), ∑ op ∈ (circuit b m T).ops n, extraRate a b W n e op ≤ x := by
  by_cases h : ∃ n : Fin (8 * T + 8), ∃ op ∈ (circuit b m T).ops n,
      extraRate a b W n e op ≠ 0
  · obtain ⟨n, op, hop, hne⟩ := h
    obtain ⟨q, hq, hw, hl, hle⟩ := extraRate_le (mem_ops.1 hop) hne
    have huniq : ∀ n' : Fin (8 * T + 8), ∀ op' ∈ (circuit b m T).ops n',
        extraRate a b W n' e op' ≠ 0 → n' = n ∧ op' = op := by
      intro n' op' hop' hne'
      obtain ⟨q', hq', hw', hl', -⟩ := extraRate_le (mem_ops.1 hop') hne'
      obtain ⟨h1, h2⟩ := hw'.unique hW hw hl' hl
      obtain rfl : n' = n := Fin.ext h1
      have h3 : q' = q := by rw [← Qubit.role_role a q', h2, Qubit.role_role]
      exact ⟨rfl, (mem_ops.1 hop').eq_of_mem_support (mem_ops.1 hop) hq' (h3 ▸ hq)⟩
    rw [sum_eq_single n, sum_eq_single op]
    · exact hle.trans (hx n _ hw hl)
    · intro op' hop' hne'
      by_contra h
      exact hne' (huniq n op' hop' h).2
    · exact fun h => absurd hop h
    · intro n' _ hne'
      refine sum_eq_zero fun op' hop' => ?_
      by_contra h
      exact hne' (huniq n' op' hop' h).1
    · exact fun h => absurd (mem_univ _) h
  · push Not at h
    rw [sum_eq_zero fun n _ => sum_eq_zero fun op hop => h n op hop]
    exact hx0

theorem rebase_rebase {n : ℕ} {op : TimedOp (Qubit m T)} (h : HasOp b n op) :
    rebase b (rebase a op) = op := by
  cases op with
  | prep b' q => cases q <;> simp only [HasOp] at h <;> simp only [rebase, h.1]
  | meas b' q => cases q <;> simp only [HasOp] at h <;> simp only [rebase, h.1]
  | _ => rfl

theorem sum_seam_ops {n : ℕ} (g : TimedOp (Qubit m T) → ℝ) :
    ∑ op ∈ (seamCircuit b m T W).ops n, g op =
      ∑ op ∈ (circuit b m T).ops n, (convert b W n op).elim 0 g := by
  classical
  refine (sum_biUnion fun op hop op' hop' hne => ?_).trans (sum_congr rfl fun op _ => ?_)
  · refine disjoint_left.2 fun x hx hx' => hne ?_
    rw [Option.mem_toFinset, Option.mem_def] at hx hx'
    obtain ⟨q, hq⟩ : x.support.Nonempty := by cases x <;> simp [TimedOp.support]
    exact (mem_ops.1 hop).eq_of_mem_support (mem_ops.1 hop') (support_convert hx hq)
      (support_convert hx' hq)
  · cases convert b W n op <;> simp

/-- **The rate of a link** in the circuit with separate rounds, merge, and separate rounds: at most
the rate in the memory experiment of the basis `a`, plus the additional rate of one wire. -/
theorem linkRate_seamLab_le (hW : W.Apart) {p : ℝ} (hp : 0 ≤ p) {e : Sym2 (ℤ × ℤ × ℤ)} {x : ℝ}
    (hx0 : 0 ≤ x) (hx : ∀ n (q : Qubit m T), IsExtraWire a b W n q →
      link a (n + 1) q = some e → wireBoost a b q ≤ x) :
    linkRate (seamLab b m T W a) ((seamCircuit b m T W).faultRate (strength p p)) e ≤
      rate a m T p p e + x * p / 15 := by
  have hs : strength p p = fun _ => p := funext fun n => by unfold strength; split_ifs <;> rfl
  have h1 := linkRate_eq_sum_opRate (a := a) (seamCircuit b m T W) p e
  have h2 := linkRate_eq_sum_opRate (a := a) (circuit a m T) p e
  have h3 : rate a m T p p e = ∑ n : Fin (8 * T + 8), ∑ op ∈ (circuit b m T).ops n,
      p * opRate a n e (rebase a op) := by
    unfold rate
    rw [hs]
    refine Eq.trans h2 (sum_congr rfl fun n _ => ?_)
    refine (sum_bij' (fun op _ => rebase a op) (fun op _ => rebase b op) ?_ ?_ ?_ ?_ ?_).symm
    · exact fun op h => mem_ops.2 ((mem_ops.1 h).rebase a)
    · exact fun op h => mem_ops.2 ((mem_ops.1 h).rebase b)
    · exact fun op h => rebase_rebase (mem_ops.1 h)
    · exact fun op h => rebase_rebase (mem_ops.1 h)
    · exact fun _ _ => rfl
  rw [h3, hs]
  refine (le_of_eq h1).trans ?_
  have h4 := mul_le_mul_of_nonneg_left (sum_extraRate_le (m := m) (T := T) hW hx0 hx)
    (div_nonneg hp (by norm_num : (0 : ℝ) ≤ 15))
  refine le_trans ?_ (add_le_add_right (h4.trans_eq (by ring)) _)
  rw [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun n _ => ?_
  rw [sum_seam_ops, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun op hop => ?_
  have h5 := mul_le_mul_of_nonneg_left (opRate_convert_le (a := a) (W := W)
    e (mem_ops.1 hop)) hp
  have h6 : ((convert b W n op).elim 0 fun op => p * opRate a n e op) =
      p * (convert b W n op).elim 0 (opRate a n e) := by
    cases convert b W n op <;> simp
  rw [h6]
  refine h5.trans_eq ?_
  ring

end FowlerCircuit.Strip
