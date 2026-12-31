/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.MalignantCounts
import FTQCLean.FT.Threshold.LevelReduction

/-!
# Level reduction for an extended rectangle with post-selected ancillas

An exRec whose ancillas are verified and discarded on rejection (Gottesman, Section 14.5.2;
Aliferis, Gottesman and Preskill, arXiv:quant-ph/0504218, §§5 and 8.3) is not one of the circuits
of `FTQCLean.FT.Threshold.LevelReduction`: each ancilla is prepared by up to `N` attempts, the
first accepted one is used, and the last one is used if none is accepted. This file proves the
level reduction of such an exRec, the one-exRec case of AGP's Theorem 2 extended to rejected
ancillas, under adversarial local stochastic noise.

## The model

An `PostSelect.ExRec` is the exRec *with one attempt per ancilla*, as a function of the faults
`ψ : Fin n → F` at its `n` locations: the ancilla of each location (`slot`, `none` outside the
ancillas), the acceptance `acc a ψ` of each ancilla, which depends only on the faults at its own
locations and holds without faults, and the outcome `out u ψ` on the input `u`, ideal without
faults. The exRec with `N` attempts (`PostSelect.ExRec.toNoisy`) has the locations
`PostSelect.ExRec.Site`: every location of an ancilla in each attempt, the other locations once.
A realization confined to a fault path `Φ` is an input and faults vanishing outside `Φ`; its
outcome is that of the exRec with the used attempts (`PostSelect.ExRec.used`). It simulates one
location (`PostSelect.ExRec.logical`) whose faulty realizations have arbitrary outcomes.

## The argument

If the outcome is not ideal, either every ancilla has an accepted attempt, the exRec with the
first accepted attempts is accepted and incorrect, so its faults contain a member of a witness
family `M` of the exRec with one attempt per ancilla, and every earlier attempt was rejected and
so has a fault; or some ancilla has all its attempts rejected, each with a fault
(`PostSelect.ExRec.bad_of_out_ne`). The probability of these events is at most
`P ∏_a ∑_{i < N} (C q)^i + ∑_a (C q)^N` for rates at most `q`, ancillas of at most `C`
locations and `∑_{S ∈ M} q^{|S|} ≤ P` (`PostSelect.ExRec.sum_bad_le`), and at most
`P / (1 - C q)^k + k (C q)^N` with `k` ancillas. The factor `(1 - C q)⁻ᵏ` is the one AGP obtain
from Bayes' rule by conditioning on acceptance (§8.3); here it comes from the earlier rejected
attempts and needs no conditioning, so it holds for adversarial noise. The term `k (C q)^N` is
the case where all attempts of an ancilla are rejected, which conditioning does not see.

## Main definitions

* `PostSelect.ExRec`: an exRec with one attempt per post-selected ancilla.
* `PostSelect.ExRec.Site`, `PostSelect.ExRec.used`, `PostSelect.ExRec.toNoisy`: the exRec with
  `N` attempts per ancilla.
* `PostSelect.ExRec.logical`: the simulated location.
* `PostSelect.ExRec.Bad`: the fault paths with a witness of failure.

## Main statements

* `PostSelect.ExRec.bad_of_out_ne`: a realization with a non-ideal outcome has a bad fault path.
* `PostSelect.ExRec.sum_bad_le`: the probability of a bad fault path.
* `PostSelect.attempts_le_div`: the geometric sums summed.
* `PostSelect.ExRec.levelReduces`, `PostSelect.ExRec.levelReduces_div`: level reduction.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 14.5.2 (eq. (14.33)), Lemma 14.5, Theorem 14.6; P. Aliferis,
D. Gottesman and J. Preskill, *Quantum accuracy threshold for concatenated distance-3 codes*,
arXiv:quant-ph/0504218, §5 (Theorem 2) and §8.3.
-/

open Finset

namespace PostSelect

/-- The point mass at `o`. -/
def dirac {Out : Type*} [DecidableEq Out] (o x : Out) : ℝ :=
  if x = o then 1 else 0

/-- The point mass is a probability distribution. -/
theorem isProbDist_dirac {Out : Type*} [Fintype Out] [DecidableEq Out] (o : Out) :
    IsProbDist (dirac o) where
  nonneg x := by unfold dirac; split_ifs <;> norm_num
  sum_eq_one := by simp [dirac]

/-- A sum over the members of a filter is at most the sums over the filters of two families of
predicates, if every member satisfies one of them. -/
theorem sum_filter_le_sum_add_sum {β ι κ : Type*} [Fintype ι] [Fintype κ] {s : Finset β}
    {w : β → ℝ} (hw : ∀ b, 0 ≤ w b) (P : β → Prop) (Q : ι → β → Prop) (R : κ → β → Prop)
    [DecidablePred P] [∀ i, DecidablePred (Q i)] [∀ k, DecidablePred (R k)]
    (h : ∀ b, P b → (∃ i, Q i b) ∨ ∃ k, R k b) :
    ∑ b ∈ s with P b, w b ≤ ∑ i, ∑ b ∈ s with Q i b, w b + ∑ k, ∑ b ∈ s with R k b, w b := by
  simp_rw [sum_filter]
  rw [sum_comm (s := (univ : Finset ι)), sum_comm (s := (univ : Finset κ)), ← sum_add_distrib]
  refine sum_le_sum fun b _ => ?_
  have h1 : 0 ≤ ∑ i, if Q i b then w b else 0 := sum_nonneg fun _ _ => ite_nonneg' (hw b)
  have h2 : 0 ≤ ∑ k, if R k b then w b else 0 := sum_nonneg fun _ _ => ite_nonneg' (hw b)
  split_ifs with hb
  · rcases h b hb with ⟨i, hi⟩ | ⟨k, hk⟩
    · calc w b = if Q i b then w b else 0 := (ite_eq_left hi).symm
        _ ≤ ∑ i, if Q i b then w b else 0 :=
          single_le_sum (f := fun i => if Q i b then w b else 0)
            (fun _ _ => ite_nonneg' (hw b)) (mem_univ i)
        _ ≤ _ := le_add_of_nonneg_right h2
    · calc w b = if R k b then w b else 0 := (ite_eq_left hk).symm
        _ ≤ ∑ k, if R k b then w b else 0 :=
          single_le_sum (f := fun k => if R k b then w b else 0)
            (fun _ _ => ite_nonneg' (hw b)) (mem_univ k)
        _ ≤ _ := le_add_of_nonneg_left h1
  · exact add_nonneg h1 h2

/-- The geometric sums summed (Gottesman, eq. (14.33)): for `0 ≤ C q < 1`,
`P ∏_a ∑_{i < N} (C q)^i + ∑_a (C q)^N ≤ P / (1 - C q)^k + k (C q)^N` with `k` ancillas. -/
theorem attempts_le_div {α : Type*} [Fintype α] {N : ℕ} {P x : ℝ} (hP0 : 0 ≤ P) (hx0 : 0 ≤ x)
    (hx : x < 1) :
    P * ∏ _a : α, ∑ i ∈ range N, x ^ i + ∑ _a : α, x ^ N ≤
      P / (1 - x) ^ Fintype.card α + Fintype.card α * x ^ N := by
  refine add_le_add ?_ (by rw [sum_const, card_univ, nsmul_eq_mul])
  rw [div_eq_mul_one_div, one_div, ← inv_pow, ← card_univ, ← prod_const]
  refine mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun a _ => sum_nonneg fun i _ =>
    pow_nonneg hx0 i) fun a _ => ?_) hP0
  rw [← one_div]
  simpa using geom_sum_Ico_le_of_lt_one (m := 0) (n := N) hx0 hx

/-- **An extended rectangle with one attempt per post-selected ancilla** (Gottesman,
Section 14.5.2; AGP §8.3), as a function of the faults `ψ : Fin n → F` at its locations: the
ancilla `slot l` whose preparation and verification contain the location `l`, the acceptance of
each ancilla, and the outcome on each input `u`. Acceptance of an ancilla depends only on the
faults at its own locations and holds without faults, and without faults the outcome is ideal
whatever the input. -/
structure ExRec (n : ℕ) (α U F Out : Type*) [Zero F] where
  /-- The ancilla whose preparation and verification contain a location, if any. -/
  slot : Fin n → Option α
  /-- The ancilla `a` is accepted under the faults `ψ`. -/
  acc : α → (Fin n → F) → Prop
  /-- The outcome for the input `u` and the faults `ψ`. -/
  out : U → (Fin n → F) → Out
  /-- The outcome without faults. -/
  ideal : Out
  /-- Acceptance of an ancilla depends only on the faults at its own locations. -/
  acc_congr : ∀ a ψ ψ', (∀ l, slot l = some a → ψ l = ψ' l) → (acc a ψ ↔ acc a ψ')
  /-- An ancilla without faults is accepted. -/
  acc_zero : ∀ a, acc a 0
  /-- Without faults the outcome is ideal, whatever the input. -/
  out_zero : ∀ u, out u 0 = ideal

namespace ExRec

variable {n N : ℕ} {α U F Out : Type*} [Zero F] (E : ExRec n α U F Out)

/-- **The locations of the exRec with `N` attempts per ancilla**: the location `l` of the exRec
with one attempt per ancilla, in the attempt `i`; a location outside the ancillas has the attempt
`0` only. -/
abbrev Site (N : ℕ) : Type :=
  {x : Fin n × Fin N // (E.slot x.1).isSome ∨ x.2.val = 0}

section Attempts

variable [DecidableEq α]

/-- The locations of the attempt `i` of the ancilla `a`. -/
def att (a : α) (i : ℕ) : Finset (E.Site N) :=
  univ.filter fun x => E.slot x.val.1 = some a ∧ x.val.2.val = i

/-- Distinct attempts of ancillas have disjoint locations. -/
theorem disjoint_att {a a' : α} {i i' : ℕ} (h : (a, i) ≠ (a', i')) :
    Disjoint (E.att a i : Finset (E.Site N)) (E.att a' i') := by
  refine disjoint_filter.mpr fun x _ hx hx' => h ?_
  rw [hx.1] at hx'
  rw [Option.some_inj.mp hx'.1, ← hx.2, ← hx'.2]

/-- An attempt of an ancilla has at most as many locations as the ancilla in the exRec with
one attempt per ancilla. -/
theorem card_att_le (a : α) (i : ℕ) :
    #(E.att a i : Finset (E.Site N)) ≤ #(univ.filter fun l => E.slot l = some a) := by
  refine card_le_card_of_injOn (fun x => x.val.1) (fun x hx => ?_) fun x hx y hy hxy => ?_
  · exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2.1⟩
  · have hx' := (mem_filter.mp hx).2.2
    have hy' := (mem_filter.mp hy).2.2
    exact Subtype.ext (Prod.ext hxy (Fin.ext (hx'.trans hy'.symm)))

end Attempts

variable [NeZero N]

/-- The location `l` in the attempts `j`: its own attempt `j a` if it belongs to the ancilla
`a`, the attempt `0` otherwise. -/
def emb (j : α → Fin N) (l : Fin n) : E.Site N :=
  ⟨(l, (E.slot l).elim 0 j), by cases E.slot l <;> simp⟩

/-- Distinct locations in the attempts `j` are distinct sites. -/
theorem emb_injective (j : α → Fin N) : Function.Injective (E.emb j) := fun _ _ h =>
  congrArg (fun x : E.Site N => x.val.1) h

/-- `emb` as an embedding. -/
def embEmb (j : α → Fin N) : Fin n ↪ E.Site N :=
  ⟨E.emb j, E.emb_injective j⟩

/-- The site of a location of the ancilla `a` depends only on the attempt `j a`. -/
theorem emb_eq_of_slot {j j' : α → Fin N} {l : Fin n} {a : α} (hl : E.slot l = some a)
    (h : j a = j' a) : E.emb j l = E.emb j' l :=
  Subtype.ext (Prod.ext rfl (by simp [emb, hl, h]))

/-- The faults of the exRec with one attempt per ancilla, the attempts `j`. -/
def pull (φ : E.Site N → F) (j : α → Fin N) : Fin n → F :=
  fun l => φ (E.emb j l)

/-- The attempt `i` of the ancilla `a` is accepted under the faults `φ`. -/
def Accepted (φ : E.Site N → F) (a : α) (i : Fin N) : Prop :=
  E.acc a (E.pull φ fun _ => i)

/-- In the exRec with the attempts `j`, the ancilla `a` is accepted exactly when its attempt
`j a` is. -/
theorem acc_pull_iff (φ : E.Site N → F) (j : α → Fin N) (a : α) :
    E.acc a (E.pull φ j) ↔ E.Accepted φ a (j a) :=
  E.acc_congr a _ _ fun _ hl => congrArg φ (E.emb_eq_of_slot hl rfl)

open Classical in
/-- **The attempt used for the ancilla `a`**: the first accepted one, the last one if none is
accepted (Gottesman, Section 14.5.2). -/
noncomputable def used (φ : E.Site N → F) (a : α) : Fin N :=
  if h : ∃ i, E.Accepted φ a i then
    (univ.filter (E.Accepted φ a)).min' (by
      obtain ⟨i, hi⟩ := h
      exact ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩)
  else ⟨N - 1, Nat.sub_lt (NeZero.pos N) Nat.one_pos⟩

/-- If an ancilla has an accepted attempt, the used attempt is accepted. -/
theorem accepted_used {φ : E.Site N → F} {a : α} (h : ∃ i, E.Accepted φ a i) :
    E.Accepted φ a (E.used φ a) := by
  classical
  unfold used
  rw [dite_eq_left h]
  exact (mem_filter.mp (min'_mem _ _)).2

/-- The attempts of an ancilla before the used one are rejected. -/
theorem not_accepted_of_lt_used {φ : E.Site N → F} {a : α} (h : ∃ i, E.Accepted φ a i)
    {i : Fin N} (hi : i < E.used φ a) : ¬ E.Accepted φ a i := by
  classical
  intro hacc
  unfold used at hi
  rw [dite_eq_left h] at hi
  exact not_le.mpr hi (min'_le _ _ (mem_filter.mpr ⟨mem_univ _, hacc⟩))

section Noisy

variable [Fintype Out] [DecidableEq Out]

/-- **The exRec with `N` attempts per ancilla** as a noisy circuit: a realization confined to
`Φ` is an input and faults vanishing outside `Φ`, and its outcome is that of the exRec with the
used attempts. -/
noncomputable def toNoisy (N : ℕ) [NeZero N] : NoisyCircuit (E.Site N) Out where
  Real Φ := {r : U × (E.Site N → F) // ∀ x ∉ Φ, r.2 x = 0}
  out r := dirac (E.out r.val.1 (E.pull r.val.2 (E.used r.val.2)))
  ideal := dirac E.ideal
  isProbDist_out _ := isProbDist_dirac _
  isProbDist_ideal := isProbDist_dirac _
  out_empty r := by
    have h : r.val.2 = 0 := funext fun x => r.property x (notMem_empty x)
    rw [h]
    exact congrArg dirac (E.out_zero _)

/-- **The simulated location**: one location whose realizations without fault have the ideal
outcome and whose faulty realizations have any outcome. -/
def logical (o : Out) : NoisyCircuit Unit Out where
  Real Φ := {e : Out // Φ = ∅ → e = o}
  out e := dirac e.val
  ideal := dirac o
  isProbDist_out _ := isProbDist_dirac _
  isProbDist_ideal := isProbDist_dirac _
  out_empty e := by rw [e.property rfl]

end Noisy

variable [DecidableEq α]

/-- A location of the ancilla `a` in the attempt `i` is a site of that attempt. -/
theorem emb_mem_att {a : α} {l : Fin n} (hl : E.slot l = some a) (i : Fin N) :
    E.emb (fun _ => i) l ∈ E.att a i :=
  mem_filter.mpr ⟨mem_univ _, hl, by simp [emb, hl]⟩

/-- A rejected attempt has a fault. -/
theorem exists_mem_att_of_not_accepted {φ : E.Site N → F} {a : α} {i : Fin N}
    (h : ¬ E.Accepted φ a i) : ∃ x ∈ E.att a i, φ x ≠ 0 := by
  by_contra hall
  push Not at hall
  refine h ((E.acc_congr a _ _ fun l hl => ?_).mpr (E.acc_zero a))
  exact hall _ (E.emb_mem_att hl i)

/-- **A bad fault path** for the witness family `M` of the exRec with one attempt per ancilla:
for some attempts `j`, a member of `M` placed in the attempts `j` and a fault in every earlier
attempt; or a fault in every attempt of some ancilla. -/
def Bad (M : Finset (Finset (Fin n))) (Φ : Finset (E.Site N)) : Prop :=
  (∃ j : α → Fin N, (∃ S ∈ M.image (map (E.embEmb j)), S ⊆ Φ) ∧
      ∀ a, ∀ i < (j a : ℕ), ¬ Disjoint Φ (E.att a i)) ∨
    ∃ a, ∀ i < N, ¬ Disjoint Φ (E.att a i)

/-- **Lemma 14.5 for an exRec with post-selected ancillas**: if every accepted and incorrect
exRec with one attempt per ancilla has faults at all locations of a member of `M`, a realization
of the exRec with `N` attempts whose outcome is not ideal has a bad fault path. -/
theorem bad_of_out_ne {M : Finset (Finset (Fin n))}
    (hwit : ∀ u ψ, (∀ a, E.acc a ψ) → E.out u ψ ≠ E.ideal → ∃ S ∈ M, ∀ l ∈ S, ψ l ≠ 0)
    {Φ : Finset (E.Site N)} {φ : E.Site N → F} (hφ : ∀ x ∉ Φ, φ x = 0) (u : U)
    (h : E.out u (E.pull φ (E.used φ)) ≠ E.ideal) : E.Bad M Φ := by
  have hmem : ∀ x, φ x ≠ 0 → x ∈ Φ := fun x hx => by
    by_contra h'
    exact hx (hφ x h')
  by_cases hall : ∀ a, ∃ i, E.Accepted φ a i
  · left
    refine ⟨E.used φ, ?_, fun a i hi => ?_⟩
    · obtain ⟨S, hS, hSψ⟩ := hwit u _
        (fun a => (E.acc_pull_iff φ _ a).mpr (E.accepted_used (hall a))) h
      refine ⟨S.map (E.embEmb (E.used φ)), mem_image_of_mem _ hS, fun x hx => ?_⟩
      obtain ⟨l, hl, rfl⟩ := mem_map.mp hx
      exact hmem _ (hSψ l hl)
    · have hlt : i < N := lt_trans hi (E.used φ a).isLt
      obtain ⟨x, hx, hφx⟩ := E.exists_mem_att_of_not_accepted
        (E.not_accepted_of_lt_used (hall a) (i := ⟨i, hlt⟩) hi)
      exact not_disjoint_iff.mpr ⟨x, hmem x hφx, hx⟩
  · right
    push Not at hall
    obtain ⟨a, ha⟩ := hall
    refine ⟨a, fun i hi => ?_⟩
    obtain ⟨x, hx, hφx⟩ := E.exists_mem_att_of_not_accepted (ha ⟨i, hi⟩)
    exact not_disjoint_iff.mpr ⟨x, hmem x hφx, hx⟩

section Noisy

variable [Fintype Out] [DecidableEq Out]

/-- A realization confined to a fault path without a witness of failure has the ideal
outcome. -/
theorem out_eq_ideal_of_not_bad {M : Finset (Finset (Fin n))}
    (hwit : ∀ u ψ, (∀ a, E.acc a ψ) → E.out u ψ ≠ E.ideal → ∃ S ∈ M, ∀ l ∈ S, ψ l ≠ 0)
    {Φ : Finset (E.Site N)} (r : (E.toNoisy N : NoisyCircuit (E.Site N) Out).Real Φ)
    (h : ¬ E.Bad M Φ) : E.out r.val.1 (E.pull r.val.2 (E.used r.val.2)) = E.ideal :=
  by_contra fun hne => h (E.bad_of_out_ne hwit r.property r.val.1 hne)

end Noisy

variable [Fintype α]

open Classical in
/-- **The probability of a bad fault path** (Gottesman, eq. (14.33), with the term for all
attempts rejected; AGP §8.3): for local stochastic noise of rates at most `q`, ancillas of at most
`C` locations and a witness family with `∑_{S ∈ M} q^{|S|} ≤ P`, it is at most
`P ∏_a ∑_{i < N} (C q)^i + ∑_a (C q)^N`. -/
theorem sum_bad_le {w : Finset (E.Site N) → ℝ} {p : E.Site N → ℝ} (hw : IsLocalStochastic w p)
    (M : Finset (Finset (Fin n))) {q : ℝ} (hq0 : 0 ≤ q) (hq : ∀ x, p x ≤ q) {P : ℝ}
    (hP : ∑ S ∈ M, q ^ #S ≤ P) {C : ℕ}
    (hC : ∀ a, #(univ.filter fun l => E.slot l = some a) ≤ C) :
    ∑ Φ with E.Bad M Φ, w Φ ≤ P * ∏ _a : α, ∑ i ∈ range N, ((C : ℝ) * q) ^ i +
      ∑ _a : α, ((C : ℝ) * q) ^ N := by
  classical
  have hp0 := hw.rate_nonneg
  have hdisj : ∀ a i a' i', i < N → i' < N → (a, i) ≠ (a', i') →
      Disjoint (E.att a i : Finset (E.Site N)) (E.att a' i') := fun _ _ _ _ _ _ h =>
        E.disjoint_att h
  have hQ : ∀ (a : α), ∀ i < N, ∑ x ∈ (E.att a i : Finset (E.Site N)), p x ≤ (C : ℝ) * q :=
    fun a i _ =>
    calc ∑ x ∈ E.att a i, p x ≤ ∑ _x ∈ E.att a i, q := sum_le_sum fun x _ => hq x
      _ = #(E.att a i) * q := by rw [sum_const, nsmul_eq_mul]
      _ ≤ C * q := mul_le_mul_of_nonneg_right
        (by exact_mod_cast (E.card_att_le a i).trans (hC a)) hq0
  have h1 : ∀ j : α → Fin N, ∑ Φ with ((∃ S ∈ M.image (map (E.embEmb j)), S ⊆ Φ) ∧
      ∀ a, ∀ i < (j a : ℕ), ¬ Disjoint Φ (E.att a i)), w Φ ≤
        P * ∏ a, ((C : ℝ) * q) ^ (j a : ℕ) := fun j => by
    refine sum_malignant_le hw hdisj (j := fun a => (j a : ℕ)) (fun a => (j a).isLt) ?_ ?_ hQ
    · intro S hS a i hi
      obtain ⟨S₀, -, rfl⟩ := mem_image.mp hS
      refine disjoint_left.mpr fun x hx hxa => ?_
      obtain ⟨l, -, rfl⟩ := mem_map.mp hx
      obtain ⟨-, hl, hi'⟩ := mem_filter.mp hxa
      change E.slot l = some a at hl
      change ((E.slot l).elim 0 j : Fin N).val = i at hi'
      rw [hl, Option.elim_some] at hi'
      omega
    · refine (sum_image_le_of_nonneg fun S _ => prod_nonneg fun x _ => hp0 x).trans
        ((sum_le_sum fun S _ => ?_).trans hP)
      rw [prod_map]
      calc ∏ l ∈ S, p (E.embEmb j l) ≤ ∏ _l ∈ S, q :=
            prod_le_prod₀ (fun l _ => hp0 _) fun l _ => hq _
        _ = q ^ #S := prod_const q
  have h2 : ∀ a : α, ∑ Φ with (∀ i < N, ¬ Disjoint Φ (E.att a i)), w Φ ≤ ((C : ℝ) * q) ^ N :=
    fun a => sum_all_faulty_le hw (fun i i' hi hi' hne => hdisj a i a i' hi hi' fun h => hne
      (Prod.mk.inj h).2) (hQ a)
  have hgeom : ∏ _a : α, ∑ i ∈ range N, ((C : ℝ) * q) ^ i =
      ∑ j : α → Fin N, ∏ a, ((C : ℝ) * q) ^ (j a : ℕ) := by
    rw [← Fintype.prod_sum (fun (_ : α) (i : Fin N) => ((C : ℝ) * q) ^ (i : ℕ))]
    exact prod_congr rfl fun _ _ => (Fin.sum_univ_eq_sum_range _ N).symm
  calc ∑ Φ with E.Bad M Φ, w Φ
      ≤ ∑ j : α → Fin N, ∑ Φ with ((∃ S ∈ M.image (map (E.embEmb j)), S ⊆ Φ) ∧
          ∀ a, ∀ i < (j a : ℕ), ¬ Disjoint Φ (E.att a i)), w Φ +
        ∑ a : α, ∑ Φ with (∀ i < N, ¬ Disjoint Φ (E.att a i)), w Φ :=
          sum_filter_le_sum_add_sum hw.nonneg _ _ _ fun _ h => h
    _ ≤ ∑ j : α → Fin N, P * ∏ a, ((C : ℝ) * q) ^ (j a : ℕ) + ∑ _a : α, ((C : ℝ) * q) ^ N :=
          add_le_add (sum_le_sum fun j _ => h1 j) (sum_le_sum fun a _ => h2 a)
    _ = _ := by rw [hgeom, mul_sum]

variable [Fintype Out] [DecidableEq Out]

/-- **Level reduction for an exRec with post-selected ancillas** (AGP Theorem 2 for one exRec,
extended to rejected ancillas; Gottesman, Theorem 14.6 with eq. (14.33)): adversarial local
stochastic noise of rates at most `q` on the exRec with `N` attempts per ancilla is simulated by
adversarial local stochastic noise of rate at most `P ∏_a ∑_{i < N} (C q)^i + ∑_a (C q)^N` on one
location. -/
theorem levelReduces (I : Type*) [Fintype I] (M : Finset (Finset (Fin n)))
    (hwit : ∀ u ψ, (∀ a, E.acc a ψ) → E.out u ψ ≠ E.ideal → ∃ S ∈ M, ∀ l ∈ S, ψ l ≠ 0)
    {q P : ℝ} (hq0 : 0 ≤ q) (hP : ∑ S ∈ M, q ^ #S ≤ P) {C : ℕ}
    (hC : ∀ a, #(univ.filter fun l => E.slot l = some a) ≤ C) :
    LevelReduces I (E.toNoisy N) (logical E.ideal) q
      (P * ∏ _a : α, ∑ i ∈ range N, ((C : ℝ) * q) ^ i + ∑ _a : α, ((C : ℝ) * q) ^ N) := by
  classical
  intro ν hν
  let path : I → Finset Unit := fun i => if E.Bad M (ν.path i) then univ else ∅
  have hpath : ∀ i, path i = ∅ → ¬ E.Bad M (ν.path i) := fun i h hb => by
    simp only [path, hb, ↓reduceIte] at h
    exact (univ_nonempty (α := Unit)).ne_empty h
  refine ⟨{ w := ν.w
            w_nonneg := ν.w_nonneg
            w_sum := ν.w_sum
            path := path
            real := fun i => ⟨_, fun h => E.out_eq_ideal_of_not_bad hwit (ν.real i) (hpath i h)⟩
            rate := fun _ => P * ∏ _a : α, ∑ i ∈ range N, ((C : ℝ) * q) ^ i +
              ∑ _a : α, ((C : ℝ) * q) ^ N
            sum_superset_le := fun S => ?_ }, rfl, fun _ => le_rfl⟩
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp [ν.w_sum]
  · have hS' : S = univ := eq_univ_of_forall fun u => by
      obtain ⟨v, hv⟩ := hS
      rwa [Subsingleton.elim u v]
    subst hS'
    rw [prod_const, card_univ, Fintype.card_unit, pow_one]
    have hiff : ∀ i, (univ ⊆ path i ↔ E.Bad M (ν.path i)) := fun i => by
      by_cases hb : E.Bad M (ν.path i)
      · simp [path, hb]
      · simp only [path, hb, ↓reduceIte, iff_false, subset_empty]
        exact (univ_nonempty (α := Unit)).ne_empty
    rw [filter_congr fun i _ => hiff i, ← ν.sum_pathWeight (E.Bad M)]
    exact E.sum_bad_le ν.isLocalStochastic_pathWeight M hq0 hν hP hC

/-- Level reduction with the geometric sums summed: the rate after reduction is at most
`P / (1 - C q)^k + k (C q)^N` with `k` ancillas, for `C q < 1`. -/
theorem levelReduces_div (I : Type*) [Fintype I] (M : Finset (Finset (Fin n)))
    (hwit : ∀ u ψ, (∀ a, E.acc a ψ) → E.out u ψ ≠ E.ideal → ∃ S ∈ M, ∀ l ∈ S, ψ l ≠ 0)
    {q P : ℝ} (hq0 : 0 ≤ q) (hP : ∑ S ∈ M, q ^ #S ≤ P) {C : ℕ}
    (hC : ∀ a, #(univ.filter fun l => E.slot l = some a) ≤ C) (hCq : (C : ℝ) * q < 1) :
    LevelReduces I (E.toNoisy N) (logical E.ideal) q
      (P / (1 - C * q) ^ Fintype.card α + Fintype.card α * ((C : ℝ) * q) ^ N) := by
  intro ν hν
  obtain ⟨ν', hout, hrate⟩ := E.levelReduces (N := N) I M hwit hq0 hP hC ν hν
  exact ⟨ν', hout, fun L => (hrate L).trans (attempts_le_div
    ((sum_nonneg fun S _ => pow_nonneg hq0 _).trans hP) (mul_nonneg (Nat.cast_nonneg C) hq0)
    hCq)⟩

end ExRec

end PostSelect
