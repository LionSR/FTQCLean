/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Flag.Correction.RepeatedSyndromes

/-!
# Flag error correction for codes of any distance

Chamberland and Beverland generalize flag error correction to codes of distance `2 t + 1` with
`t`-flag circuits: a circuit for measuring `P` such that `v ≤ t` faults that raise no flag leave
an error `E` with `min (wt E, wt (E P)) ≤ v` (their Definition 6). Their protocol repeats the
flagged syndrome measurement and stops according to counters of flags, syndrome changes and
repetitions; the decoder uses the *flag error sets* `E_m (g_{i_1}, …, g_{i_k})` of errors from
`m` faults in flagged circuits (Definition 9), which must be distinguishable by their syndromes
up to stabilizers (the flag `t`-FTEC condition, Definition 11).

This file formalizes the protocol without the shortcut through syndrome changes (their counter
`n_diff` kept at `0`), which needs no measurement rounds with unflagged circuits:

* **Protocol** (`PauliFrame.flagRepEC`): repeat the round of flagged measurements of all
  generators. Let `m` be the number of flagged measurements so far. Stop after the first round
  `k` such that the last `t + 1 - m` rounds raised no flag and reported the same syndrome `s`,
  and correct by `δ (flags so far) s`.
* **Decoder condition** (`PauliFrame.InFlagErr`): `InFlagErr Hf P k E` says that `E` is a sum of
  errors of the flagged measurements `P` (an error in `Hf j v` for a measurement of generator `j`
  with `v ≥ 1` faults) and of an error of weight at most the number of the other faults, from at
  most `k` faults in all. The decoder must correct every error of `InFlagErr Hf P t` from its
  syndrome; for the canonical decoder `PauliFrame.flagRepDec` this is exactly the flag `t`-FTEC
  condition: errors of `InFlagErr Hf P t` with equal syndromes differ by stabilizers.

With at most `t` faults the protocol stops within `(t + 1)²` rounds, and among the last
`t + 1 - m` rounds there is a fault-free one, which reports the syndrome of the error at that
time; that error is in `InFlagErr Hf P t` (the input error counted as unflagged), and later
faults leave an error of weight at most their number.

## Main statements

* `PauliFrame.exists_frStop`: with at most `t` faults the protocol stops within `(t + 1)²`
  rounds.
* `PauliFrame.frStop_analysis`: the error at a stop.
* `PauliFrame.flagRepEC_isFTEC`: **flag error correction for distance `2 t + 1`** satisfies ECRP
  and ECCP for `t` faults (Gottesman, Definitions 10.17–10.18; Chamberland–Beverland,
  Definition 3).
* `PauliFrame.flagRepDec_isFTEC`: the same with the canonical decoder under the flag `t`-FTEC
  condition.

Source: C. Chamberland and M. E. Beverland, *Flag fault-tolerant error correction with arbitrary
distance codes*, Quantum 2, 53 (2018), arXiv:1708.02246, Definitions 3, 6, 9, 11, Section 3.1.
-/

open Finset

namespace PauliFrame

section TFlag

variable {ι : Type*} [Fintype ι]

/-- **The `t`-flag property** of a measurement gadget for the Pauli operator `M` with flag error
sets `Hf v` (Chamberland–Beverland, Definitions 6 and 9): a fault-free branch changes the data
only by a multiple of `M`, reports the commutation bit of the incoming frame and raises no flag;
a branch with `v ≤ t` faults changes the data by a multiple of `M` and an error `g` with
`wt g ≤ v` when the flag is not raised, and with `g ∈ Hf v` when it is. -/
structure LocationFlagGadget.IsTFlagStep {Φ : Type*} (G : LocationFlagGadget ι Φ) (M : Symp ι F2)
    (Hf : ℕ → Set (Symp ι F2)) (t : ℕ) : Prop where
  clean : ∀ e φ, G.faults φ = 0 →
    (∃ a : F2, G.out e φ = e + a • M) ∧ G.bit e φ = Symp.form e M ∧ G.flag φ = 0
  step : ∀ e φ, G.faults φ ≤ t → ∃ (a : F2) (g : Symp ι F2), G.out e φ = e + a • M + g ∧
    (G.flag φ = 0 → Symp.weight g ≤ G.faults φ) ∧ (G.flag φ ≠ 0 → g ∈ Hf (G.faults φ))

/-- The flag property of `FTQCLean.FT.Flag.Correction.LocationDistanceThree` is the `1`-flag
property. -/
theorem LocationFlagGadget.IsFlagStep.isTFlagStep {Φ : Type*} {G : LocationFlagGadget ι Φ}
    {M : Symp ι F2}
    {H : Set (Symp ι F2)} (h : G.IsFlagStep M H) : G.IsTFlagStep M (fun _ => H) 1 :=
  ⟨h.clean, h.single⟩

/-- **Errors of flagged and unflagged measurements** (Chamberland–Beverland, Definition 9 and
Eq. (5)): `InFlagErr Hf P k E` says that `E` is a sum of an error in `Hf j v` with `v ≥ 1` for
each flagged measurement `j` of the list `P` and of errors of weight at most the number of the
other faults, from at most `k` faults in all. -/
inductive InFlagErr (Hf : ℕ → ℕ → Set (Symp ι F2)) : List ℕ → ℕ → Symp ι F2 → Prop
  | small {k : ℕ} {u : Symp ι F2} : Symp.weight u ≤ k → InFlagErr Hf [] k u
  | flag {P : List ℕ} {k v j : ℕ} {g h : Symp ι F2} :
      InFlagErr Hf P k g → 1 ≤ v → h ∈ Hf j v → InFlagErr Hf (P ++ [j]) (k + v) (g + h)
  | add {P : List ℕ} {k k' : ℕ} {g u : Symp ι F2} :
      InFlagErr Hf P k g → Symp.weight u ≤ k' → InFlagErr Hf P (k + k') (g + u)
  | mono {P : List ℕ} {k k' : ℕ} {g : Symp ι F2} : InFlagErr Hf P k g → k ≤ k' →
      InFlagErr Hf P k' g

namespace InFlagErr

variable {Hf : ℕ → ℕ → Set (Symp ι F2)}

/-- Every flagged measurement needs a fault. -/
theorem length_le {P : List ℕ} {k : ℕ} {g : Symp ι F2} (h : InFlagErr Hf P k g) :
    P.length ≤ k := by
  induction h with
  | small _ => exact Nat.zero_le _
  | flag _ hv _ ih =>
    rw [List.length_append, List.length_singleton]
    omega
  | add _ _ ih => omega
  | mono _ hk ih => omega

/-- Without flagged measurements, the error has weight at most the number of faults. -/
theorem weight_le {P : List ℕ} {k : ℕ} {g : Symp ι F2} (h : InFlagErr Hf P k g) :
    P = [] → Symp.weight g ≤ k := by
  induction h with
  | small hu => exact fun _ => hu
  | flag _ _ _ _ => exact fun hP => absurd hP (by simp)
  | add _ hu ih => exact fun hP => (Symp.weight_add_le _ _).trans (Nat.add_le_add (ih hP) hu)
  | mono _ hk ih => exact fun hP => (ih hP).trans hk

/-- With one flagged measurement, the error is a flagged error plus an error of weight at most
the number of the other faults. -/
theorem of_singleton {P : List ℕ} {k : ℕ} {g : Symp ι F2} (h : InFlagErr Hf P k g) :
    ∀ j, P = [j] → ∃ (v : ℕ) (h u : Symp ι F2), 1 ≤ v ∧ h ∈ Hf j v ∧
      v + Symp.weight u ≤ k ∧ g = h + u := by
  induction h with
  | small _ => exact fun j hP => absurd hP (by simp)
  | @flag P k v j' g h' hg hv hh _ =>
    intro j hP
    obtain ⟨hP0, hj⟩ : P = [] ∧ j' = j := by
      rcases List.append_eq_singleton_iff.1 hP with ⟨h1, h2⟩ | ⟨_, h2⟩
      · exact ⟨h1, List.singleton_inj.1 h2⟩
      · exact absurd h2 (by simp)
    subst hj
    exact ⟨v, h', g, hv, hh, by have := hg.weight_le hP0; omega, add_comm _ _⟩
  | @add P k k' g u₀ _ hu ih =>
    intro j hP
    obtain ⟨v, h', u', hv, hh, hk, rfl⟩ := ih j hP
    refine ⟨v, h', u' + u₀, hv, hh, ?_, by abel⟩
    have := Symp.weight_add_le u' u₀
    omega
  | mono _ hk ih =>
    intro j hP
    obtain ⟨v, h', u', hv, hh, hk', rfl⟩ := ih j hP
    exact ⟨v, h', u', hv, hh, hk'.trans hk, rfl⟩

/-- No error of fewer faults than flagged measurements. -/
theorem nil_of_length_gt {P : List ℕ} {k : ℕ} {g : Symp ι F2} (h : InFlagErr Hf P k g)
    (hk : k < P.length) : False := by
  have := h.length_le
  omega

end InFlagErr

end TFlag

/-! ### A flagged round -/

section Round

variable {ι : Type*} [Fintype ι] {V : Submodule F2 (Symp ι F2)} {Ψ : ℕ → Type*}

/-- The flagged measurements among the first `n` measurements of a round, in order. -/
def roundFlagList (G : (j : ℕ) → LocationFlagGadget ι (Ψ j)) (n : ℕ) (ψ : (j : ℕ) → Ψ j) : List ℕ :=
  (List.range n).filter fun j => (G j).flag (ψ j) ≠ 0

theorem roundFlagList_zero (G : (j : ℕ) → LocationFlagGadget ι (Ψ j)) (ψ : (j : ℕ) → Ψ j) :
    roundFlagList G 0 ψ = [] := rfl

theorem roundFlagList_succ (G : (j : ℕ) → LocationFlagGadget ι (Ψ j)) (n : ℕ) (ψ : (j : ℕ) → Ψ j) :
    roundFlagList G (n + 1) ψ =
      roundFlagList G n ψ ++ if (G n).flag (ψ n) ≠ 0 then [n] else [] := by
  unfold roundFlagList
  rw [List.range_succ, List.filter_append]
  by_cases h : (G n).flag (ψ n) = 0 <;> simp [h]

variable {M : ℕ → Symp ι F2} {m t : ℕ} {Hf : ℕ → ℕ → Set (Symp ι F2)}
  {G : (j : ℕ) → LocationFlagGadget ι (Ψ j)}

/-- **The error of a flagged round**: after the first `n` measurements of a round with at most
`t` faults, the data changed by stabilizers and an error that adds the flagged measurements of
the round to any earlier error set, with the faults of the round. -/
theorem flagTraj_err (hMV : ∀ j < m, M j ∈ V) (hG : ∀ j, (G j).IsTFlagStep (M j) (Hf j) t)
    (x : Symp ι F2) (ψ : (j : ℕ) → Ψ j) {P : List ℕ} {k : ℕ} {g₀ : Symp ι F2}
    (h₀ : InFlagErr Hf P k g₀) :
    ∀ n ≤ m, ∑ j ∈ range n, (G j).faults (ψ j) ≤ t → ∃ g, locationFlagTraj G x ψ n + x + g ∈ V ∧
      InFlagErr Hf (P ++ roundFlagList G n ψ) (k + ∑ j ∈ range n, (G j).faults (ψ j))
        (g₀ + g) := by
  intro n
  induction n with
  | zero =>
    intro _ _
    refine ⟨0, ?_, ?_⟩
    · rw [show locationFlagTraj G x ψ 0 = x from rfl, ZModModule.add_self, add_zero]
      exact V.zero_mem
    · simpa [roundFlagList_zero] using h₀
  | succ n ih =>
    intro hn hs
    rw [Finset.sum_range_succ] at hs ⊢
    obtain ⟨g, hgV, hgE⟩ := ih (by omega) (by omega)
    obtain ⟨a, h, hout, h0, hF⟩ := (hG n).step (locationFlagTraj G x ψ n) (ψ n) (by omega)
    refine ⟨g + h, ?_, ?_⟩
    · have : locationFlagTraj G x ψ (n + 1) + x + (g + h) = (locationFlagTraj G x ψ n + x + g) +
        a • M n := by
        change (G n).out _ _ + _ + _ = _
        rw [hout]
        f2_abel
      rw [this]
      exact V.add_mem hgV (V.smul_mem a (hMV n (by omega)))
    · rw [roundFlagList_succ, ← add_assoc g₀, ← add_assoc k]
      by_cases hf : (G n).flag (ψ n) = 0
      · simp only [hf, ne_eq, not_true_eq_false, ↓reduceIte, List.append_nil]
        exact hgE.add (h0 hf)
      · have hv1 : 1 ≤ (G n).faults (ψ n) := by
          by_contra hc
          exact hf ((hG n).clean (locationFlagTraj G x ψ n) (ψ n) (by omega)).2.2
        simp only [hf, ne_eq, not_false_eq_true, ↓reduceIte, ← List.append_assoc]
        exact hgE.flag hv1 (hF hf)

/-- **A fault-free flagged round** reports the syndrome of its input, changes it only by
stabilizers and raises no flag. -/
theorem flagRound_clean' (hV : V ≤ Symp.dual V) (hMV : ∀ j < m, M j ∈ V)
    (hG : ∀ j, (G j).IsTFlagStep (M j) (Hf j) t) (x : Symp ι F2) (ψ : (j : ℕ) → Ψ j)
    (h0 : flagFaults G m ψ = 0) :
    flagBits G m x ψ = syn (fun j : Fin m => M j) x ∧ locationFlagTraj G x ψ m + x ∈ V ∧
      roundFlagList G m ψ = [] := by
  have hz : ∀ j < m, (G j).faults (ψ j) = 0 := fun j hj =>
    (Finset.sum_eq_zero_iff.1 h0) j (Finset.mem_range.2 hj)
  have hfl : ∀ n ≤ m, roundFlagList G n ψ = [] := fun n hn => by
    unfold roundFlagList
    rw [List.filter_eq_nil_iff]
    intro j hj
    have hjm : j < m := lt_of_lt_of_le (List.mem_range.1 hj) hn
    simp [((hG j).clean x (ψ j) (hz j hjm)).2.2]
  have htr : ∀ n ≤ m, locationFlagTraj G x ψ n + x ∈ V := by
    intro n hn
    have hs : ∑ j ∈ range n, (G j).faults (ψ j) = 0 :=
      Finset.sum_eq_zero fun j hj => hz j (lt_of_lt_of_le (Finset.mem_range.1 hj) hn)
    obtain ⟨g, hgV, hgE⟩ := flagTraj_err hMV hG x ψ (InFlagErr.small (Hf := Hf) (k := 0)
      (u := 0) (by simp)) n hn (by omega)
    rw [hs, hfl n hn, zero_add, zero_add] at hgE
    have hg : g = 0 := Symp.weight_eq_zero.1 (Nat.le_zero.1 (hgE.weight_le rfl))
    rwa [hg, add_zero] at hgV
  refine ⟨?_, htr m le_rfl, hfl m le_rfl⟩
  funext j
  rw [flagBits, ((hG j).clean _ _ (hz j j.isLt)).2.1, syn_apply]
  exact form_eq_of_add_mem (hV (hMV j j.isLt)) (htr j j.isLt.le)

end Round

/-! ### The repetition protocol -/

section Rep

variable {ι : Type*} [Fintype ι] {V : Submodule F2 (Symp ι F2)} {Ψ : ℕ → Type*}

variable (G : (j : ℕ) → LocationFlagGadget ι (Ψ j)) (m : ℕ)

/-- The data frame before round `i` of the repeated flagged rounds with branches `ρ`. -/
def frTraj (e : Symp ι F2) (ρ : ℕ → (j : ℕ) → Ψ j) : ℕ → Symp ι F2
  | 0 => e
  | i + 1 => locationFlagTraj G (frTraj e ρ i) (ρ i) m

/-- The syndrome reported by round `i`. -/
def frSyn (e : Symp ι F2) (ρ : ℕ → (j : ℕ) → Ψ j) (i : ℕ) : Fin m → F2 :=
  flagBits G m (frTraj G m e ρ i) (ρ i)

/-- The flagged measurements of round `i`. -/
def frFlags (ρ : ℕ → (j : ℕ) → Ψ j) (i : ℕ) : List ℕ := roundFlagList G m (ρ i)

/-- The flagged measurements of the rounds `a, …, a + n - 1`, in order. -/
def flagsFrom (ρ : ℕ → (j : ℕ) → Ψ j) (a : ℕ) : ℕ → List ℕ
  | 0 => []
  | n + 1 => flagsFrom ρ a n ++ frFlags G m ρ (a + n)

/-- The length of the stopping window after round `k`: `t + 1` minus the number of flagged
measurements in the rounds `0, …, k`. -/
def frWin (ρ : ℕ → (j : ℕ) → Ψ j) (t k : ℕ) : ℕ := t + 1 - (flagsFrom G m ρ 0 (k + 1)).length

/-- **The stopping rule** after round `k`: the last `frWin` rounds raised no flag and reported
the same syndrome. -/
def FRStop (e : Symp ι F2) (ρ : ℕ → (j : ℕ) → Ψ j) (t k : ℕ) : Prop :=
  frWin G m ρ t k ≤ k + 1 ∧ ∀ i, k + 1 - frWin G m ρ t k ≤ i → i ≤ k →
    frFlags G m ρ i = [] ∧ frSyn G m e ρ i = frSyn G m e ρ k

open Classical in
/-- The round after which the protocol stops, among the first `N`. -/
noncomputable def frStopAt (e : Symp ι F2) (ρ : ℕ → (j : ℕ) → Ψ j) (t N : ℕ) : Option ℕ :=
  if h : ∃ k, k < N ∧ FRStop G m e ρ t k then some (Nat.find h) else none

/-- The data frame after the protocol, before the faults of the correction: the frame after the
stopping round corrected by the decoder for the flagged measurements so far and the syndrome of
the stopping round. -/
noncomputable def flagRepCore (δ : List ℕ → (Fin m → F2) → Symp ι F2) (t N : ℕ)
    (e : Symp ι F2) (ρ : ℕ → (j : ℕ) → Ψ j) : Symp ι F2 :=
  match frStopAt G m e ρ t N with
  | some k => frTraj G m e ρ (k + 1) + δ (flagsFrom G m ρ 0 (k + 1)) (frSyn G m e ρ k)
  | none => frTraj G m e ρ N

/-- The branch of the protocol: the branches of the rounds and the faults of the correction. -/
structure FlagRepRounds (ι : Type*) [Fintype ι] (Ψ : ℕ → Type*) where
  /-- The branch of each round. -/
  rounds : ℕ → (j : ℕ) → Ψ j
  /-- The Pauli faults of the final transversal correction. -/
  corr : Symp ι F2

/-- **Flag error correction for distance `2 t + 1`**: at most `N` rounds of the flagged
measurements `G j` of the `m` generators with the stopping rule `FRStop`, the decoder `δ` with
the flagged measurements and the syndrome, and the final correction faults. -/
noncomputable def flagRepEC (δ : List ℕ → (Fin m → F2) → Symp ι F2) (t N : ℕ) :
    ECGadget ι (FlagRepRounds ι Ψ) where
  out e φ := flagRepCore G m δ t N e φ.rounds + φ.corr
  faults φ := ∑ i ∈ range N, flagFaults G m (φ.rounds i) + Symp.weight φ.corr

variable {G m} {M : ℕ → Symp ι F2} {t : ℕ} {Hf : ℕ → ℕ → Set (Symp ι F2)}

theorem flagsFrom_zero (ρ : ℕ → (j : ℕ) → Ψ j) (a : ℕ) : flagsFrom G m ρ a 0 = [] := rfl

theorem flagsFrom_succ (ρ : ℕ → (j : ℕ) → Ψ j) (a n : ℕ) :
    flagsFrom G m ρ a (n + 1) = flagsFrom G m ρ a n ++ frFlags G m ρ (a + n) := rfl

/-- The flagged measurements are among the `m` generators. -/
theorem flagsFrom_lt (ρ : ℕ → (j : ℕ) → Ψ j) (a : ℕ) : ∀ n, ∀ j ∈ flagsFrom G m ρ a n, j < m
  | 0 => fun _ h => absurd h (by simp [flagsFrom_zero])
  | n + 1 => fun j h => by
    rw [flagsFrom_succ, List.mem_append] at h
    rcases h with h | h
    · exact flagsFrom_lt ρ a n j h
    · exact List.mem_range.1 (List.mem_filter.1 h).1

/-- Rounds without flags add no flagged measurements. -/
theorem flagsFrom_add_of_nil (ρ : ℕ → (j : ℕ) → Ψ j) (a : ℕ) {b : ℕ} :
    ∀ n, (∀ i, b ≤ i → i < b + n → frFlags G m ρ i = []) → a ≤ b →
      flagsFrom G m ρ a (b - a + n) = flagsFrom G m ρ a (b - a)
  | 0, _, _ => rfl
  | n + 1, h, hab => by
    rw [← add_assoc, flagsFrom_succ, flagsFrom_add_of_nil ρ a n
      (fun i hi1 hi2 => h i hi1 (by omega)) hab, h _ (by omega) (by omega), List.append_nil]

/-- **The error over several rounds**: after `n` rounds from round `a` with at most `t` faults,
the data changed by stabilizers and an error that adds the flagged measurements of these rounds
to any earlier error set, with their faults. -/
theorem frTraj_err (hMV : ∀ j < m, M j ∈ V) (hG : ∀ j, (G j).IsTFlagStep (M j) (Hf j) t)
    (e : Symp ι F2) (ρ : ℕ → (j : ℕ) → Ψ j) (a : ℕ) {P : List ℕ} {k : ℕ} {g₀ : Symp ι F2}
    (h₀ : InFlagErr Hf P k g₀) :
    ∀ n, ∑ i ∈ range n, flagFaults G m (ρ (a + i)) ≤ t → ∃ g,
      frTraj G m e ρ (a + n) + frTraj G m e ρ a + g ∈ V ∧
      InFlagErr Hf (P ++ flagsFrom G m ρ a n)
        (k + ∑ i ∈ range n, flagFaults G m (ρ (a + i))) (g₀ + g)
  | 0, _ => ⟨0, by rw [Nat.add_zero, ZModModule.add_self, add_zero]; exact V.zero_mem,
      by simpa [flagsFrom_zero] using h₀⟩
  | n + 1, hs => by
    rw [Finset.sum_range_succ] at hs ⊢
    obtain ⟨g, hgV, hgE⟩ := frTraj_err hMV hG e ρ a h₀ n (by omega)
    obtain ⟨g', hg'V, hg'E⟩ := flagTraj_err hMV hG (frTraj G m e ρ (a + n)) (ρ (a + n)) hgE m
      le_rfl (by unfold flagFaults at hs; omega)
    refine ⟨g + g', ?_, ?_⟩
    · have : frTraj G m e ρ (a + (n + 1)) + frTraj G m e ρ a + (g + g') =
          (locationFlagTraj G (frTraj G m e ρ (a + n)) (ρ (a + n)) m + frTraj G m e ρ (a + n) +
              g') +
            (frTraj G m e ρ (a + n) + frTraj G m e ρ a + g) := by
        change locationFlagTraj G (frTraj G m e ρ (a + n)) (ρ (a + n)) m + _ + _ = _
        f2_abel
      rw [this]
      exact V.add_mem hg'V hgV
    · rw [flagsFrom_succ, ← List.append_assoc, ← add_assoc, ← add_assoc g₀]
      exact hg'E

/-- Fault-free rounds report the same syndrome and raise no flag. -/
theorem frTraj_clean (hV : V ≤ Symp.dual V) (hMV : ∀ j < m, M j ∈ V)
    (hG : ∀ j, (G j).IsTFlagStep (M j) (Hf j) t) (e : Symp ι F2) (ρ : ℕ → (j : ℕ) → Ψ j)
    {b : ℕ} : ∀ n, (∀ i, b ≤ i → i ≤ b + n → flagFaults G m (ρ i) = 0) →
      frTraj G m e ρ (b + n) + frTraj G m e ρ b ∈ V
  | 0, _ => by rw [Nat.add_zero, ZModModule.add_self]; exact V.zero_mem
  | n + 1, h => by
    have ih := frTraj_clean hV hMV hG e ρ n fun i hi1 hi2 => h i hi1 (by omega)
    obtain ⟨-, hc, -⟩ := flagRound_clean' hV hMV hG (frTraj G m e ρ (b + n)) (ρ (b + n))
      (h _ (by omega) (by omega))
    have : frTraj G m e ρ (b + (n + 1)) + frTraj G m e ρ b =
        (locationFlagTraj G (frTraj G m e ρ (b + n)) (ρ (b + n)) m + frTraj G m e ρ (b + n)) +
          (frTraj G m e ρ (b + n) + frTraj G m e ρ b) := by
      change locationFlagTraj G (frTraj G m e ρ (b + n)) (ρ (b + n)) m + _ = _
      f2_abel
    rw [this]
    exact V.add_mem hc ih

/-- **The protocol stops** within `(t + 1)²` rounds when the rounds have at most `t` faults: the
last `t + 1` rounds of a fault-free run of `t + 1` rounds raise no flag and report the same
syndrome. -/
theorem exists_frStop (hV : V ≤ Symp.dual V) (hMV : ∀ j < m, M j ∈ V)
    (hG : ∀ j, (G j).IsTFlagStep (M j) (Hf j) t) (e : Symp ι F2) (ρ : ℕ → (j : ℕ) → Ψ j)
    {N : ℕ} (hN : (t + 1) * (t + 1) ≤ N) (hf : ∑ i ∈ range N, flagFaults G m (ρ i) ≤ t) :
    ∃ k, k < N ∧ FRStop G m e ρ t k := by
  obtain ⟨b, hbN, hz⟩ := exists_run_fault_free (fun i => flagFaults G m (ρ i)) hN hf
  have hz' : ∀ i, b ≤ i → i ≤ b + t → flagFaults G m (ρ i) = 0 := fun i hi1 hi2 => by
    have := hz (i - b) (by omega)
    rwa [show b + (i - b) = i by omega] at this
  refine ⟨b + t, hbN, by unfold frWin; omega, fun i hi1 hi2 => ?_⟩
  have hbi : b ≤ i := by unfold frWin at hi1; omega
  have hc := flagRound_clean' hV hMV hG (frTraj G m e ρ i) (ρ i) (hz' i hbi hi2)
  have hck := flagRound_clean' hV hMV hG (frTraj G m e ρ (b + t)) (ρ (b + t))
    (hz' _ (Nat.le_add_right b t) le_rfl)
  refine ⟨hc.2.2, ?_⟩
  unfold frSyn
  rw [hc.1, hck.1]
  refine syn_eq_of_add_mem hV hMV ?_
  have h1 := frTraj_clean hV hMV hG e ρ (b := b) (i - b) fun i' hi1 hi2 => hz' i' hi1 (by omega)
  have h2 := frTraj_clean hV hMV hG e ρ (b := b) t fun i' hi1 hi2 => hz' i' hi1 hi2
  rw [show b + (i - b) = i by omega] at h1
  have : frTraj G m e ρ i + frTraj G m e ρ (b + t) =
      (frTraj G m e ρ i + frTraj G m e ρ b) + (frTraj G m e ρ (b + t) + frTraj G m e ρ b) := by
    f2_abel
  rw [this]
  exact V.add_mem h1 h2

/-- **The error at a stop.** If the protocol may stop after round `k < N` and the rounds have at
most `t` faults, some round `ρ₀ ≤ k` of the stopping window is fault-free: the stopping syndrome is
the syndrome of the frame before round `ρ₀`, which is the input frame changed by stabilizers and
an error that adds the flagged measurements so far to any error set of the input; the later
rounds change the frame by stabilizers and an error of weight at most their faults. -/
theorem frStop_analysis (hV : V ≤ Symp.dual V) (hMV : ∀ j < m, M j ∈ V)
    (hG : ∀ j, (G j).IsTFlagStep (M j) (Hf j) t) (e : Symp ι F2) (ρ : ℕ → (j : ℕ) → Ψ j)
    {k N : ℕ} (hkN : k < N) (hf : ∑ i ∈ range N, flagFaults G m (ρ i) ≤ t)
    (hstop : FRStop G m e ρ t k) {P₀ : List ℕ} {k₀ : ℕ} {g₀ : Symp ι F2}
    (h₀ : InFlagErr Hf P₀ k₀ g₀) :
    ∃ ρ₀ ≤ k, ∃ g u : Symp ι F2,
      frSyn G m e ρ k = syn (fun j : Fin m => M j) (frTraj G m e ρ ρ₀) ∧
      frTraj G m e ρ ρ₀ + e + g ∈ V ∧
      InFlagErr Hf (P₀ ++ flagsFrom G m ρ 0 (k + 1))
        (k₀ + ∑ i ∈ range ρ₀, flagFaults G m (ρ i)) (g₀ + g) ∧
      frTraj G m e ρ (k + 1) + frTraj G m e ρ ρ₀ + u ∈ V ∧
      Symp.weight u + ∑ i ∈ range ρ₀, flagFaults G m (ρ i) ≤
        ∑ i ∈ range (k + 1), flagFaults G m (ρ i) := by
  set f : ℕ → ℕ := fun i => flagFaults G m (ρ i) with hfdef
  obtain ⟨hw, hwin⟩ := hstop
  set w := frWin G m ρ t k with hwdef
  set a := k + 1 - w with hadef
  have hsumle : ∀ n ≤ N, ∑ i ∈ range n, f i ≤ t := fun n hn =>
    le_trans (Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 hn)) hf
  -- the window raises no flag
  have hflags : ∀ n ≤ w, flagsFrom G m ρ 0 (a + n) = flagsFrom G m ρ 0 a := by
    intro n hn
    have := flagsFrom_add_of_nil (G := G) (m := m) ρ 0 (b := a) n
      (fun i hi1 hi2 => (hwin i hi1 (by omega)).1) (Nat.zero_le _)
    simpa using this
  have hL : flagsFrom G m ρ 0 (k + 1) = flagsFrom G m ρ 0 a := by
    rw [← hflags w le_rfl, show a + w = k + 1 by omega]
  -- the flagged measurements before the window need faults
  have hlen : (flagsFrom G m ρ 0 a).length ≤ ∑ i ∈ range a, f i := by
    obtain ⟨g, -, hgE⟩ := frTraj_err hMV hG e ρ 0 (InFlagErr.small (Hf := Hf) (k := 0)
      (u := 0) (by simp)) a (by simpa using hsumle a (by omega))
    simpa using hgE.length_le
  -- a fault-free round in the window
  have hsplit : ∑ i ∈ range a, f i + ∑ j ∈ range w, f (a + j) ≤ t := by
    rw [← Finset.sum_range_add]
    exact hsumle _ (by omega)
  obtain ⟨j, hjw, hj0⟩ : ∃ j < w, f (a + j) = 0 := by
    by_contra hcon
    push Not at hcon
    have h1 : ∑ j ∈ range w, 1 ≤ ∑ j ∈ range w, f (a + j) :=
      Finset.sum_le_sum fun j hj => Nat.one_le_iff_ne_zero.2 (hcon j (Finset.mem_range.1 hj))
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one] at h1
    have : w = t + 1 - (flagsFrom G m ρ 0 a).length := by rw [hwdef, frWin, hL]
    omega
  set ρ₀ := a + j with hρ₀
  refine ⟨ρ₀, by omega, ?_⟩
  -- before round ρ₀
  obtain ⟨g, hgV, hgE⟩ := frTraj_err hMV hG e ρ 0 h₀ ρ₀
    (by simpa using hsumle ρ₀ (by omega))
  simp only [zero_add] at hgV hgE
  have hflρ : flagsFrom G m ρ 0 ρ₀ = flagsFrom G m ρ 0 (k + 1) := by
    rw [hL, hρ₀, hflags j hjw.le]
  rw [hflρ] at hgE
  -- after round ρ₀
  set n := k + 1 - ρ₀ with hn
  have hsplit2 : ∑ i ∈ range ρ₀, f i + ∑ i ∈ range n, f (ρ₀ + i) =
      ∑ i ∈ range (k + 1), f i := by
    rw [← Finset.sum_range_add, show ρ₀ + n = k + 1 by omega]
  obtain ⟨u, huV, huE⟩ := frTraj_err hMV hG e ρ ρ₀ (InFlagErr.small (Hf := Hf) (k := 0)
    (u := 0) (by simp)) n (by
      have h1 := hsumle (k + 1) (by omega)
      rw [← hsplit2] at h1
      exact le_trans (Nat.le_add_left _ _) h1)
  have hnil : flagsFrom G m ρ ρ₀ n = [] := by
    have := flagsFrom_add_of_nil (G := G) (m := m) ρ ρ₀ (b := ρ₀) n
      (fun i hi1 hi2 => (hwin i (by omega) (by omega)).1) le_rfl
    simpa [flagsFrom_zero] using this
  rw [hnil, List.append_nil, zero_add, zero_add] at huE
  rw [show ρ₀ + n = k + 1 by omega] at huV
  have hwu : Symp.weight u ≤ ∑ i ∈ range n, f (ρ₀ + i) := huE.weight_le rfl
  refine ⟨g, u, ?_, hgV, hgE, huV, ?_⟩
  swap
  · rw [show (range ρ₀).sum f = ∑ i ∈ range ρ₀, f i from rfl,
      show (range (k + 1)).sum f = ∑ i ∈ range (k + 1), f i from rfl, ← hsplit2]
    omega
  -- the syndrome
  rw [← (hwin ρ₀ (by omega) (by omega)).2]
  exact (flagRound_clean' hV hMV hG (frTraj G m e ρ ρ₀) (ρ ρ₀) hj0).1

/-- At the first stop. -/
theorem frStopAt_eq_some (hV : V ≤ Symp.dual V) (hMV : ∀ j < m, M j ∈ V)
    (hG : ∀ j, (G j).IsTFlagStep (M j) (Hf j) t) (e : Symp ι F2) (ρ : ℕ → (j : ℕ) → Ψ j)
    {N : ℕ} (hN : (t + 1) * (t + 1) ≤ N) (hf : ∑ i ∈ range N, flagFaults G m (ρ i) ≤ t) :
    ∃ k, k < N ∧ FRStop G m e ρ t k ∧ frStopAt G m e ρ t N = some k := by
  classical
  have hex := exists_frStop hV hMV hG e ρ hN hf
  refine ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2, ?_⟩
  simp only [frStopAt, hex, dite_true]

/-- **Recovery.** With `s ≤ t` faults, the output passes the `s`-filter, whatever the input,
provided the decoder matches every syndrome. -/
theorem flagRepEC_isECRP (hV : V ≤ Symp.dual V) (hMV : ∀ j < m, M j ∈ V)
    (hspan : ∀ x, syn (fun j : Fin m => M j) x = 0 → x ∈ Symp.dual V)
    (hG : ∀ j, (G j).IsTFlagStep (M j) (Hf j) t) {N : ℕ} (hN : (t + 1) * (t + 1) ≤ N)
    {δ : List ℕ → (Fin m → F2) → Symp ι F2}
    (hδm : ∀ P x, syn (fun j : Fin m => M j) (δ P (syn (fun j : Fin m => M j) x)) =
      syn (fun j : Fin m => M j) x) :
    (flagRepEC G m δ t N).IsECRP V t := by
  intro e φ hs
  have hf : ∑ i ∈ range N, flagFaults G m (φ.rounds i) ≤ t := by
    change _ + _ ≤ t at hs
    omega
  obtain ⟨k, hkN, hstop, hk⟩ := frStopAt_eq_some hV hMV hG e φ.rounds hN hf
  obtain ⟨ρ₀, -, g, u, hsyn, -, -, huV, hwu⟩ := frStop_analysis hV hMV hG e φ.rounds hkN hf
    hstop (InFlagErr.small (Hf := Hf) (k := 0) (u := 0) (by simp))
  have hk1 : ∑ i ∈ range (k + 1), flagFaults G m (φ.rounds i) ≤
      ∑ i ∈ range N, flagFaults G m (φ.rounds i) :=
    Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 hkN)
  refine ⟨u + φ.corr, ?_, ?_⟩
  · change _ ≤ _ + _
    have := Symp.weight_add_le u φ.corr
    omega
  · change flagRepCore G m δ t N e φ.rounds + φ.corr + (u + φ.corr) ∈ Symp.dual V
    rw [flagRepCore, hk]
    set y := frTraj G m e φ.rounds ρ₀
    have hD : y + δ (flagsFrom G m φ.rounds 0 (k + 1)) (frSyn G m e φ.rounds k) ∈
        Symp.dual V := hspan _ (by rw [syn_add, hsyn, hδm, ZModModule.add_self])
    set D := δ (flagsFrom G m φ.rounds 0 (k + 1)) (frSyn G m e φ.rounds k)
    have : frTraj G m e φ.rounds (k + 1) + D + φ.corr + (u + φ.corr) =
        (frTraj G m e φ.rounds (k + 1) + y + u) + (y + D) := by f2_abel
    rw [this]
    exact (Symp.dual V).add_mem (hV huV) hD

/-- **Correctness.** With an input `r` errors away from the logical frame `l` and `s` faults,
`r + s ≤ t`, the output decodes to `l`, provided the decoder corrects every error of the flag
error sets with at most `t` faults from its syndrome. -/
theorem flagRepEC_isECCP (hV : V ≤ Symp.dual V) (hMV : ∀ j < m, M j ∈ V)
    (hG : ∀ j, (G j).IsTFlagStep (M j) (Hf j) t) {N : ℕ} (hN : (t + 1) * (t + 1) ≤ N)
    {δ : List ℕ → (Fin m → F2) → Symp ι F2}
    (hδc : ∀ P E, (∀ j ∈ P, j < m) → InFlagErr Hf P t E →
      E + δ P (syn (fun j : Fin m => M j) E) ∈ V) :
    (flagRepEC G m δ t N).IsECCP V t := by
  intro r e l φ hl ⟨u₀, hu₀, he⟩ hrs
  have hf : ∑ i ∈ range N, flagFaults G m (φ.rounds i) ≤ t := by
    change r + (_ + _) ≤ t at hrs
    omega
  obtain ⟨k, hkN, hstop, hk⟩ := frStopAt_eq_some hV hMV hG e φ.rounds hN hf
  obtain ⟨ρ₀, -, g, u, hsyn, hgV, hgE, huV, hwu⟩ := frStop_analysis hV hMV hG e φ.rounds hkN
    hf hstop (InFlagErr.small (Hf := Hf) (k := r) hu₀)
  have hk1 : ∑ i ∈ range (k + 1), flagFaults G m (φ.rounds i) ≤
      ∑ i ∈ range N, flagFaults G m (φ.rounds i) :=
    Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 hkN)
  have hρ1 : ∑ i ∈ range ρ₀, flagFaults G m (φ.rounds i) ≤
      ∑ i ∈ range (k + 1), flagFaults G m (φ.rounds i) := by omega
  have hE : InFlagErr Hf (flagsFrom G m φ.rounds 0 (k + 1)) t (u₀ + g) := by
    rw [List.nil_append] at hgE
    refine hgE.mono ?_
    change r + (_ + _) ≤ t at hrs
    omega
  set y := frTraj G m e φ.rounds ρ₀
  have hsyn' : syn (fun j : Fin m => M j) y = syn (fun j : Fin m => M j) (u₀ + g) := by
    have hy : y = (y + e + g) + (e + u₀ + l) + l + (u₀ + g) := by f2_abel
    rw [hy, syn_add, syn_add, syn_add, syn_eq_zero_of_dual hMV (hV hgV),
      syn_eq_zero_of_dual hMV (hV he), syn_eq_zero_of_dual hMV hl, zero_add, zero_add,
      zero_add]
  have hcorr := hδc _ _ (flagsFrom_lt φ.rounds 0 (k + 1)) hE
  rw [← hsyn', ← hsyn] at hcorr
  refine ⟨u + φ.corr, ?_, ?_⟩
  · have := Symp.weight_add_le u φ.corr
    change r + (_ + _) ≤ t at hrs
    omega
  · change flagRepCore G m δ t N e φ.rounds + φ.corr + (u + φ.corr) + l ∈ V
    rw [flagRepCore, hk]
    set D := δ (flagsFrom G m φ.rounds 0 (k + 1)) (frSyn G m e φ.rounds k)
    have : frTraj G m e φ.rounds (k + 1) + D + φ.corr + (u + φ.corr) + l =
        (frTraj G m e φ.rounds (k + 1) + y + u) + (y + e + g) + (e + u₀ + l) +
          (u₀ + g + D) := by f2_abel
    rw [this]
    exact V.add_mem (V.add_mem (V.add_mem huV hgV) he) hcorr

/-- **Flag error correction for codes of distance `2 t + 1`** (Chamberland–Beverland, Section 3.1,
without the shortcut through syndrome changes): with `t`-flag circuits for generators of the
stabilizer space `V`, `N ≥ (t + 1)²` rounds and a decoder that matches every syndrome and corrects
every error of the flag error sets with at most `t` faults, the protocol satisfies ECRP and ECCP
for `t` faults. -/
theorem flagRepEC_isFTEC (hV : V ≤ Symp.dual V) (hMV : ∀ j < m, M j ∈ V)
    (hspan : ∀ x, syn (fun j : Fin m => M j) x = 0 → x ∈ Symp.dual V)
    (hG : ∀ j, (G j).IsTFlagStep (M j) (Hf j) t) {N : ℕ} (hN : (t + 1) * (t + 1) ≤ N)
    {δ : List ℕ → (Fin m → F2) → Symp ι F2}
    (hδm : ∀ P x, syn (fun j : Fin m => M j) (δ P (syn (fun j : Fin m => M j) x)) =
      syn (fun j : Fin m => M j) x)
    (hδc : ∀ P E, (∀ j ∈ P, j < m) → InFlagErr Hf P t E →
      E + δ P (syn (fun j : Fin m => M j) E) ∈ V) :
    (flagRepEC G m δ t N).IsFTEC V t :=
  ⟨flagRepEC_isECRP hV hMV hspan hG hN hδm, flagRepEC_isECCP hV hMV hG hN hδc⟩

/-! ### The canonical decoder -/

open Classical in
/-- **The canonical flag decoder**: for the flagged measurements `P` and the syndrome `s`, an
error of the flag error set `InFlagErr Hf P t` with syndrome `s` if there is one, else `δ₀ s`
(Chamberland–Beverland, Eq. (5)). -/
noncomputable def flagRepDec (Hf : ℕ → ℕ → Set (Symp ι F2)) (M : ℕ → Symp ι F2) (m t : ℕ)
    (δ₀ : (Fin m → F2) → Symp ι F2) (P : List ℕ) (s : Fin m → F2) :
    Symp ι F2 :=
  if h : ∃ E, InFlagErr Hf P t E ∧ syn (fun j : Fin m => M j) E = s then h.choose else δ₀ s

theorem flagRepDec_syn {δ₀ : (Fin m → F2) → Symp ι F2}
    (hδ₀ : ∀ x, syn (fun j : Fin m => M j) (δ₀ (syn (fun j : Fin m => M j) x)) =
      syn (fun j : Fin m => M j) x) (P : List ℕ) (x : Symp ι F2) :
    syn (fun j : Fin m => M j) (flagRepDec Hf M m t δ₀ P (syn (fun j : Fin m => M j) x)) =
      syn (fun j : Fin m => M j) x := by
  unfold flagRepDec
  split_ifs with h
  · exact h.choose_spec.2
  · exact hδ₀ x

/-- Under the flag `t`-FTEC condition, the canonical decoder corrects the flag error sets. -/
theorem flagRepDec_correct {δ₀ : (Fin m → F2) → Symp ι F2}
    (hdist : ∀ P E E', (∀ j ∈ P, j < m) → InFlagErr Hf P t E → InFlagErr Hf P t E' →
      syn (fun j : Fin m => M j) E = syn (fun j : Fin m => M j) E' → E + E' ∈ V)
    (P : List ℕ) (E : Symp ι F2) (hP : ∀ j ∈ P, j < m) (hE : InFlagErr Hf P t E) :
    E + flagRepDec Hf M m t δ₀ P (syn (fun j : Fin m => M j) E) ∈ V := by
  have h : ∃ E', InFlagErr Hf P t E' ∧
      syn (fun j : Fin m => M j) E' = syn (fun j : Fin m => M j) E := ⟨E, hE, rfl⟩
  unfold flagRepDec
  split_ifs
  exact hdist P E _ hP hE h.choose_spec.1 h.choose_spec.2.symm

/-- **Flag error correction for distance `2 t + 1` with the canonical decoder**: under the flag
`t`-FTEC condition (Chamberland–Beverland, Definition 11, for the flag error sets of all lists of
flagged measurements), the protocol satisfies ECRP and ECCP for `t` faults. -/
theorem flagRepDec_isFTEC (hV : V ≤ Symp.dual V) (hMV : ∀ j < m, M j ∈ V)
    (hspan : ∀ x, syn (fun j : Fin m => M j) x = 0 → x ∈ Symp.dual V)
    (hG : ∀ j, (G j).IsTFlagStep (M j) (Hf j) t) {N : ℕ} (hN : (t + 1) * (t + 1) ≤ N)
    {δ₀ : (Fin m → F2) → Symp ι F2}
    (hδ₀ : ∀ x, syn (fun j : Fin m => M j) (δ₀ (syn (fun j : Fin m => M j) x)) =
      syn (fun j : Fin m => M j) x)
    (hdist : ∀ P E E', (∀ j ∈ P, j < m) → InFlagErr Hf P t E → InFlagErr Hf P t E' →
      syn (fun j : Fin m => M j) E = syn (fun j : Fin m => M j) E' → E + E' ∈ V) :
    (flagRepEC G m (flagRepDec Hf M m t δ₀) t N).IsFTEC V t :=
  flagRepEC_isFTEC hV hMV hspan hG hN (flagRepDec_syn hδ₀) (flagRepDec_correct hdist)

end Rep

end PauliFrame
