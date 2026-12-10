/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CSS
import FTQCLean.ForMathlib.Coding.Hamming

/-!
# Weight bounds from a pruned search over syndromes

A *code* of binary vectors is an additive map `ε : (Fin n → F2) → ℕ` into bit masks, with
exclusive or as addition: typically the syndrome together with some logical parities. To show
that no vector of weight at most `k` has its code in a list `C`, the check `search` runs a
depth-first search over the qubits in order, adding the code of each chosen qubit. Before
qubit `i` is decided, the targets are filtered by a mask `M i` of code bits that no later qubit
changes (for example the checks whose qubits all come before `i`): a target that disagrees with
the running code on these bits can no longer be reached, and a branch with no target left is
pruned.

For geometrically local codes with the qubits ordered along the lattice, the checks close
early and the search visits few nodes: about `4 · 10⁴` for the distance of a `[[49, 1, 9]]`
color code, where listing the codes of all vectors of weight at most four takes `1.5 · 10⁵`
entries.

## Main statements

* `SyndromeSearch.not_reach_of_search`: soundness of the check.
* `SyndromeSearch.code_notMem_of_search`: no vector of weight at most `k` has its code in `C`.
* `SyndromeSearch.xDistGE_of_search`, `SyndromeSearch.xDistGE_of_search_odd`: the `X`-distance
  of a CSS code from a search.
-/

open Finset

namespace SyndromeSearch

/-- The targets that agree with the running code `s` on the bits of the mask `M`. -/
def prune (M s : ℕ) (C : List ℕ) : List ℕ :=
  if M.beq 0 then C else C.filter fun c => ((s ^^^ c) &&& M).beq 0

/-- **The search**: for the qubits listed as pairs (mask `M`, code `col`), with running code
`s` and at most `k` more qubits, no target in `C` is reached. -/
def search : List (ℕ × ℕ) → ℕ → ℕ → List ℕ → Bool
  | [], s, _, C => C.all fun c => !s.beq c
  | (M, col) :: L, s, k, C =>
    (prune M s C).isEmpty || (search L s k (prune M s C) &&
      (k.beq 0 || search L (s ^^^ col) (k - 1) (prune M s C)))

/-- The masks are not changed by the codes of the current and later qubits. -/
def Valid : List (ℕ × ℕ) → Bool
  | [] => true
  | (M, col) :: L => ((M, col) :: L).all (fun p => (p.2 &&& M).beq 0) && Valid L

/-- The codes reached from the running code `s` by choosing at most `k` of the listed qubits. -/
inductive Reach : List (ℕ × ℕ) → ℕ → ℕ → ℕ → Prop
  /-- No qubit left. -/
  | nil (k s : ℕ) : Reach [] k s s
  /-- The first qubit is not chosen. -/
  | skip {L : List (ℕ × ℕ)} {k s c : ℕ} (p : ℕ × ℕ) : Reach L k s c → Reach (p :: L) k s c
  /-- The first qubit is chosen. -/
  | take {L : List (ℕ × ℕ)} {k s c : ℕ} (p : ℕ × ℕ) :
      Reach L k (s ^^^ p.2) c → Reach (p :: L) (k + 1) s c

/-- The codes of the listed qubits leave the bits of a mask `M` unchanged along a path. -/
theorem and_eq_of_reach {M : ℕ} : ∀ {L : List (ℕ × ℕ)} {k s c : ℕ}, Reach L k s c →
    (∀ p ∈ L, p.2 &&& M = 0) → (s ^^^ c) &&& M = 0
  | _, _, s, _, .nil _ _, _ => by rw [Nat.xor_self, Nat.zero_and]
  | _, _, _, _, .skip p h, hL => and_eq_of_reach h fun q hq => hL q (List.mem_cons_of_mem _ hq)
  | _, _, s, c, .take p h, hL => by
    have h1 := and_eq_of_reach h fun q hq => hL q (List.mem_cons_of_mem _ hq)
    have h2 := hL p List.mem_cons_self
    have he : s ^^^ c = ((s ^^^ p.2) ^^^ c) ^^^ p.2 := by
      apply Nat.eq_of_testBit_eq
      intro i
      simp only [Nat.testBit_xor]
      cases s.testBit i <;> cases c.testBit i <;> cases p.2.testBit i <;> rfl
    rw [he, Nat.and_xor_distrib_right, h1, h2]
    rfl

/-- **Soundness of the search**: no target is reached. -/
theorem not_reach_of_search : ∀ {L : List (ℕ × ℕ)} {k s : ℕ} {C : List ℕ},
    search L s k C = true → Valid L = true → ∀ c ∈ C, ¬ Reach L k s c
  | [], k, s, C, hS, _, c, hc, hR => by
    cases hR
    rw [search, List.all_eq_true] at hS
    have := hS _ hc
    simp [Nat.beq_refl] at this
  | (M, col) :: L, k, s, C, hS, hV, c, hc, hR => by
    rw [Valid, Bool.and_eq_true, List.all_eq_true] at hV
    obtain ⟨hV1, hV2⟩ := hV
    have hM : ∀ p ∈ (M, col) :: L, p.2 &&& M = 0 := fun p hp => Nat.eq_of_beq_eq_true (hV1 p hp)
    have hcC : c ∈ prune M s C := by
      rw [prune]
      split_ifs
      · exact hc
      · refine List.mem_filter.2 ⟨hc, ?_⟩
        rw [and_eq_of_reach hR hM]
        rfl
    rw [search, Bool.or_eq_true, Bool.and_eq_true, Bool.or_eq_true] at hS
    rcases hS with hE | ⟨h0, h1⟩
    · rw [List.isEmpty_iff] at hE
      rw [hE] at hcC
      exact List.not_mem_nil hcC
    · cases hR with
      | skip _ h => exact not_reach_of_search h0 hV2 c hcC h
      | take _ h =>
        rcases h1 with h1 | h1
        · exact absurd (Nat.eq_of_beq_eq_true h1) (Nat.succ_ne_zero _)
        · exact not_reach_of_search h1 hV2 c hcC h

/-- The codes of the vectors of weight at most `k` are reached from `s` along the list of the
qubits. -/
theorem reach_code : ∀ {n : ℕ} (g : Fin n → ℕ × ℕ) (ε : (Fin n → F2) → ℕ),
    (∀ u v, ε (u + v) = ε u ^^^ ε v) → (∀ i, ε (Pi.single i 1) = (g i).2) →
    ∀ (u : Fin n → F2) (k s : ℕ), hammingNorm u ≤ k → Reach (List.ofFn g) k s (s ^^^ ε u)
  | 0, g, ε, hε, _, u, k, s, _ => by
    have hε0 : ε 0 = 0 := by
      have h := hε 0 0
      rw [add_zero] at h
      have : ε 0 ^^^ ε 0 = 0 := Nat.xor_self _
      omega
    rw [Subsingleton.elim u 0, hε0, Nat.xor_zero, List.ofFn_zero]
    exact Reach.nil k s
  | n + 1, g, ε, hε, hg, u, k, s, hu => by
    have hε0 : ε 0 = 0 := by
      have h := hε 0 0
      rw [add_zero] at h
      have : ε 0 ^^^ ε 0 = 0 := Nat.xor_self _
      omega
    have hcadd : ∀ u v : Fin n → F2, (Fin.cons 0 (u + v) : Fin (n + 1) → F2) =
        Fin.cons 0 u + Fin.cons 0 v := fun u v => by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp
    have hcsingle : ∀ i : Fin n, (Fin.cons 0 (Pi.single i 1) : Fin (n + 1) → F2) =
        Pi.single i.succ 1 := fun i => by
      funext j
      refine Fin.cases ?_ (fun j => ?_) j
      · simp [(Fin.succ_ne_zero i).symm]
      · simp [Pi.single_apply, Fin.succ_inj]
    set ε' : (Fin n → F2) → ℕ := fun v => ε (Fin.cons 0 v) with hε'
    have hε'a : ∀ u v, ε' (u + v) = ε' u ^^^ ε' v := fun u v => by
      simp only [hε', hcadd, hε]
    have hε'g : ∀ i, ε' (Pi.single i 1) = (g i.succ).2 := fun i => by
      simp only [hε', hcsingle, hg]
    have hsplit : u = Fin.cons (u 0) 0 + Fin.cons 0 (fun i => u i.succ) := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp
    have hu' := hu
    rw [hammingNorm_fin_succ] at hu'
    have hfirst : ε (Fin.cons (u 0) 0) = if u 0 = 0 then 0 else (g 0).2 := by
      rcases F2.eq_zero_or_eq_one (u 0) with h | h
      · have hz : (Fin.cons 0 0 : Fin (n + 1) → F2) = 0 := by
          funext i
          refine Fin.cases ?_ (fun j => ?_) i <;> simp
        rw [h, ite_eq_left rfl, hz, hε0]
      · have hs : (Fin.cons 1 0 : Fin (n + 1) → F2) = Pi.single 0 1 := by
          funext i
          refine Fin.cases ?_ (fun j => ?_) i
          · simp
          · simp [Fin.succ_ne_zero]
        rw [h, ite_eq_right one_ne_zero, hs, hg]
    rw [hsplit, hε, hfirst, List.ofFn_succ]
    have hrest := reach_code (fun i => g i.succ) ε' hε'a hε'g (fun i => u i.succ)
    by_cases h0 : u 0 = 0
    · rw [ite_eq_left h0, Nat.zero_xor]
      exact Reach.skip _ (hrest k s (by rw [ite_eq_left h0] at hu'; omega))
    · rw [ite_eq_right h0] at hu' ⊢
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      refine Reach.take _ ?_
      rw [← Nat.xor_assoc]
      exact hrest k' _ (by omega)

/-- **No vector of weight at most `k` has its code in `C`**, from a search. -/
theorem code_notMem_of_search {n : ℕ} {ε : (Fin n → F2) → ℕ}
    (hε : ∀ u v, ε (u + v) = ε u ^^^ ε v) {L : List (ℕ × ℕ)} {M : Fin n → ℕ}
    (hL : L = List.ofFn fun i => (M i, ε (Pi.single i 1))) {k : ℕ} {C : List ℕ}
    (hV : Valid L = true) (hS : search L 0 k C = true) (u : Fin n → F2)
    (hu : hammingNorm u ≤ k) : ε u ∉ C := by
  intro hc
  subst hL
  have h := reach_code (fun i => (M i, ε (Pi.single i 1))) ε hε (fun i => rfl) u k 0 hu
  rw [Nat.zero_xor] at h
  exact not_reach_of_search hS hV _ hc h

/-- **The `X`-distance of a CSS code from a search**: if every `X` logical candidate outside the
stabilizer has its code in `C`, and no vector of weight below `d` has its code in `C`, then the
`X`-distance is at least `d`. -/
theorem xDistGE_of_search {n : ℕ} (Q : CSSCode (Fin n)) {ε : (Fin n → F2) → ℕ}
    (hε : ∀ u v, ε (u + v) = ε u ^^^ ε v) {C : List ℕ}
    (hlog : ∀ u ∈ Q.C_Z.dual, u ∉ Q.C_X → ε u ∈ C) {L : List (ℕ × ℕ)} {M : Fin n → ℕ}
    (hL : L = List.ofFn fun i => (M i, ε (Pi.single i 1))) {d : ℕ}
    (hV : Valid L = true) (hS : search L 0 (d - 1) C = true) : Q.XDistGE d := by
  intro u hu hw
  by_contra hX
  exact code_notMem_of_search hε hL hV hS u (by omega) (hlog u hu hX)

/-- **The `X`-distance of a CSS code from a search, for odd weights**: if every `X` logical
candidate outside the stabilizer has odd weight and its code in `C`, then for odd `d` a search
over the weights up to `d - 2` shows that the `X`-distance is at least `d`. -/
theorem xDistGE_of_search_odd {n : ℕ} (Q : CSSCode (Fin n)) {ε : (Fin n → F2) → ℕ}
    (hε : ∀ u v, ε (u + v) = ε u ^^^ ε v) {C : List ℕ}
    (hlog : ∀ u ∈ Q.C_Z.dual, u ∉ Q.C_X → ε u ∈ C)
    (hodd : ∀ u ∈ Q.C_Z.dual, u ∉ Q.C_X → hammingNorm u % 2 = 1) {L : List (ℕ × ℕ)}
    {M : Fin n → ℕ} (hL : L = List.ofFn fun i => (M i, ε (Pi.single i 1))) {d : ℕ}
    (hd : d % 2 = 1) (hV : Valid L = true) (hS : search L 0 (d - 2) C = true) :
    Q.XDistGE d := by
  intro u hu hw
  by_contra hX
  have := hodd u hu hX
  exact code_notMem_of_search hε hL hV hS u (by omega) (hlog u hu hX)

end SyndromeSearch
