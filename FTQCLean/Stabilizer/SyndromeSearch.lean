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
* `SyndromeSearch.searchOne_of_expandG`: the search split at the leaves of a splitting.
* `SyndromeSearch.lt_hammingNorm_of_searchNZ`: no nonzero vector of weight at most `k` has code
  zero, by a search that also bounds the number of flipped checks.
* `SyndromeSearch.lt_hammingNorm_of_searchG`: the same with a leaf test, for the vectors with
  a first or second qubit; `SyndromeSearch.searchG_of_expandS` splits that search.
* `SyndromeSearch.bitMatrix_mul`: products of bit matrices by parities of bit masks.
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

/-! ### One target, and splitting the search -/

/-- The search for a single target `T`, with lighter terms for the kernel. -/
def searchOne (T : ℕ) : List (ℕ × ℕ) → ℕ → ℕ → Bool
  | [], s, _ => !s.beq T
  | (M, col) :: L, s, k =>
    !((s ^^^ T) &&& M).beq 0 ||
      (searchOne T L s k && (k.beq 0 || searchOne T L (s ^^^ col) (k - 1)))

theorem searchOne_eq (T : ℕ) : ∀ (L : List (ℕ × ℕ)) (s k : ℕ),
    searchOne T L s k = search L s k [T]
  | [], s, k => by simp [searchOne, search]
  | (M, col) :: L, s, k => by
    rw [searchOne, search, searchOne_eq T L, searchOne_eq T L]
    by_cases h : ((s ^^^ T) &&& M).beq 0 = true
    · have hp : prune M s [T] = [T] := by
        rw [prune]
        split_ifs
        · rfl
        · simp [h]
      rw [hp, h]
      rfl
    · have hM : M.beq 0 = false := by
        by_contra hM
        rw [Bool.not_eq_false] at hM
        obtain rfl := Nat.eq_of_beq_eq_true hM
        exact h (by simp)
      have hp : prune M s [T] = [] := by
        rw [prune, hM]
        simp [h]
      rw [hp, Bool.eq_false_iff.2 h]
      rfl

/-- The states (running code, remaining weight) of the search for `T` after the first `D`
qubits, without the pruned branches. -/
def expandOne (T : ℕ) : List (ℕ × ℕ) → ℕ → ℕ → ℕ → List (ℕ × ℕ)
  | _, 0, s, k => [(s, k)]
  | [], _ + 1, s, k => [(s, k)]
  | (M, col) :: L, D + 1, s, k =>
    if !((s ^^^ T) &&& M).beq 0 then [] else
      expandOne T L D s k ++ (if k.beq 0 then [] else expandOne T L D (s ^^^ col) (k - 1))

/-- **The search from the states after the first `D` qubits.** -/
theorem searchOne_of_expand {T : ℕ} : ∀ {L : List (ℕ × ℕ)} {D s k : ℕ},
    (∀ x ∈ expandOne T L D s k, searchOne T (L.drop D) x.1 x.2 = true) →
      searchOne T L s k = true
  | L, 0, s, k, h => h (s, k) (by simp [expandOne])
  | [], _ + 1, s, k, h => h (s, k) (by simp [expandOne])
  | (M, col) :: L, D + 1, s, k, h => by
    rw [searchOne, Bool.or_eq_true, Bool.and_eq_true, Bool.or_eq_true]
    by_cases hE : (!((s ^^^ T) &&& M).beq 0) = true
    · exact Or.inl hE
    · refine Or.inr ⟨searchOne_of_expand fun x hx => h x ?_, ?_⟩
      · rw [expandOne, ite_eq_right hE]
        exact List.mem_append_left _ hx
      · by_cases hk : k.beq 0 = true
        · exact Or.inl hk
        · refine Or.inr (searchOne_of_expand fun x hx => h x ?_)
          rw [expandOne, ite_eq_right hE, ite_eq_right hk]
          exact List.mem_append_right _ hx

/-- A property of the members of `F.drop a`, in chunks with the bounds `bs`. -/
def Chunks {α : Type*} (P : α → Prop) (F : List α) : ℕ → List ℕ → Prop
  | a, [] => F.drop a = []
  | a, b :: bs => (∀ x ∈ (F.drop a).take (b - a), P x) ∧ Chunks P F b bs

theorem forall_mem_of_chunks {α : Type*} {P : α → Prop} {F : List α} :
    ∀ {a : ℕ} {bs : List ℕ}, Chunks P F a bs → ∀ x ∈ F.drop a, P x
  | a, [], h, x, hx => by
    rw [Chunks] at h
    rw [h] at hx
    exact absurd hx List.not_mem_nil
  | a, b :: bs, h, x, hx => by
    obtain ⟨h1, h2⟩ := h
    by_cases hab : a ≤ b
    · rw [← List.take_append_drop (b - a) (F.drop a), List.mem_append, List.drop_drop,
        show a + (b - a) = b by omega] at hx
      rcases hx with hx | hx
      · exact h1 x hx
      · exact forall_mem_of_chunks h2 x hx
    · refine forall_mem_of_chunks h2 x ?_
      rw [show a = b + (a - b) by omega, ← List.drop_drop] at hx
      exact List.mem_of_mem_drop hx

/-- The states (position, running code, remaining weight) of the search for `T` at the leaves of
a splitting of the search tree: the list `o` of decisions, in preorder, says which nodes are split
(`true`) and which are leaves (`false`). Also returns the unused decisions. -/
def expandG (T : ℕ) : List (ℕ × ℕ) → ℕ → List Bool → ℕ → ℕ → List (ℕ × ℕ × ℕ) × List Bool
  | _, i, [], s, k => ([(i, s, k)], [])
  | _, i, false :: o, s, k => ([(i, s, k)], o)
  | [], i, true :: o, s, k => ([(i, s, k)], o)
  | (M, col) :: L, i, true :: o, s, k =>
    if !((s ^^^ T) &&& M).beq 0 then ([], o) else
      if k.beq 0 then expandG T L (i + 1) o s k else
        ((expandG T L (i + 1) o s k).1 ++
            (expandG T L (i + 1) (expandG T L (i + 1) o s k).2 (s ^^^ col) (k - 1)).1,
          (expandG T L (i + 1) (expandG T L (i + 1) o s k).2 (s ^^^ col) (k - 1)).2)

/-- **The search from the leaves of a splitting.** -/
theorem searchOne_of_expandG {T : ℕ} {L₀ : List (ℕ × ℕ)} : ∀ {L : List (ℕ × ℕ)} {i : ℕ}
    {o : List Bool} {s k : ℕ}, L₀.drop i = L →
    (∀ x ∈ (expandG T L i o s k).1, searchOne T (L₀.drop x.1) x.2.1 x.2.2 = true) →
      searchOne T L s k = true
  | L, i, [], s, k, hL, h => by
    have := h (i, s, k) (by simp [expandG])
    rwa [hL] at this
  | L, i, false :: o, s, k, hL, h => by
    have := h (i, s, k) (by simp [expandG])
    rwa [hL] at this
  | [], i, true :: o, s, k, hL, h => by
    have := h (i, s, k) (by simp [expandG])
    rwa [hL] at this
  | (M, col) :: L, i, true :: o, s, k, hL, h => by
    have hL' : L₀.drop (i + 1) = L := by
      rw [← List.drop_drop, hL]
      rfl
    rw [searchOne, Bool.or_eq_true, Bool.and_eq_true, Bool.or_eq_true]
    by_cases hE : (!((s ^^^ T) &&& M).beq 0) = true
    · exact Or.inl hE
    · by_cases hk : k.beq 0 = true
      · refine Or.inr ⟨searchOne_of_expandG (o := o) hL' fun x hx => h x ?_, Or.inl hk⟩
        rw [expandG, ite_eq_right hE, ite_eq_left hk]
        exact hx
      · refine Or.inr ⟨searchOne_of_expandG (o := o) hL' fun x hx => h x ?_,
          Or.inr (searchOne_of_expandG (o := (expandG T L (i + 1) o s k).2) hL'
            fun x hx => h x ?_)⟩
        · rw [expandG, ite_eq_right hE, ite_eq_right hk]
          exact List.mem_append_left _ hx
        · rw [expandG, ite_eq_right hE, ite_eq_right hk]
          exact List.mem_append_right _ hx

/-! ### Nonzero vectors, with a bound by the number of flipped checks -/

/-- The number of the bits of `x` below `n`. -/
def pop : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, x => (x.testBit 0).toNat + pop n (x / 2)

theorem xor_div_two (a b : ℕ) : (a ^^^ b) / 2 = a / 2 ^^^ b / 2 := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_div_two, Nat.testBit_xor]

theorem pop_zero : ∀ n, pop n 0 = 0
  | 0 => rfl
  | n + 1 => by rw [pop, Nat.zero_div, pop_zero n, Nat.zero_testBit]; rfl

theorem pop_xor_le : ∀ (n a b : ℕ), pop n (a ^^^ b) ≤ pop n a + pop n b
  | 0, _, _ => Nat.zero_le _
  | n + 1, a, b => by
    simp only [pop, xor_div_two, Nat.testBit_xor]
    have := pop_xor_le n (a / 2) (b / 2)
    cases a.testBit 0 <;> cases b.testBit 0 <;> simp <;> omega

/-- At most `t` bits of `x` are set: the lowest set bit is cleared at most `t` times before
`x` is zero. -/
def popLE : ℕ → ℕ → Bool
  | x, 0 => x.beq 0
  | x, t + 1 => x.beq 0 || popLE (x &&& (x - 1)) t

/-- Clearing the lowest set bit lowers the number of the bits by one. -/
theorem pop_and_sub_one : ∀ (b x : ℕ), 0 < x → x < 2 ^ b → pop b (x &&& (x - 1)) + 1 = pop b x
  | 0, x, h0, hb => by rw [pow_zero] at hb; omega
  | b + 1, x, h0, hb => by
    have hz : (x &&& (x - 1)).testBit 0 = false := by
      rw [Nat.testBit_zero, decide_eq_false_iff_not, Nat.and_mod_two_eq_one]
      omega
    rw [pop, pop, hz, Nat.and_div_two, Nat.testBit_zero]
    rcases Nat.mod_two_eq_zero_or_one x with h | h
    · have h1 : (x - 1) / 2 = x / 2 - 1 := by omega
      have := pop_and_sub_one b (x / 2) (by omega) (by rw [pow_succ] at hb; omega)
      rw [h1, h]
      simp only [zero_ne_one, decide_false, Bool.toNat_false]
      omega
    · have h1 : (x - 1) / 2 = x / 2 := by omega
      rw [h1, Nat.and_self, h]
      simp only [decide_true, Bool.toNat_true, Bool.toNat_false]
      omega

theorem popLE_of_pop_le {b : ℕ} : ∀ (t x : ℕ), x < 2 ^ b → pop b x ≤ t → popLE x t = true
  | 0, x, hb, hp => by
    rw [popLE, Nat.beq_eq]
    by_contra h
    have := pop_and_sub_one b x (by omega) hb
    omega
  | t + 1, x, hb, hp => by
    rw [popLE, Bool.or_eq_true]
    by_cases h : x = 0
    · exact Or.inl (by rw [h]; rfl)
    · have := pop_and_sub_one b x (by omega) hb
      exact Or.inr (popLE_of_pop_le t _ (lt_of_le_of_lt Nat.and_le_left hb) (by omega))

/-- **The search over the vectors reaching zero**: for the qubits listed as pairs (mask `M`,
code `col`) with codes flipping at most `w` bits, from the running code `s` with at most `k`
more qubits, the code `0` is not reached. A branch is cut when a check of the mask is flipped,
or when more than `w * k` bits are flipped. -/
def searchZ (w : ℕ) : List (ℕ × ℕ) → ℕ → ℕ → Bool
  | [], s, _ => !s.beq 0
  | (M, col) :: L, s, k =>
    !popLE s (w * k) || !(s &&& M).beq 0 ||
      (searchZ w L s k && (k.beq 0 || searchZ w L (s ^^^ col) (k - 1)))

/-- Along a path, the bits below `b` flipped are at most `w` per chosen qubit. -/
theorem pop_le_of_reach {b w : ℕ} : ∀ {L : List (ℕ × ℕ)} {k s c : ℕ}, Reach L k s c →
    (∀ p ∈ L, pop b p.2 ≤ w) → pop b (s ^^^ c) ≤ w * k
  | _, _, s, _, .nil _ _, _ => by rw [Nat.xor_self, pop_zero]; exact Nat.zero_le _
  | _, _, _, _, .skip p h, hL => pop_le_of_reach h fun q hq => hL q (List.mem_cons_of_mem _ hq)
  | _, _, s, c, .take p h, hL => by
    have h1 := pop_le_of_reach h fun q hq => hL q (List.mem_cons_of_mem _ hq)
    have h2 := hL p List.mem_cons_self
    have he : s ^^^ c = ((s ^^^ p.2) ^^^ c) ^^^ p.2 := by
      apply Nat.eq_of_testBit_eq
      intro i
      simp only [Nat.testBit_xor]
      cases s.testBit i <;> cases c.testBit i <;> cases p.2.testBit i <;> rfl
    rw [he]
    have := pop_xor_le b ((s ^^^ p.2) ^^^ c) p.2
    rw [Nat.mul_succ]
    omega

/-- **Soundness of the search reaching zero.** -/
theorem not_reach_of_searchZ {b w : ℕ} : ∀ {L : List (ℕ × ℕ)} {k s : ℕ},
    searchZ w L s k = true → Valid L = true → (∀ p ∈ L, pop b p.2 ≤ w ∧ p.2 < 2 ^ b) →
      s < 2 ^ b → ¬ Reach L k s 0
  | [], k, s, hS, _, _, _, hR => by
    cases hR
    simp [searchZ, Nat.beq_refl] at hS
  | (M, col) :: L, k, s, hS, hV, hP, hs, hR => by
    rw [Valid, Bool.and_eq_true, List.all_eq_true] at hV
    obtain ⟨hV1, hV2⟩ := hV
    have hM : ∀ p ∈ (M, col) :: L, p.2 &&& M = 0 := fun p hp => Nat.eq_of_beq_eq_true (hV1 p hp)
    have hP' : ∀ p ∈ L, pop b p.2 ≤ w ∧ p.2 < 2 ^ b := fun p hp =>
      hP p (List.mem_cons_of_mem _ hp)
    have hpop := pop_le_of_reach hR fun p hp => (hP p hp).1
    have hand := and_eq_of_reach hR hM
    rw [Nat.xor_zero] at hpop hand
    have hcol : col < 2 ^ b := (hP (M, col) List.mem_cons_self).2
    rw [searchZ, Bool.or_eq_true, Bool.or_eq_true, Bool.and_eq_true, Bool.or_eq_true] at hS
    rcases hS with (hW | hA) | ⟨h0, h1⟩
    · rw [popLE_of_pop_le _ _ hs hpop] at hW
      exact absurd hW (by decide)
    · rw [hand] at hA
      exact absurd hA (by decide)
    · cases hR with
      | skip _ h => exact not_reach_of_searchZ h0 hV2 hP' hs h
      | take _ h =>
        rcases h1 with h1 | h1
        · exact absurd (Nat.eq_of_beq_eq_true h1) (Nat.succ_ne_zero _)
        · exact not_reach_of_searchZ h1 hV2 hP' (Nat.xor_lt_two_pow hs hcol) h

/-- The codes reached from `s` by choosing at least one and at most `k` of the listed qubits. -/
inductive ReachNZ : List (ℕ × ℕ) → ℕ → ℕ → ℕ → Prop
  /-- The first qubit is not chosen. -/
  | skip {L : List (ℕ × ℕ)} {k s c : ℕ} (p : ℕ × ℕ) : ReachNZ L k s c → ReachNZ (p :: L) k s c
  /-- The first qubit is the first chosen. -/
  | take {L : List (ℕ × ℕ)} {k s c : ℕ} (p : ℕ × ℕ) :
      Reach L k (s ^^^ p.2) c → ReachNZ (p :: L) (k + 1) s c

/-- **The search over the nonzero vectors**: no vector of weight between one and `k` reaches
zero from `s`. -/
def searchNZ (w : ℕ) : List (ℕ × ℕ) → ℕ → ℕ → Bool
  | [], _, _ => true
  | (_, col) :: L, s, k =>
    searchNZ w L s k && (k.beq 0 || searchZ w L (s ^^^ col) (k - 1))

theorem valid_tail {p : ℕ × ℕ} {L : List (ℕ × ℕ)} (h : Valid (p :: L) = true) :
    Valid L = true := by
  rw [Valid, Bool.and_eq_true] at h
  exact h.2

/-- **Soundness of the search over the nonzero vectors.** -/
theorem not_reachNZ_of_searchNZ {b w : ℕ} : ∀ {L : List (ℕ × ℕ)} {k s : ℕ},
    searchNZ w L s k = true → Valid L = true → (∀ p ∈ L, pop b p.2 ≤ w ∧ p.2 < 2 ^ b) →
      s < 2 ^ b → ¬ ReachNZ L k s 0
  | [], _, _, _, _, _, _, hR => nomatch hR
  | (M, col) :: L, k, s, hS, hV, hP, hs, hR => by
    have hP' : ∀ p ∈ L, pop b p.2 ≤ w ∧ p.2 < 2 ^ b := fun p hp =>
      hP p (List.mem_cons_of_mem _ hp)
    have hcol : col < 2 ^ b := (hP (M, col) List.mem_cons_self).2
    rw [searchNZ, Bool.and_eq_true, Bool.or_eq_true] at hS
    obtain ⟨h0, h1⟩ := hS
    cases hR with
    | skip _ h => exact not_reachNZ_of_searchNZ h0 (valid_tail hV) hP' hs h
    | take _ h =>
      rcases h1 with h1 | h1
      · exact absurd (Nat.eq_of_beq_eq_true h1) (Nat.succ_ne_zero _)
      · exact not_reach_of_searchZ h1 (valid_tail hV) hP' (Nat.xor_lt_two_pow hs hcol) h

/-- The codes of the nonzero vectors of weight at most `k` are reached from `s` along the list
of the qubits, choosing at least one. -/
theorem reachNZ_code : ∀ {n : ℕ} (g : Fin n → ℕ × ℕ) (ε : (Fin n → F2) → ℕ),
    (∀ u v, ε (u + v) = ε u ^^^ ε v) → (∀ i, ε (Pi.single i 1) = (g i).2) →
    ∀ (u : Fin n → F2) (k s : ℕ), u ≠ 0 → hammingNorm u ≤ k →
      ReachNZ (List.ofFn g) k s (s ^^^ ε u)
  | 0, _, _, _, _, u, _, _, hu0, _ => absurd (Subsingleton.elim u 0) hu0
  | n + 1, g, ε, hε, hg, u, k, s, hu0, hu => by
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
    rw [List.ofFn_succ]
    by_cases h0 : u 0 = 0
    · have hz : (Fin.cons 0 0 : Fin (n + 1) → F2) = 0 := by
        funext i
        refine Fin.cases ?_ (fun j => ?_) i <;> simp
      have htail : (fun i : Fin n => u i.succ) ≠ 0 := fun h => hu0 (by
        rw [hsplit, h0, h, hz, zero_add])
      rw [hsplit, hε, h0, hz, hε0, Nat.zero_xor]
      exact ReachNZ.skip _ (reachNZ_code (fun i => g i.succ) ε' hε'a hε'g _ k s htail
        (by rw [ite_eq_left h0] at hu'; omega))
    · have h1 : u 0 = 1 := F2.eq_one_of_ne_zero h0
      have hs : (Fin.cons 1 0 : Fin (n + 1) → F2) = Pi.single 0 1 := by
        funext i
        refine Fin.cases ?_ (fun j => ?_) i
        · simp
        · simp [Fin.succ_ne_zero]
      rw [ite_eq_right h0] at hu'
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      rw [hsplit, hε, h1, hs, hg]
      refine ReachNZ.take _ ?_
      rw [← Nat.xor_assoc]
      exact reach_code (fun i => g i.succ) ε' hε'a hε'g _ k' _ (by omega)

/-- **No nonzero vector of weight at most `k` has code zero**, from a search. -/
theorem lt_hammingNorm_of_searchNZ {n : ℕ} {ε : (Fin n → F2) → ℕ}
    (hε : ∀ u v, ε (u + v) = ε u ^^^ ε v) {L : List (ℕ × ℕ)} {M : Fin n → ℕ}
    (hL : L = List.ofFn fun i => (M i, ε (Pi.single i 1))) {b w k : ℕ}
    (hV : Valid L = true) (hP : ∀ p ∈ L, pop b p.2 ≤ w ∧ p.2 < 2 ^ b)
    (hS : searchNZ w L 0 k = true)
    (u : Fin n → F2) (hu0 : u ≠ 0) (hεu : ε u = 0) : k < hammingNorm u := by
  by_contra hk
  subst hL
  have h := reachNZ_code (fun i => (M i, ε (Pi.single i 1))) ε hε (fun i => rfl) u k 0 hu0
    (by omega)
  rw [Nat.zero_xor, hεu] at h
  exact not_reachNZ_of_searchNZ hS hV hP (Nat.two_pow_pos b) h

/-! ### A search with a leaf test, from the first two qubits -/

/-- **The search with a leaf test `bad`**: for the qubits listed as pairs (mask `M`, code
`col`), from the running code `s` with at most `k` more qubits, no code `c` with `bad c` and no
bit of `F` is reached. A branch is cut when a check of the mask is flipped, or when more than
`w * k` bits of `F` are flipped. -/
def searchG (w F : ℕ) (bad : ℕ → Bool) : List (ℕ × ℕ) → ℕ → ℕ → Bool
  | [], s, _ => !bad s
  | (M, col) :: L, s, k =>
    !popLE (s &&& F) (w * k) || !(s &&& M).beq 0 ||
      (searchG w F bad L s k && (k.beq 0 || searchG w F bad L (s ^^^ col) (k - 1)))

/-- Along a path, the bits of `F` flipped are at most `w` per chosen qubit. -/
theorem pop_and_le_of_reach {b w F : ℕ} : ∀ {L : List (ℕ × ℕ)} {k s c : ℕ}, Reach L k s c →
    (∀ p ∈ L, pop b (p.2 &&& F) ≤ w) → pop b ((s ^^^ c) &&& F) ≤ w * k
  | _, _, s, _, .nil _ _, _ => by
    rw [Nat.xor_self, Nat.zero_and, pop_zero]
    exact Nat.zero_le _
  | _, _, _, _, .skip p h, hL =>
    pop_and_le_of_reach h fun q hq => hL q (List.mem_cons_of_mem _ hq)
  | _, _, s, c, .take p h, hL => by
    have h1 := pop_and_le_of_reach h fun q hq => hL q (List.mem_cons_of_mem _ hq)
    have h2 := hL p List.mem_cons_self
    have he : s ^^^ c = ((s ^^^ p.2) ^^^ c) ^^^ p.2 := by
      apply Nat.eq_of_testBit_eq
      intro i
      simp only [Nat.testBit_xor]
      cases s.testBit i <;> cases c.testBit i <;> cases p.2.testBit i <;> rfl
    rw [he, Nat.and_xor_distrib_right]
    have := pop_xor_le b (((s ^^^ p.2) ^^^ c) &&& F) (p.2 &&& F)
    rw [Nat.mul_succ]
    omega

/-- **Soundness of the search with a leaf test.** -/
theorem not_reach_of_searchG {b w F : ℕ} {bad : ℕ → Bool} (hF : F < 2 ^ b) :
    ∀ {L : List (ℕ × ℕ)} {k s c : ℕ}, searchG w F bad L s k = true → Valid L = true →
      (∀ p ∈ L, p.1 &&& F = p.1 ∧ pop b (p.2 &&& F) ≤ w) → bad c = true → c &&& F = 0 →
        ¬ Reach L k s c
  | [], k, s, c, hS, _, _, hb, _, hR => by
    cases hR
    rw [searchG, hb] at hS
    exact absurd hS (by decide)
  | (M, col) :: L, k, s, c, hS, hV, hP, hb, hc, hR => by
    rw [Valid, Bool.and_eq_true, List.all_eq_true] at hV
    obtain ⟨hV1, hV2⟩ := hV
    have hM : ∀ p ∈ (M, col) :: L, p.2 &&& M = 0 := fun p hp => Nat.eq_of_beq_eq_true (hV1 p hp)
    have hP' : ∀ p ∈ L, p.1 &&& F = p.1 ∧ pop b (p.2 &&& F) ≤ w := fun p hp =>
      hP p (List.mem_cons_of_mem _ hp)
    have hpop := pop_and_le_of_reach hR fun p hp => (hP p hp).2
    have hand := and_eq_of_reach hR hM
    rw [Nat.and_xor_distrib_right, hc, Nat.xor_zero] at hpop
    have hMF : M &&& F = M := (hP (M, col) List.mem_cons_self).1
    have hcM : c &&& M = 0 := by
      rw [← hMF, ← Nat.and_assoc, Nat.and_comm c M, Nat.and_assoc, hc, Nat.and_zero]
    rw [Nat.and_xor_distrib_right, hcM, Nat.xor_zero] at hand
    rw [searchG, Bool.or_eq_true, Bool.or_eq_true, Bool.and_eq_true, Bool.or_eq_true] at hS
    rcases hS with (hW | hA) | ⟨h0, h1⟩
    · rw [popLE_of_pop_le _ _ (lt_of_le_of_lt Nat.and_le_right hF) hpop] at hW
      exact absurd hW (by decide)
    · rw [hand] at hA
      exact absurd hA (by decide)
    · cases hR with
      | skip _ h => exact not_reach_of_searchG hF h0 hV2 hP' hb hc h
      | take _ h =>
        rcases h1 with h1 | h1
        · exact absurd (Nat.eq_of_beq_eq_true h1) (Nat.succ_ne_zero _)
        · exact not_reach_of_searchG hF h1 hV2 hP' hb hc h

/-- Splitting off the first qubit: the code of the rest is the code of a vector one shorter. -/
theorem code_split {n : ℕ} (ε : (Fin (n + 1) → F2) → ℕ) (hε : ∀ u v, ε (u + v) = ε u ^^^ ε v)
    (u : Fin (n + 1) → F2) :
    ε u = (if u 0 = 0 then 0 else ε (Pi.single 0 1)) ^^^ ε (Fin.cons 0 fun i => u i.succ) ∧
      (∀ u v : Fin n → F2, ε (Fin.cons 0 (u + v)) = ε (Fin.cons 0 u) ^^^ ε (Fin.cons 0 v)) ∧
      (∀ i : Fin n, ε (Fin.cons 0 (Pi.single i 1)) = ε (Pi.single i.succ 1)) := by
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
  have hsplit : u = Fin.cons (u 0) 0 + Fin.cons 0 (fun i => u i.succ) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp
  refine ⟨?_, fun u v => by rw [hcadd, hε], fun i => by rw [hcsingle]⟩
  conv_lhs => rw [hsplit, hε]
  congr 1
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
    rw [h, ite_eq_right one_ne_zero, hs]

/-- **No vector with a first or second qubit has a code with `bad` and no bit of `F`**, from
the searches after these two qubits. -/
theorem lt_hammingNorm_of_searchG {n : ℕ} {ε : (Fin (n + 2) → F2) → ℕ}
    (hε : ∀ u v, ε (u + v) = ε u ^^^ ε v) {L : List (ℕ × ℕ)} {M : Fin (n + 2) → ℕ}
    (hL : L = List.ofFn fun i => (M i, ε (Pi.single i 1))) {b w F k : ℕ} {bad : ℕ → Bool}
    (hF : F < 2 ^ b) (hV : Valid L = true)
    (hP : ∀ p ∈ L, p.1 &&& F = p.1 ∧ pop b (p.2 &&& F) ≤ w)
    (hS0 : searchG w F bad (L.drop 1) (ε (Pi.single 0 1)) k = true)
    (hS1 : searchG w F bad (L.drop 2) (ε (Pi.single 1 1)) k = true)
    (u : Fin (n + 2) → F2) (h01 : u 0 ≠ 0 ∨ u 1 ≠ 0) (hbad : bad (ε u) = true)
    (hF0 : ε u &&& F = 0) : k + 1 < hammingNorm u := by
  by_contra hk
  have hV1 : Valid (L.drop 1) = true := by
    have hV' := hV
    rw [hL, List.ofFn_succ] at hV'
    rw [hL, List.ofFn_succ, List.drop_one, List.tail_cons]
    exact valid_tail hV'
  have hV2 : Valid (L.drop 2) = true := by
    rw [show 2 = 1 + 1 from rfl, ← List.drop_drop]
    obtain ⟨p, L', hpL⟩ : ∃ p L', L.drop 1 = p :: L' := by
      rw [hL, List.ofFn_succ, List.drop_one, List.tail_cons, List.ofFn_succ]
      exact ⟨_, _, rfl⟩
    rw [hpL, List.drop_one, List.tail_cons]
    exact valid_tail (hpL ▸ hV1)
  have hPd : ∀ j, ∀ p ∈ L.drop j, p.1 &&& F = p.1 ∧ pop b (p.2 &&& F) ≤ w := fun j p hp =>
    hP p (List.mem_of_mem_drop hp)
  obtain ⟨hsp, hεa, hεs⟩ := code_split ε hε u
  have hw := hammingNorm_fin_succ u
  rcases F2.eq_zero_or_eq_one (u 0) with h0 | h0
  · -- The first qubit is not chosen; the second is.
    have h1 : u 1 ≠ 0 := h01.resolve_left (by rw [h0]; exact not_not.2 rfl)
    set ε' : (Fin (n + 1) → F2) → ℕ := fun v => ε (Fin.cons 0 v) with hε'
    obtain ⟨hsp', hεa', hεs'⟩ := code_split ε' hεa (fun i => u i.succ)
    have hw' := hammingNorm_fin_succ (fun i : Fin (n + 1) => u i.succ)
    have hu1 : u (Fin.succ 0) ≠ 0 := h1
    have he1 : ε' (Pi.single 0 1) = ε (Pi.single 1 1) := hεs 0
    rw [ite_eq_right hu1, he1] at hsp'
    rw [h0, ite_eq_left rfl, Nat.zero_xor,
      show ε (Fin.cons 0 fun i => u i.succ) = ε' (fun i => u i.succ) from rfl, hsp'] at hsp
    have hL2 : L.drop 2 = List.ofFn fun i : Fin n => (M i.succ.succ,
        ε (Fin.cons 0 (Fin.cons 0 (Pi.single i 1)))) := by
      rw [hL, List.ofFn_succ, List.ofFn_succ]
      simp only [List.drop_succ_cons, List.drop_zero]
      congr 1
      funext i
      congr 1
      rw [show ε (Fin.cons 0 (Fin.cons 0 (Pi.single i 1))) = ε' (Fin.cons 0 (Pi.single i 1))
        from rfl, hεs' i]
      exact (hεs i.succ).symm
    have hR := reach_code (fun i : Fin n => (M i.succ.succ,
        ε (Fin.cons 0 (Fin.cons 0 (Pi.single i 1))))) (fun v => ε' (Fin.cons 0 v))
      (fun u v => hεa' u v) (fun i => rfl) (fun i => u i.succ.succ) k
      (ε (Pi.single 1 1)) (by rw [ite_eq_left h0] at hw; rw [ite_eq_right hu1] at hw'; omega)
    rw [← hL2, ← hsp] at hR
    exact not_reach_of_searchG hF hS1 hV2 (hPd 2) hbad hF0 hR
  · -- The first qubit is chosen.
    have hL1 : L.drop 1 = List.ofFn fun i : Fin (n + 1) => (M i.succ,
        ε (Fin.cons 0 (Pi.single i 1))) := by
      rw [hL, List.ofFn_succ]
      simp only [List.drop_succ_cons, List.drop_zero, hεs]
    have hR := reach_code (fun i : Fin (n + 1) => (M i.succ, ε (Fin.cons 0 (Pi.single i 1))))
      (fun v => ε (Fin.cons 0 v)) hεa (fun i => rfl) (fun i => u i.succ) k
      (ε (Pi.single 0 1)) (by rw [ite_eq_right (by rw [h0]; exact one_ne_zero)] at hw; omega)
    rw [h0, ite_eq_right one_ne_zero] at hsp
    rw [← hL1, ← hsp] at hR
    exact not_reach_of_searchG hF hS0 hV1 (hPd 1) hbad hF0 hR

/-- The states (position, running code, remaining weight) of the search with a leaf test at the
leaves of a splitting of the search tree: the list `o` of decisions, in preorder, says which
nodes are split (`true`) and which are leaves (`false`). Also returns the unused decisions. -/
def expandS (w F : ℕ) : List (ℕ × ℕ) → ℕ → List Bool → ℕ → ℕ → List (ℕ × ℕ × ℕ) × List Bool
  | _, i, [], s, k => ([(i, s, k)], [])
  | _, i, false :: o, s, k => ([(i, s, k)], o)
  | [], i, true :: o, s, k => ([(i, s, k)], o)
  | (M, col) :: L, i, true :: o, s, k =>
    if !popLE (s &&& F) (w * k) || !(s &&& M).beq 0 then ([], o) else
      if k.beq 0 then expandS w F L (i + 1) o s k else
        ((expandS w F L (i + 1) o s k).1 ++
            (expandS w F L (i + 1) (expandS w F L (i + 1) o s k).2 (s ^^^ col) (k - 1)).1,
          (expandS w F L (i + 1) (expandS w F L (i + 1) o s k).2 (s ^^^ col) (k - 1)).2)

/-- **The search with a leaf test from the leaves of a splitting.** -/
theorem searchG_of_expandS {w F : ℕ} {bad : ℕ → Bool} {L₀ : List (ℕ × ℕ)} :
    ∀ {L : List (ℕ × ℕ)} {i : ℕ} {o : List Bool} {s k : ℕ}, L₀.drop i = L →
    (∀ x ∈ (expandS w F L i o s k).1, searchG w F bad (L₀.drop x.1) x.2.1 x.2.2 = true) →
      searchG w F bad L s k = true
  | L, i, [], s, k, hL, h => by
    have := h (i, s, k) (by simp [expandS])
    rwa [hL] at this
  | L, i, false :: o, s, k, hL, h => by
    have := h (i, s, k) (by simp [expandS])
    rwa [hL] at this
  | [], i, true :: o, s, k, hL, h => by
    have := h (i, s, k) (by simp [expandS])
    rwa [hL] at this
  | (M, col) :: L, i, true :: o, s, k, hL, h => by
    have hL' : L₀.drop (i + 1) = L := by
      rw [← List.drop_drop, hL]
      rfl
    rw [searchG]
    by_cases hE : (!popLE (s &&& F) (w * k) || !(s &&& M).beq 0) = true
    · rw [hE]
      rfl
    · rw [Bool.eq_false_iff.2 hE, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true]
      by_cases hk : k.beq 0 = true
      · refine ⟨searchG_of_expandS (o := o) hL' fun x hx => h x ?_, Or.inl hk⟩
        rw [expandS, ite_eq_right hE, ite_eq_left hk]
        exact hx
      · refine ⟨searchG_of_expandS (o := o) hL' fun x hx => h x ?_,
          Or.inr (searchG_of_expandS (o := (expandS w F L (i + 1) o s k).2) hL'
            fun x hx => h x ?_)⟩
        · rw [expandS, ite_eq_right hE, ite_eq_right hk]
          exact List.mem_append_left _ hx
        · rw [expandS, ite_eq_right hE, ite_eq_right hk]
          exact List.mem_append_right _ hx

/-! ### Products of bit matrices -/

/-- The parity of the bits of `x` below `n`. -/
def parity : ℕ → ℕ → Bool
  | 0, _ => false
  | n + 1, x => x.testBit 0 ^^ parity n (x / 2)

theorem sum_testBit : ∀ (n x : ℕ),
    ∑ v : Fin n, (if x.testBit v.val then (1 : F2) else 0) = if parity n x then 1 else 0
  | 0, x => by simp [parity]
  | n + 1, x => by
    rw [Fin.sum_univ_succ]
    have h : ∀ v : Fin n, x.testBit (Fin.succ v).val = (x / 2).testBit v.val := fun v => by
      rw [Fin.val_succ, Nat.testBit_div_two]
    simp only [h, sum_testBit n (x / 2), Fin.val_zero, parity]
    rcases Bool.eq_false_or_eq_true (x.testBit 0) with h0 | h0 <;>
      rcases Bool.eq_false_or_eq_true (parity n (x / 2)) with h1 | h1 <;>
      simp only [h0, h1] <;> decide

/-- **The product of two bit matrices**: an entry is the parity of the common bits of a row
mask and a column mask. -/
theorem bitMatrix_mul {r s n : ℕ} (hm : Fin r → ℕ) (cm : Fin s → ℕ) :
    (Matrix.of fun (f : Fin r) (v : Fin n) =>
        if Nat.testBit (hm f) v.val then (1 : F2) else 0) *
      (Matrix.of fun (v : Fin n) (c : Fin s) =>
        if Nat.testBit (cm c) v.val then (1 : F2) else 0) =
      Matrix.of fun f c => if parity n (hm f &&& cm c) then 1 else 0 := by
  ext f c
  rw [Matrix.mul_apply, Matrix.of_apply, ← sum_testBit]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [Matrix.of_apply, Nat.testBit_and]
  cases Nat.testBit (hm f) v.val <;> cases Nat.testBit (cm c) v.val <;> simp

theorem pop_le_self : ∀ (n x : ℕ), pop n x ≤ n
  | 0, _ => le_rfl
  | n + 1, x => by
    rw [pop]
    have := pop_le_self n (x / 2)
    cases x.testBit 0 <;> simp <;> omega

theorem parity_eq_decide_pop : ∀ (n x : ℕ), parity n x = decide (pop n x % 2 = 1)
  | 0, _ => rfl
  | n + 1, x => by
    rw [parity, pop, parity_eq_decide_pop n (x / 2)]
    by_cases hp : pop n (x / 2) % 2 = 1 <;> cases x.testBit 0 <;> simp [hp] <;> omega

/-- The parity of the bits of `x`, by clearing the lowest set bit at most `t` times: `t` steps
are enough when at most `t` bits are set, and the steps stop when no bit is left. -/
def parityClr : ℕ → ℕ → Bool
  | 0, _ => false
  | t + 1, x => x != 0 && !parityClr t (x &&& (x - 1))

theorem parity_eq_parityClr {n : ℕ} : ∀ (t x : ℕ), x < 2 ^ n → popLE x t = true →
    parity n x = parityClr t x
  | 0, x, _, h => by
    rw [popLE, Nat.beq_eq] at h
    rw [h, parity_eq_decide_pop, pop_zero]
    rfl
  | t + 1, x, hx, h => by
    rw [popLE, Bool.or_eq_true, Nat.beq_eq] at h
    by_cases h0 : x = 0
    · rw [h0, parity_eq_decide_pop, pop_zero]
      rfl
    have hlt : x &&& (x - 1) < 2 ^ n := lt_of_le_of_lt Nat.and_le_left hx
    rw [parityClr, ← parity_eq_parityClr t _ hlt (h.resolve_left h0), parity_eq_decide_pop,
      parity_eq_decide_pop, ← pop_and_sub_one n x (Nat.pos_of_ne_zero h0) hx]
    rw [show (x != 0) = true from bne_iff_ne.2 h0, Bool.true_and]
    by_cases hp : pop n (x &&& (x - 1)) % 2 = 1
    · rw [decide_eq_true hp, decide_eq_false (by omega)]
      rfl
    · rw [decide_eq_false hp, decide_eq_true (by omega)]
      rfl

/-- The entries of the product of a row mask and a column mask, compared with the identity
matrix: a test that the kernel evaluates fast, on lists with natural-number positions. -/
def mulOneCheck (n : ℕ) (H C : List ℕ) : Bool :=
  (List.range H.length).all fun f => (List.range C.length).all fun c =>
    decide (H.getD f 0 &&& C.getD c 0 < 2 ^ n) &&
      parityClr n (H.getD f 0 &&& C.getD c 0) == (f == c)

/-- **A right inverse of a bit matrix, checked by evaluation.** -/
theorem bitMatrix_mul_eq_one {r n : ℕ} (hm cm : Fin r → ℕ)
    (h : mulOneCheck n (List.ofFn hm) (List.ofFn cm) = true) :
    (Matrix.of fun (f : Fin r) (v : Fin n) =>
        if Nat.testBit (hm f) v.val then (1 : F2) else 0) *
      (Matrix.of fun (v : Fin n) (c : Fin r) =>
        if Nat.testBit (cm c) v.val then (1 : F2) else 0) = 1 := by
  rw [bitMatrix_mul]
  ext f c
  simp only [mulOneCheck, List.length_ofFn, List.all_eq_true, List.mem_range, Bool.and_eq_true,
    decide_eq_true_eq, beq_iff_eq] at h
  have hf := h f f.isLt c c.isLt
  simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, Fin.isLt, Fin.eta, dite_true,
    Option.getD_some] at hf
  obtain ⟨hlt, hp⟩ := hf
  rw [Matrix.of_apply, Matrix.one_apply,
    parity_eq_parityClr n _ hlt (popLE_of_pop_le n _ hlt (pop_le_self n _)), hp]
  by_cases hfc : f = c
  · simp [hfc]
  · simp [hfc, Fin.val_ne_of_ne hfc]

end SyndromeSearch
