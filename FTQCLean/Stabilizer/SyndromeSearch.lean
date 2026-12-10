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

end SyndromeSearch
