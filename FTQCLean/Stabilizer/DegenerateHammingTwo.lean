/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.RainsSmall

/-!
# Degenerate distance-5 stabilizer codes on at most 59 qubits

Nemec and Tansuwannont (*A Hamming-Like Bound for Degenerate Stabilizer Codes*, arXiv:2306.00048)
prove a bound stronger than the quantum Hamming bound for degenerate stabilizer codes, at large
length:

> **Corollary 1.** There exists an N (t) ∈ N such that for all n ≥ N (t), any degenerate
> [[n, k, 2t + 1]] stabilizer code satisfies the following inequality:
> k ≤ n − 1 − log2 ( ∑_{i=0}^{t} 3^i (n − 2t choose i) ).   (18)

Their Table I gives `N(2) = 60`. In their conclusion they ask: "It would be interesting to see if
the approach used by Li and Xing could lead to smaller values of N (t) that could be used to prove
Corollary 1 holds for all n for values of t > 1."

This file proves eq. (18) at `t = 2` for every `n ≤ 59`
(`StabCode.degenerate_hamming_two_of_card_le_59`). In the form
`2 ^ (k + 1) * ∑_{i ≤ 2} 3 ^ i * (n - 4 choose i) ≤ 2 ^ n` it is equivalent to eq. (18). Here
"degenerate" is `IsDegenerateFor S 2`: some nonidentity element of `S` has weight at most `4`. This
is the source's definition ("its stabilizer group S contains a non-identity element of weight less
than d") at `d = 5`. The distance is `DistGE 5`, at least `5`.

**What is in Lean and what is not.** Lean proves the range `n ≤ 59`. The range `n ≥ 60` is Nemec
and Tansuwannont's paper proof and is not formalized here. Together they give Corollary 1 at
`t = 2` for every `n`.

**Proof.**
* `n ≤ 10`: no `[[n, k ≥ 1, 5]]` stabilizer code exists (`StabCode.rains_odd`), and `k = 0` is
  arithmetic.
* `11 ≤ n ≤ 59`: let `k₀(n)` be the least `k` violating eq. (18). A degenerate code with
  `k ≥ k₀` gives a degenerate code with `k = k₀` and the same distance, by moving logical
  operators into the stabilizer (`StabCode.exists_numLogical_eq_of_le`). That code is excluded by
  the shadow linear program with the degeneracy constraint `A₁ + ⋯ + A₄ ≥ 1`
  (`StabCode.not_distGE_of_shadowLP_degenerate`), with an exact integer certificate for each `n`
  (`StabCode.DegenerateHammingTwo.cert`). The certificates were found by a floating-point linear
  program and are checked here by `rfl`. The Krawtchouk polynomials are evaluated with binomial
  coefficients through descending factorials (`StabCode.DegenerateHammingTwo.krawFast_eq`), which
  the kernel computes quickly.

For `n = 26, 27, 35–39, 47–58` the certificates use the degeneracy constraint. At these lengths the
plain shadow linear program has a feasible point (numerically), so it cannot exclude `k₀` and the
constraint is needed. For the other `n` the plain program suffices.
-/

open Finset

namespace StabCode

variable {ι : Type} [Fintype ι]

/-! ### The shadow linear program with a degeneracy constraint -/

/-- **Shadow linear programming obstruction for degenerate codes.** If a dual certificate
`(wB, wS)` has `wB j ≤ 0` for `d ≤ j ≤ n`, `0 ≤ wS j`, `0 ≤ w_i` for `0 < i ≤ n` and
`0 < w_0 + w_i` for `0 < i < d`, where `w = shadowLPWeight n r wB wS`, then no stabilizer with
some element of weight `j`, `0 < j < d`, has distance at least `d`. Compared with
`StabCode.not_distGE_of_shadowLP`, the condition `0 < w_0` is weakened by the degeneracy. -/
theorem not_distGE_of_shadowLP_degenerate (S : StabCode ι) {d : ℕ} (wB wS : ℕ → ℤ)
    (hwB : ∀ j ∈ range (Fintype.card ι + 1), d ≤ j → wB j ≤ 0)
    (hwS : ∀ j ∈ range (Fintype.card ι + 1), 0 ≤ wS j)
    (hpos : ∀ i ∈ range (Fintype.card ι + 1), 0 < i →
      0 ≤ shadowLPWeight (Fintype.card ι) S.rank wB wS i)
    (h0 : ∀ i, 0 < i → i < d → 0 < shadowLPWeight (Fintype.card ι) S.rank wB wS 0 +
      shadowLPWeight (Fintype.card ι) S.rank wB wS i)
    (hdeg : ∃ j, 0 < j ∧ j < d ∧ 0 < S.weightCount j) :
    ¬ S.DistGE d := by
  intro hd
  set n := Fintype.card ι
  set w := shadowLPWeight n S.rank wB wS
  have hle : ∑ i ∈ range (n + 1), (S.weightCount i : ℤ) * w i ≤ 0 := by
    rw [sum_weightCount_mul_shadowLPWeight]
    have hB_le : ∑ j ∈ range (n + 1),
        wB j * ((2 ^ S.rank : ℤ) * ((S.dualWeightCount j : ℤ) - (S.weightCount j : ℤ))) ≤ 0 := by
      refine sum_nonpos fun j hj => ?_
      rcases Nat.eq_zero_or_pos j with rfl | hjpos
      · simp
      · by_cases hjd : j < d
        · rw [(distGE_iff_dualWeightCount_eq.1 hd) j hjpos hjd]
          simp
        · have hdiff : (0 : ℤ) ≤ (S.dualWeightCount j : ℤ) - (S.weightCount j : ℤ) :=
            sub_nonneg.2 (Int.ofNat_le.2 (S.weightCount_le_dualWeightCount j))
          exact mul_nonpos_of_nonpos_of_nonneg (hwB j hj (Nat.le_of_not_lt hjd))
            (mul_nonneg (by positivity) hdiff)
    have hS_ge : 0 ≤ ∑ j ∈ range (n + 1),
        wS j * ((2 ^ S.rank : ℤ) * (S.shadowCount j : ℤ)) :=
      sum_nonneg fun j hj =>
        mul_nonneg (hwS j hj) (mul_nonneg (by positivity) (S.shadowCount_nonneg j))
    linarith
  obtain ⟨j, hj0, hjd, hAj⟩ := hdeg
  have hjn : j ≤ n := by
    by_contra h
    have := S.weightCount_eq_zero_of_card_lt (j := j) (by omega)
    omega
  have hwj : 0 ≤ w j := hpos j (mem_range.2 (by omega)) hj0
  have hsub : ({0, j} : Finset ℕ) ⊆ range (n + 1) := by
    intro x hx
    rcases mem_insert.1 hx with rfl | hx
    · simp
    · rw [mem_singleton.1 hx]; exact mem_range.2 (by omega)
  have hge : ∑ i ∈ ({0, j} : Finset ℕ), (S.weightCount i : ℤ) * w i ≤
      ∑ i ∈ range (n + 1), (S.weightCount i : ℤ) * w i := by
    refine sum_le_sum_of_subset_of_nonneg hsub fun i hi hni => ?_
    have hi0 : 0 < i := by
      rcases Nat.eq_zero_or_pos i with rfl | h
      · simp at hni
      · exact h
    exact mul_nonneg (Int.natCast_nonneg _) (hpos i hi hi0)
  rw [sum_pair (by omega), weightCount_zero, Nat.cast_one, one_mul] at hge
  have hA : (1 : ℤ) ≤ S.weightCount j := by exact_mod_cast hAj
  have := h0 j hj0 hjd
  nlinarith

/-! ### Moving logical operators into the stabilizer -/

/-- **Subcode containing the stabilizer.** An `[[n, k, d]]` code with `k ≥ 1` gives an
`[[n, k - 1, d]]` code whose stabilizer contains the original one (the proof of
`StabCode.exists_subcode`, with the containment recorded). -/
theorem exists_subcode_hat_le (S : StabCode ι) (hk : 1 ≤ S.numLogical) {d : ℕ}
    (hS : S.DistGE d) :
    ∃ T : StabCode ι, T.numLogical + 1 = S.numLogical ∧ T.DistGE d ∧ S.hat ≤ T.hat := by
  have hdim := Symp.finrank_add_finrank_dual S.hat
  have hr := S.rank_add_numLogical
  rw [rank] at hr
  have hlt : S.hat < Symp.dual S.hat := by
    refine lt_of_le_of_ne (Symp.isIsotropic_iff_le_dual.1 S.isIsotropic_hat) fun h => ?_
    rw [← h] at hdim
    omega
  obtain ⟨L, hL, hLS⟩ := exists_mem_notMem_of_lt hlt
  set V := S.hat ⊔ Submodule.span F2 {L}
  have hVdual : Symp.dual V ≤ Symp.dual S.hat := Symp.dual_le_dual le_sup_left
  have hV : Symp.IsIsotropic V := by
    rw [Symp.isIsotropic_iff_le_dual]
    refine sup_le ?_ ?_
    · intro w hw
      have hw' := Symp.mem_dual.1 (Symp.isIsotropic_iff_le_dual.1 S.isIsotropic_hat hw)
      rw [Symp.mem_dual]
      intro v hv
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hv
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hb
      rw [map_add, LinearMap.add_apply, hw' a ha, map_smul, LinearMap.smul_apply,
        Symp.form_eq_zero_comm.1 (Symp.mem_dual.1 hL w hw), smul_zero, add_zero]
    · rw [Submodule.span_singleton_le_iff_mem, Symp.mem_dual]
      intro v hv
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hv
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hb
      rw [map_add, LinearMap.add_apply, Symp.mem_dual.1 hL a ha, map_smul,
        LinearMap.smul_apply, Symp.form_self, smul_zero, add_zero]
  refine ⟨ofHat V hV, ?_, ?_, by rw [hat_ofHat]; exact le_sup_left⟩
  · have h1 := numLogical_ofHat V hV
    have h2 : Module.finrank F2 V = Module.finrank F2 S.hat + 1 := by
      have := Submodule.finrank_sup_add_finrank_inf_eq S.hat (Submodule.span F2 {L})
      have hinf : S.hat ⊓ Submodule.span F2 {L} = ⊥ := by
        rw [eq_bot_iff]
        rintro x ⟨hx, hxL⟩
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hxL
        by_cases hc : c = 0
        · simp [hc]
        · exact absurd ((S.hat.smul_mem_iff hc).1 hx) hLS
      have hL0 : L ≠ 0 := fun h => hLS (h ▸ S.hat.zero_mem)
      rw [hinf, finrank_bot, finrank_span_singleton hL0] at this
      omega
    omega
  · rw [distGE_iff_symp] at *
    rw [hat_ofHat]
    intro v hv hw
    exact le_sup_left (a := S.hat) (hS v (hVdual hv) hw)

/-- Degeneracy passes to a larger stabilizer. -/
theorem IsDegenerateFor.mono {S T : StabCode ι} {t : ℕ} (h : S.hat ≤ T.hat)
    (hS : S.IsDegenerateFor t) : T.IsDegenerateFor t := by
  obtain ⟨j, hj0, hjt, hpos⟩ := isDegenerateFor_iff_exists_weightCount_pos.1 hS
  obtain ⟨v, hv, hw⟩ := weightCount_pos_iff.1 hpos
  exact isDegenerateFor_iff_exists_weightCount_pos.2 ⟨j, hj0, hjt,
    weightCount_pos_iff.2 ⟨v, h hv, hw⟩⟩

/-- A degenerate `[[n, k, d]]` code gives a degenerate `[[n, k', d]]` code for every `k' ≤ k`. -/
theorem exists_numLogical_eq_of_le (S : StabCode ι) {d t k : ℕ} (hd : S.DistGE d)
    (hdeg : S.IsDegenerateFor t) (hk : k ≤ S.numLogical) :
    ∃ T : StabCode ι, T.numLogical = k ∧ T.DistGE d ∧ T.IsDegenerateFor t := by
  obtain ⟨m, hm⟩ : ∃ m, S.numLogical = k + m := ⟨S.numLogical - k, by omega⟩
  induction m generalizing S with
  | zero => exact ⟨S, by omega, hd, hdeg⟩
  | succ m ih =>
    obtain ⟨T, hT, hTd, hle⟩ := exists_subcode_hat_le S (by omega) hd
    exact ih T hTd (hdeg.mono hle) (by omega) (by omega)

namespace DegenerateHammingTwo

/-! ### Fast evaluation of the certificates -/

/-- Binomial coefficients through descending factorials. -/
def chooseFast (n k : ℕ) : ℕ := n.descFactorial k / k.factorial

theorem chooseFast_eq (n k : ℕ) : chooseFast n k = n.choose k :=
  (Nat.choose_eq_descFactorial_div_factorial n k).symm

/-- The Krawtchouk polynomial with `chooseFast`. -/
def krawFast (c n j z : ℕ) : ℤ :=
  ∑ m ∈ range (j + 1),
    (-1) ^ m * (c : ℤ) ^ (j - m) * (chooseFast z m : ℤ) * (chooseFast (n - z) (j - m) : ℤ)

theorem krawFast_eq (c n j z : ℕ) : krawFast c n j z = krawtchouk c n j z := by
  simp only [krawFast, krawtchouk, chooseFast_eq]

/-- A function `ℕ → ℤ` given by a list of (index, value) pairs. -/
def ofList (l : List (ℕ × ℤ)) (j : ℕ) : ℤ := (l.map fun p => if p.1 = j then p.2 else 0).sum

theorem ofList_cons (p : ℕ × ℤ) (l : List (ℕ × ℤ)) (j : ℕ) :
    ofList (p :: l) j = (if p.1 = j then p.2 else 0) + ofList l j := by
  simp [ofList]

theorem sum_ofList_mul (l : List (ℕ × ℤ)) (g : ℕ → ℤ) {n : ℕ} (h : ∀ p ∈ l, p.1 ≤ n) :
    ∑ j ∈ range (n + 1), ofList l j * g j = (l.map fun p => p.2 * g p.1).sum := by
  induction l with
  | nil => simp [ofList]
  | cons p l ih =>
    simp only [ofList_cons, add_mul, sum_add_distrib, List.map_cons, List.sum_cons]
    rw [ih fun q hq => h q (List.mem_cons_of_mem _ hq)]
    simp only [ite_mul, zero_mul]
    rw [sum_ite_eq _ p.1]
    split_ifs with hm
    · rfl
    · exact absurd (mem_range.2 (by have := h p (List.mem_cons_self ..); omega)) hm

theorem ofList_nonpos (l : List (ℕ × ℤ)) (j : ℕ) (h : ∀ p ∈ l, p.1 = j → p.2 ≤ 0) :
    ofList l j ≤ 0 := by
  induction l with
  | nil => simp [ofList]
  | cons p l ih =>
    rw [ofList_cons]
    have := ih fun q hq => h q (List.mem_cons_of_mem _ hq)
    split_ifs with hp
    · linarith [h p (List.mem_cons_self ..) hp]
    · linarith

theorem ofList_nonneg (l : List (ℕ × ℤ)) (j : ℕ) (h : ∀ p ∈ l, 0 ≤ p.2) : 0 ≤ ofList l j := by
  induction l with
  | nil => simp [ofList]
  | cons p l ih =>
    rw [ofList_cons]
    have := ih fun q hq => h q (List.mem_cons_of_mem _ hq)
    split_ifs
    · linarith [h p (List.mem_cons_self ..)]
    · linarith

/-- `shadowLPWeight` for sparse certificates, with `krawFast`. -/
def wFast (n r : ℕ) (cB cS : List (ℕ × ℤ)) (i : ℕ) : ℤ :=
  (cB.map fun p => p.2 * (krawFast 3 n p.1 i - if i = p.1 then (2 ^ r : ℤ) else 0)).sum -
    (cS.map fun p => p.2 * ((-1 : ℤ) ^ i * krawFast 3 n p.1 i)).sum

theorem shadowLPWeight_ofList {n r : ℕ} {cB cS : List (ℕ × ℤ)} (hB : ∀ p ∈ cB, p.1 ≤ n)
    (hS : ∀ p ∈ cS, p.1 ≤ n) (i : ℕ) :
    shadowLPWeight n r (ofList cB) (ofList cS) i = wFast n r cB cS i := by
  rw [shadowLPWeight, sum_sub_distrib,
    sum_ofList_mul cB (fun j => krawtchouk 3 n j i - if i = j then (2 ^ r : ℤ) else 0) hB,
    sum_ofList_mul cS (fun j => (-1 : ℤ) ^ i * krawtchouk 3 n j i) hS, wFast]
  simp only [krawFast_eq]

/-- A certificate: the least violating `k₀` and the sparse dual vectors. -/
structure Cert where
  k0 : ℕ
  cB : List (ℕ × ℤ)
  cS : List (ℕ × ℤ)

/-- The volume `∑_{i ≤ 2} 3 ^ i * (n - 4 choose i)` of eq. (18) at `t = 2`. -/
def vol (n : ℕ) : ℕ := ∑ i ∈ range 3, 3 ^ i * (n - 4).choose i

/-- The checks of a certificate at length `n`, as a Boolean. -/
def certOK (n : ℕ) (c : Cert) : Bool :=
  c.cB.all (fun p => decide (p.1 ≤ n) && (decide (p.1 < 5) || decide (p.2 ≤ 0))) &&
  c.cS.all (fun p => decide (p.1 ≤ n) && decide (0 ≤ p.2)) &&
  (List.range n).all (fun i => decide (0 ≤ wFast n (n - c.k0) c.cB c.cS (i + 1))) &&
  (List.range 4).all (fun i =>
    decide (0 < wFast n (n - c.k0) c.cB c.cS 0 + wFast n (n - c.k0) c.cB c.cS (i + 1))) &&
  decide (2 ^ c.k0 * vol n ≤ 2 ^ n) && decide (c.k0 ≤ n)

/-- The certificates, found by a floating-point linear program and checked by `certOK_cert`. -/
def cert : ℕ → Cert
  | 11 => ⟨3,
    [(0, 4045140000), (1, 674344440), (2, 232975548), (3, 110328810), (4, 27580273)],
    [(1, 121905810), (4, 12256184)]⟩
  | 12 => ⟨3,
    [(0, 12830400000), (1, 2031097761), (2, 962478720), (3, 320752656), (4, 106925728)],
    [(0, 2622533760), (1, 418876920), (2, 427155120)]⟩
  | 13 => ⟨4,
    [(0, 12277980000), (1, 1227187962), (2, 715884939), (3, 204666231), (4, 102319574)],
    [(0, 1254809556), (1, 1222634952), (2, 204666231), (3, 204666231)]⟩
  | 14 => ⟨5,
    [(0, 36602280000), (1, 3859131276), (2, 2347676496), (3, 499946997), (4, 230680000)],
    [(1, 623458836), (2, 278615304), (4, 82883324)]⟩
  | 15 => ⟨5,
    [(0, 362284650000), (1, 36232261065), (2, 31061250792), (3, 5176875132), (4, 2587767160)],
    [(0, 111185159085), (2, 10353750264)]⟩
  | 16 => ⟨6,
    [(0, 13759200000), (1, 721018584), (2, 1094773680), (3, 103612509), (4, 95480000)],
    [(1, 2257970715), (3, 176690514)]⟩
  | 17 => ⟨7,
    [(0, 1255640400000), (1, 215226146520), (2, 85214897460), (3, 17938505508), (4, 4484293220)],
    [(0, 256904025840), (1, 35261336880), (2, 17945501805)]⟩
  | 18 => ⟨8,
    [(0, 1609437600000), (1, 183916085760), (2, 91947976560), (3, 17240245605), (4, 5747911004)],
    [(0, 164645466480), (1, 161596476360), (2, 22957102080), (3, 11493497070)]⟩
  | 19 => ⟨9,
    [(0, 1016170920000), (1, 121833137448), (2, 57279554112), (3, 9285676884), (4, 2848547933)],
    [(2, 2972052336), (4, 597986466)]⟩
  | 20 => ⟨9,
    [(0, 434305800000), (1, 67212354555), (2, 36184835376), (3, 5170087430), (4, 1723475744)],
    [(0, 88902397260), (1, 7408533105), (2, 6914630898)]⟩
  | 21 => ⟨10,
    [(0, 2142749700000), (1, 170023472010), (2, 161523873576), (3, 17002513008), (4, 8503066052)],
    [(1, 306338380920), (2, 16941440763), (3, 17002513008)]⟩
  | 22 => ⟨11,
    [(0, 784489860000000), (1, 92292754131270), (2, 40726352235480), (3, 5713360503315),
     (4, 2197450152172)],
    [(2, 11719852491540)]⟩
  | 23 => ⟨12,
    [(0, 22903650000), (1, 2520327810), (2, 1091277950), (3, 166486070), (4, 54534483)],
    [(0, 4688377155), (1, 1291002405), (3, 57358275)]⟩
  | 24 => ⟨13,
    [(0, 3742200000), (1, 337748859), (2, 125512695), (3, 21867300), (4, 7289990)],
    [(1, 106392825), (2, 55200915)]⟩
  | 25 => ⟨14,
    [(0, 195723000000), (1, 21359626200), (2, 8012899620), (3, 1186451079), (4, 296539456)],
    [(0, 40064498100)]⟩
  | 26 => ⟨14,
    [(0, 166510800000), (1, 14986717200), (2, 7040076624), (3, 991710573), (4, 330527960)],
    [(1, 4370908500)]⟩
  | 27 => ⟨15,
    [(0, 97661700000), (1, 5671984500), (2, 3392839800), (3, 421826202), (4, 176759639)],
    [(1, 987468300), (2, 1152046350), (3, 68363190)]⟩
  | 28 => ⟨16,
    [(0, 406620000000), (1, 45180175950), (2, 23822020950), (3, 2464361925), (4, 821454728)],
    [(0, 64939247100)]⟩
  | 29 => ⟨17,
    [(0, 12568716000), (1, 1604475054), (2, 566242326), (3, 85922343), (4, 21485602)],
    [(1, 295798230), (2, 143673426)]⟩
  | 30 => ⟨18,
    [(0, 113033880000), (1, 2193167340), (2, 4433656500), (3, 251662788), (4, 193214632)],
    [(2, 1205954568), (3, 58693167)]⟩
  | 31 => ⟨19,
    [(0, 32420637000000), (1, 3627494505180), (2, 1311477864879), (3, 167421984639),
     (4, 41855587319)],
    [(0, 531050034060), (1, 558173557305)]⟩
  | 32 => ⟨20,
    [(0, 14240160000), (1, 996163920), (2, 483332850), (3, 51207156), (4, 17071054)],
    [(1, 121486365), (2, 113648535)]⟩
  | 33 => ⟨21,
    [(0, 1178790624000), (1, 61530749280), (2, 34639253649), (3, 3325971285), (4, 1350777610)],
    [(1, 43883160048), (3, 2077503246)]⟩
  | 34 => ⟨22,
    [(0, 3337402464000), (1, 202367797632), (2, 103129305552), (3, 9287727813), (4, 3096091180)],
    [(1, 40196067912)]⟩
  | 35 => ⟨22,
    [(0, 6354671400000), (1, 248321960040), (2, 229394262768), (3, 14639053492), (4, 7312163037)],
    [(2, 48600479400)]⟩
  | 36 => ⟨23,
    [(0, 12863438280000000), (1, 628135061999445), (2, 449963692653816), (3, 28651930409718),
     (4, 13803844547176)],
    [(1, 671210398061280), (3, 22039736256450)]⟩
  | 37 => ⟨24,
    [(0, 249650100000), (1, 22257240480), (2, 8017146025), (3, 835342753), (4, 208706680)],
    [(1, 3684475620), (2, 1398736115)]⟩
  | 38 => ⟨25,
    [(0, 107383109400000), (1, 6159854959020), (2, 2933307023220), (3, 269156792415),
     (4, 89781452708)],
    [(1, 5400899424270), (2, 361450154520), (3, 179566583175)]⟩
  | 39 => ⟨26,
    [(0, 19935174870000), (1, 1568415366648), (2, 572943920562), (3, 52873896111),
     (4, 13212959437)],
    [(1, 139563262701)]⟩
  | 40 => ⟨27,
    [(0, 19927772280000000), (1, 1513581463430010), (2, 779334145937358), (3, 57967002590382),
     (4, 19322345221880)],
    [(0, 2121968975691240), (1, 129222469673505), (2, 128815561311960)]⟩
  | 41 => ⟨28,
    [(0, 3773320200000), (1, 168835676940), (2, 131502458646), (3, 7817555928), (4, 3613377740)],
    [(1, 226150725060), (2, 4606774029), (3, 6636331818)]⟩
  | 42 => ⟨29,
    [(0, 3251790360000000), (1, 219466576739592), (2, 116592240460800), (3, 7715556820647),
     (4, 2571854476928)],
    [(1, 34245533364120)]⟩
  | 43 => ⟨30,
    [(0, 134399043450000), (1, 4216766239665), (2, 4348183626585), (3, 200873462880),
     (4, 100392680242)],
    [(2, 663741425865)]⟩
  | 44 => ⟨31,
    [(0, 87966648000000), (1, 4318919984907), (2, 2905750861020), (3, 160711253388),
     (4, 65528000000)],
    [(1, 2232566203266), (3, 64662915726), (4, 5397737944)]⟩
  | 45 => ⟨32,
    [(0, 108094382550000), (1, 8765042399190), (2, 3179891672160), (3, 252819875679),
     (4, 63210471224)],
    [(1, 655852657383), (2, 417360781971)]⟩
  | 46 => ⟨33,
    [(0, 41768832600000), (1, 2165370302700), (2, 1090844517708), (3, 73290594318),
     (4, 24426315572)],
    [(1, 1983353668560), (2, 99167683428), (3, 48832571385)]⟩
  | 47 => ⟨33,
    [(0, 7113017835000000), (1, 620555486815170), (2, 235328957363115), (3, 16698995942937),
     (4, 4318739362504)],
    [(1, 53720688846825)]⟩
  | 48 => ⟨34,
    [(0, 42670226520000000), (1, 2404471404286080), (2, 1279624649781015), (3, 73356815530170),
     (4, 24452094426422)],
    [(0, 4893464247540120), (1, 165057325809885), (2, 162991526988735)]⟩
  | 49 => ⟨35,
    [(0, 185818218264000000), (1, 5111192545423776), (2, 5075779849083321), (3, 212967472921200),
     (4, 106482494771186)],
    [(1, 9940440391246080), (2, 212845077821820), (3, 212967472921200)]⟩
  | 50 => ⟨36,
    [(0, 201939015600000000), (1, 8951416395201000), (2, 4568096980105776), (3, 257448709378539),
     (4, 99019208450392)],
    [(2, 739393743610368)]⟩
  | 51 => ⟨37,
    [(0, 107394525000000), (1, 5529326639445), (2, 2383491485865), (3, 157577886774),
     (4, 48976459705)],
    [(0, 8797222515375), (1, 3081902789700), (3, 59622881262)]⟩
  | 52 => ⟨38,
    [(0, 39549673800000000), (1, 1880238198199725), (2, 683721925403300), (3, 60509363251288),
     (4, 16331666119432)],
    [(1, 523338016275900), (2, 144747292394600), (3, 11514630821848)]⟩
  | 53 => ⟨39,
    [(0, 513243747900000), (1, 29687932962090), (2, 10508895419175), (3, 753768969345),
     (4, 188597338832)],
    []⟩
  | 54 => ⟨40,
    [(0, 19792885086000000), (1, 688262655267720), (2, 327967995222972), (3, 20786335664355),
     (4, 6928734249692)],
    [(1, 130107063973185)]⟩
  | 55 => ⟨41,
    [(0, 149389252155000000), (1, 2696518286760870), (2, 2345993759551611), (3, 99871351152885),
     (4, 49934833935314)],
    [(2, 548271432058194)]⟩
  | 56 => ⟨42,
    [(0, 53616994200000), (1, 1792557265653), (2, 925306302546), (3, 48119683415),
     (4, 16050228504)],
    []⟩
  | 57 => ⟨43,
    [(0, 345917367180000000), (1, 15724222823952720), (2, 5055628125765690), (3, 391002911944479),
     (4, 94597888648142)],
    [(1, 2850152768888040), (2, 987926707266840), (3, 12610914546726)]⟩
  | 58 => ⟨44,
    [(0, 28141829100000), (1, 392405124510), (2, 378085672580), (3, 14388506275), (4, 7562518403)],
    [(2, 43386880460), (3, 1992254715)]⟩
  | 59 => ⟨45,
    [(0, 7607106000000), (1, 503113873374), (2, 173073124770), (3, 12074773412), (4, 3018693353)],
    [(1, 56328685920)]⟩
  | _ => ⟨0, [], []⟩

theorem certOK_cert {n : ℕ} (h1 : 11 ≤ n) (h2 : n ≤ 59) : certOK n (cert n) = true := by
  interval_cases n <;> rfl

theorem not_distGE_five_of_certOK (S : StabCode ι) {c : Cert}
    (hc : certOK (Fintype.card ι) c = true) (hk : S.numLogical = c.k0)
    (hdeg : S.IsDegenerateFor 2) : ¬ S.DistGE 5 := by
  set n := Fintype.card ι
  simp only [certOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.or_eq_true,
    List.mem_range] at hc
  obtain ⟨⟨⟨⟨⟨hB, hS⟩, hpos⟩, h0⟩, -⟩, -⟩ := hc
  have hr : S.rank = n - c.k0 := by have := S.rank_add_numLogical; omega
  have hBn : ∀ p ∈ c.cB, p.1 ≤ n := fun p hp => (hB p hp).1
  have hSn : ∀ p ∈ c.cS, p.1 ≤ n := fun p hp => (hS p hp).1
  refine not_distGE_of_shadowLP_degenerate S (ofList c.cB) (ofList c.cS) ?_ ?_ ?_ ?_ ?_
  · intro j _ hj
    refine ofList_nonpos _ _ fun p hp hpj => ?_
    rcases (hB p hp).2 with h | h
    · omega
    · exact h
  · exact fun j _ => ofList_nonneg _ _ fun p hp => (hS p hp).2
  · intro i hi hi0
    rw [hr, shadowLPWeight_ofList hBn hSn]
    obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
    exact hpos m (by have := mem_range.1 hi; omega)
  · intro i hi0 hi5
    rw [hr, shadowLPWeight_ofList hBn hSn, shadowLPWeight_ofList hBn hSn]
    obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
    exact h0 m (by omega)
  · obtain ⟨j, hj0, hj4, hpos⟩ := isDegenerateFor_iff_exists_weightCount_pos.1 hdeg
    exact ⟨j, hj0, by omega, hpos⟩

theorem pow_mul_vol_le {n : ℕ} {c : Cert} (hc : certOK n c = true) :
    2 ^ c.k0 * vol n ≤ 2 ^ n := by
  simp only [certOK, Bool.and_eq_true, decide_eq_true_eq] at hc
  exact hc.1.2

end DegenerateHammingTwo

open DegenerateHammingTwo in
/-- **Nemec–Tansuwannont, Corollary 1 (arXiv:2306.00048), at `t = 2`, for `n ≤ 59`.** A
stabilizer code on `n ≤ 59` qubits with distance at least `5` that has a nonidentity element of
weight at most `4` satisfies `2 ^ (k + 1) * ∑_{i ≤ 2} 3 ^ i * (n - 4 choose i) ≤ 2 ^ n`, that is
`k ≤ n - 1 - log₂ ∑_{i ≤ 2} 3 ^ i (n - 4 choose i)`, their eq. (18). The source proves it for
`n ≥ 60`; that part is not formalized. -/
theorem degenerate_hamming_two_of_card_le_59 (S : StabCode ι) (hn : Fintype.card ι ≤ 59)
    (hd : S.DistGE 5) (hdeg : S.IsDegenerateFor 2) :
    2 ^ (S.numLogical + 1) * ∑ i ∈ range 3, 3 ^ i * (Fintype.card ι - 4).choose i ≤
      2 ^ Fintype.card ι := by
  change 2 ^ (S.numLogical + 1) * vol (Fintype.card ι) ≤ 2 ^ Fintype.card ι
  by_cases hsmall : Fintype.card ι ≤ 10
  · have hk : S.numLogical = 0 := by
      by_contra hk
      have := rains_odd 2 (by norm_num) (by norm_num) S (by omega) hd
      omega
    have hn1 : 1 ≤ Fintype.card ι := by
      obtain ⟨j, hj0, -, hpos⟩ := isDegenerateFor_iff_exists_weightCount_pos.1 hdeg
      by_contra h
      have := S.weightCount_eq_zero_of_card_lt (j := j) (by omega)
      omega
    rw [hk]
    generalize Fintype.card ι = n at hsmall hn1
    interval_cases n <;> decide
  · by_contra hlt
    have hc := certOK_cert (n := Fintype.card ι) (by omega) hn
    have hk0 : (cert (Fintype.card ι)).k0 ≤ S.numLogical := by
      by_contra h
      have h1 : 2 ^ (S.numLogical + 1) ≤ 2 ^ (cert (Fintype.card ι)).k0 :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2 := pow_mul_vol_le hc
      exact hlt (le_trans (Nat.mul_le_mul_right _ h1) h2)
    obtain ⟨T, hT, hTd, hTdeg⟩ := exists_numLogical_eq_of_le S hd hdeg hk0
    exact not_distGE_five_of_certOK T hc hT hTdeg hTd

end StabCode
