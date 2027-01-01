/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LocalDecoder.SweepingMachine.Environment.CharKernel
import FTQCLean.FT.LocalDecoder.SweepingMachine.Environment.HistoryBound
import FTQCLean.FT.Hamiltonian.BosonicBath.VacuumRealization
import FTQCLean.FT.Hamiltonian.FaultPaths.UnionCover

/-!
# The two-sided expansion of the state with the vacuum kernel

At a fixed classical field, the state of the data qubits with the vacuum kernel is
`∑_{S, Φ, Φ'} Y(S, Φ, Φ')`: the sets `S` of edges of the expansion `∏_e (1 + E_e)` of the kernel,
and the fault paths `Φ` of the ket and `Φ'` of the bra
(`docs/research/baths/noncommuting_bath_proof.md`, Lemma 4). Every term is a combination of pairs of
noisy circuits with their faults in `loc S ∪ Φ ∪ Φ'` and the forced locations (`Y_mem_twoSpan`). The
sums over the terms with `loc S ⊇ Q₁`, `Φ ⊇ Q₂`, `Φ' ⊇ Q₃` have trace norm at most
`(q_v e^{q_v²})^#Q₁ p^#Q₂ p^#Q₃` (`traceNorm_Ysum_le`, Lemmas 5 and 6), so the sums over the terms
whose locations cover `Q` have trace norm at most `((1 + q_v e^{q_v²}) (1 + p)² − 1)^#Q` (Lemma 7).
-/

open Finset Matrix Complex HistoryState
open scoped InnerProductSpace Matrix.Norms.L2Operator

namespace HistoryState

variable {α : Type*}

theorem gammaForm_add_right (Γ : FreeMonoid α → FreeMonoid α → ℂ) (a' a b : Hist α) :
    gammaForm Γ a' (a + b) = gammaForm Γ a' a + gammaForm Γ a' b := by
  unfold gammaForm
  rw [← Finsupp.sum_add]
  refine Finsupp.sum_congr fun w' _ => ?_
  rw [MonoidAlgebra.coeff_add, Finsupp.sum_add_index' (fun _ => by ring) fun _ _ _ => by ring]

theorem gammaForm_add_left (Γ : FreeMonoid α → FreeMonoid α → ℂ) (a' b' a : Hist α) :
    gammaForm Γ (a' + b') a = gammaForm Γ a' a + gammaForm Γ b' a := by
  unfold gammaForm
  rw [MonoidAlgebra.coeff_add, Finsupp.sum_add_index' (fun _ => by simp) fun _ _ _ => by
    rw [← Finsupp.sum_add]
    exact Finsupp.sum_congr fun _ _ => by rw [star_add]; ring]

theorem gammaForm_zero_right (Γ : FreeMonoid α → FreeMonoid α → ℂ) (a' : Hist α) :
    gammaForm Γ a' 0 = 0 := by
  simp [gammaForm]

theorem gammaForm_zero_left (Γ : FreeMonoid α → FreeMonoid α → ℂ) (a : Hist α) :
    gammaForm Γ 0 a = 0 := by
  simp [gammaForm]

theorem gammaForm_kernel_add (Γ Γ' : FreeMonoid α → FreeMonoid α → ℂ) (a' a : Hist α) :
    gammaForm (fun w w' => Γ w w' + Γ' w w') a' a = gammaForm Γ a' a + gammaForm Γ' a' a := by
  unfold gammaForm
  rw [← Finsupp.sum_add]
  refine Finsupp.sum_congr fun w' _ => ?_
  rw [← Finsupp.sum_add]
  exact Finsupp.sum_congr fun w _ => by ring

theorem gammaForm_kernel_smul (c : ℂ) (Γ : FreeMonoid α → FreeMonoid α → ℂ) (a' a : Hist α) :
    gammaForm (fun w w' => c * Γ w w') a' a = c * gammaForm Γ a' a := by
  unfold gammaForm
  simp only [Finsupp.sum, mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem gammaForm_kernel_zero (a' a : Hist α) : gammaForm (fun _ _ => 0) a' a = 0 := by
  simp [gammaForm]

variable {K N M : Type*} [Fintype K] [Fintype M]

theorem pairHist_kernel_add (Γ Γ' : FreeMonoid α → FreeMonoid α → ℂ)
    (A A' : K → Matrix N M (Hist α)) (v : M → ℂ) :
    pairHist (fun w w' => Γ w w' + Γ' w w') A A' v = pairHist Γ A A' v + pairHist Γ' A A' v := by
  ext y y'
  simp only [pairHist, Matrix.add_apply, Matrix.sum_apply, of_apply, gammaForm_kernel_add,
    mul_add, sum_add_distrib]

theorem pairHist_kernel_smul (c : ℂ) (Γ : FreeMonoid α → FreeMonoid α → ℂ)
    (A A' : K → Matrix N M (Hist α)) (v : M → ℂ) :
    pairHist (fun w w' => c * Γ w w') A A' v = c • pairHist Γ A A' v := by
  ext y y'
  simp only [pairHist, Matrix.smul_apply, Matrix.sum_apply, of_apply, gammaForm_kernel_smul,
    smul_eq_mul, mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem pairHist_kernel_sum {ι : Type*} (s : Finset ι) (Γ : ι → FreeMonoid α → FreeMonoid α → ℂ)
    (A A' : K → Matrix N M (Hist α)) (v : M → ℂ) :
    pairHist (fun w w' => ∑ i ∈ s, Γ i w w') A A' v = ∑ i ∈ s, pairHist (Γ i) A A' v := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    ext y y'
    simp [pairHist, gammaForm_kernel_zero]
  | insert i s hi ih =>
    simp only [sum_insert hi]
    rw [pairHist_kernel_add, ih]

theorem pairHist_add_left (Γ : FreeMonoid α → FreeMonoid α → ℂ)
    (A B A' : K → Matrix N M (Hist α)) (v : M → ℂ) :
    pairHist Γ (A + B) A' v = pairHist Γ A A' v + pairHist Γ B A' v := by
  ext y y'
  simp only [pairHist, Matrix.add_apply, Matrix.sum_apply, of_apply, Pi.add_apply,
    gammaForm_add_right, mul_add, sum_add_distrib]

theorem pairHist_add_right (Γ : FreeMonoid α → FreeMonoid α → ℂ)
    (A A' B' : K → Matrix N M (Hist α)) (v : M → ℂ) :
    pairHist Γ A (A' + B') v = pairHist Γ A A' v + pairHist Γ A B' v := by
  ext y y'
  simp only [pairHist, Matrix.add_apply, Matrix.sum_apply, of_apply, Pi.add_apply,
    gammaForm_add_left, mul_add, sum_add_distrib]

theorem pairHist_sum_left {ι : Type*} (s : Finset ι) (Γ : FreeMonoid α → FreeMonoid α → ℂ)
    (A : ι → K → Matrix N M (Hist α)) (A' : K → Matrix N M (Hist α)) (v : M → ℂ) :
    pairHist Γ (fun k => ∑ i ∈ s, A i k) A' v = ∑ i ∈ s, pairHist Γ (A i) A' v := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    ext y y'
    simp [pairHist, gammaForm_zero_right]
  | insert i s hi ih =>
    simp only [sum_insert hi]
    rw [show (fun k => A i k + ∑ j ∈ s, A j k) = A i + fun k => ∑ j ∈ s, A j k from rfl,
      pairHist_add_left, ih]

theorem pairHist_sum_right {ι : Type*} (s : Finset ι) (Γ : FreeMonoid α → FreeMonoid α → ℂ)
    (A : K → Matrix N M (Hist α)) (A' : ι → K → Matrix N M (Hist α)) (v : M → ℂ) :
    pairHist Γ A (fun k => ∑ i ∈ s, A' i k) v = ∑ i ∈ s, pairHist Γ A (A' i) v := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    ext y y'
    simp [pairHist, gammaForm_zero_left]
  | insert i s hi ih =>
    simp only [sum_insert hi]
    rw [show (fun k => A' i k + ∑ j ∈ s, A' j k) = A' i + fun k => ∑ j ∈ s, A' j k from rfl,
      pairHist_add_right, ih]

end HistoryState

namespace LocalDecoder.Sweep.Circuit

open Torus Memory Memory.Invariant WeylDephasing
open Toric.Extraction (Anc Bits Slot)

variable {L T : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The factor `E_e = e^{u_e} − 1` of an edge as a kernel on words. -/
noncomputable def edgeK (f : Fin T × Slot L → H) (e : Finset (Fin T × Slot L))
    (w w' : FreeMonoid (Letter L T)) : ℂ :=
  cexp (edgeExp f e (bitsOf w) (bitsOf w')) - 1

/-- **The vacuum kernel is the sum over the sets of edges** of the products of their factors. -/
theorem vacKernel_eq_sum (f : Fin T × Slot L → H) {w w' : FreeMonoid (Letter L T)}
    (hw : IsCanon w) (hw' : IsCanon w') :
    vacKernel (letterCoupling f) w w' = ∑ S ∈ (edges L T).powerset, ∏ e ∈ S, edgeK f e w w' := by
  rw [vacKernel_edges f hw hw', ← prod_one_add]
  exact prod_congr rfl fun e _ => by rw [edgeK]; ring

/-- **The sum over the sets of edges that cover `Q`** is the kernel of the covering sets of the
edges touching `Q` times the vacuum kernel of the couplings with those of `Q` set to `0`. -/
theorem sum_cover_eq (f : Fin T × Slot L → H) (Q : Finset (Fin T × Slot L))
    {w w' : FreeMonoid (Letter L T)} (hw : IsCanon w) (hw' : IsCanon w') :
    ∑ S ∈ (edges L T).powerset with Q ⊆ S.biUnion id, ∏ e ∈ S, edgeK f e w w' =
      coverKernel f Q w w' * vacKernel (letterCoupling (restrictTo f Q)) w w' := by
  classical
  set A := touchEdges (L := L) (T := T) Q
  set B := (edges L T).filter (Disjoint · Q)
  have hAB : A ∪ B = edges L T := by
    rw [union_comm]
    exact filter_union_filter_not_eq _ _
  have hd : Disjoint A B := disjoint_filter_filter_not _ _ _ |>.symm
  rw [vacKernel_restrict f Q hw hw', coverKernel, sum_mul]
  have hB : ∏ e ∈ B, cexp (edgeExp f e (bitsOf w) (bitsOf w')) =
      ∑ S ∈ B.powerset, ∏ e ∈ S, edgeK f e w w' := by
    rw [← prod_one_add]
    exact prod_congr rfl fun e _ => by rw [edgeK]; ring
  rw [hB]
  simp only [mul_sum]
  have h1 := PeriodAmplitudes.sum_powerset_disjoint (Q := ∅) hd (empty_subset _)
    (fun S S' => if Q ⊆ S.biUnion id then (∏ e ∈ S, edgeK f e w w') * ∏ e ∈ S', edgeK f e w w'
      else 0)
  simp only [empty_subset, filter_true_of_mem, empty_inter, implies_true] at h1
  rw [hAB] at h1
  have hS : ∀ S ∈ (edges L T).powerset, (if Q ⊆ S.biUnion id then ∏ e ∈ S, edgeK f e w w' else 0) =
      if Q ⊆ (S ∩ A).biUnion id then (∏ e ∈ S ∩ A, edgeK f e w w') * ∏ e ∈ S ∩ B, edgeK f e w w'
        else 0 := by
    intro S hS
    have e1 : S = S ∩ A ∪ S ∩ B := by
      rw [← inter_union_distrib_left, hAB, inter_eq_left.2 (mem_powerset.1 hS)]
    have hdS : Disjoint (S ∩ A) (S ∩ B) := hd.mono inter_subset_right inter_subset_right
    have hQB : Disjoint Q ((S ∩ B).biUnion id) := by
      refine (Finset.disjoint_biUnion_right _ _ _).2 fun e he => ?_
      exact (mem_filter.1 (mem_inter.1 he).2).2.symm
    have hiff : Q ⊆ S.biUnion id ↔ Q ⊆ (S ∩ A).biUnion id := by
      conv_lhs => rw [e1, union_biUnion]
      constructor
      · intro h x hx
        rcases mem_union.1 (h hx) with h' | h'
        · exact h'
        · exact absurd h' (Finset.disjoint_left.1 hQB hx)
      · exact fun h => h.trans subset_union_left
    rw [← prod_union hdS, ← e1]
    simp only [hiff]
  rw [sum_filter, sum_congr rfl hS, h1, sum_filter]
  refine sum_congr rfl fun S _ => ?_
  split_ifs
  · rfl
  · simp

theorem canon_length {P₀ : Type*} : ∀ {T : ℕ} (φ : Fin T → P₀), (canon φ).length = 6 * T
  | 0, _ => rfl
  | _ + 1, φ => by
    rw [canon, List.length_append, canon_length]
    simp [roundSeq]
    ring

/-- A word of the circuit, as a list of letters of periods `k < 6`. -/
def finLetter (a : Fin T × Fin 6 × (Slot L → Bool)) : Letter L T := (a.1, a.2.1.val, a.2.2)

theorem finLetter_injective : Function.Injective (finLetter (L := L) (T := T)) := by
  rintro ⟨t, k, τ⟩ ⟨t', k', τ'⟩ h
  simp only [finLetter, Prod.mk.injEq] at h
  obtain ⟨rfl, h, rfl⟩ := h
  rw [Fin.ext h]

theorem exists_list_of_canon {w : FreeMonoid (Letter L T)} (hw : IsCanon w) :
    ∃ ls : List (Fin T × Fin 6 × (Slot L → Bool)), ls.length ≤ 6 * T ∧
      w = FreeMonoid.ofList (ls.map finLetter) := by
  refine ⟨w.toList.attach.map fun a => (a.val.1, ⟨a.val.2.1, canon_lt hw a.property⟩,
    a.val.2.2), ?_, ?_⟩
  · rw [List.length_map, List.length_attach]
    have h := congrArg List.length hw
    rw [List.length_map, canon_length] at h
    exact h.le
  · rw [List.map_map]
    have e : (finLetter ∘ fun a : {x // x ∈ w.toList} => ((a.val.1, ⟨a.val.2.1,
        canon_lt hw a.property⟩, a.val.2.2) : Fin T × Fin 6 × (Slot L → Bool))) = Subtype.val :=
      funext fun a => rfl
    rw [e, List.attach_map_subtype_val, FreeMonoid.ofList_toList]

theorem vacKernel_one (g : Letter L T → H) : vacKernel g 1 1 = 1 := by
  simp [vacKernel, wordPhase, wordSum]

/-- **A realization of the vacuum kernel on the words of the circuit** by unitary letters on a
finite-dimensional space and a unit vector (`VacuumRealization.lean`). -/
theorem exists_realization (g : Letter L T → H) :
    ∃ (d : ℕ) (ρ : Letter L T → Matrix (Fin d) (Fin d) ℂ) (Ω : Fin d → ℂ),
      (∀ a, ρ a ∈ unitary (Matrix (Fin d) (Fin d) ℂ)) ∧ star Ω ⬝ᵥ Ω = 1 ∧
      ∀ w w', IsCanon w → IsCanon w' → vacKernel g w w' =
        star (letterEv ρ (MonoidAlgebra.of ℂ _ w') *ᵥ Ω) ⬝ᵥ
          (letterEv ρ (MonoidAlgebra.of ℂ _ w) *ᵥ Ω) := by
  obtain ⟨d, ρ, Ω, hρ, h⟩ := exists_vac_realization finLetter finLetter_injective g (6 * T)
  refine ⟨d, ρ, Ω, hρ, ?_, fun w w' hw hw' => ?_⟩
  · have h0 := h [] [] (Nat.zero_le _) (Nat.zero_le _)
    simp only [List.map_nil, FreeMonoid.ofList_nil, vacKernel_one] at h0
    rw [← h0, realKernel, map_one, map_one, one_mulVec]
  · obtain ⟨ls, hls, rfl⟩ := exists_list_of_canon hw
    obtain ⟨ls', hls', rfl⟩ := exists_list_of_canon hw'
    exact (h ls ls' hls hls').symm

theorem letterEv_smul_of {α : Type*} {E : Type} [Fintype E] [DecidableEq E] (c : α → ℂ)
    (ρ : α → Matrix E E ℂ) (w : FreeMonoid α) :
    letterEv (fun a => c a • ρ a) (MonoidAlgebra.of ℂ _ w) =
      FreeMonoid.lift c w • letterEv ρ (MonoidAlgebra.of ℂ _ w) := by
  induction w using FreeMonoid.inductionOn' with
  | one => rw [map_one, map_one, map_one, map_one, one_smul]
  | of_mul a w ih =>
    rw [map_mul, map_mul, map_mul, map_mul, ih, letterEv_of, letterEv_of, FreeMonoid.lift_eval_of,
      smul_mul_smul_comm]

theorem smul_mem_unitary {E : Type} [Fintype E] [DecidableEq E] {c : ℂ}
    (hc : star c * c = 1) {U : Matrix E E ℂ} (hU : U ∈ unitary (Matrix E E ℂ)) :
    c • U ∈ unitary (Matrix E E ℂ) := by
  have h1 := (Unitary.mem_iff.1 hU).1
  have h2 := (Unitary.mem_iff.1 hU).2
  have hc' : c * star c = 1 := by rw [mul_comm]; exact hc
  refine Unitary.mem_iff.2 ⟨?_, ?_⟩
  · rw [star_smul, smul_mul_smul_comm, h1, hc, one_smul]
  · rw [star_smul, smul_mul_smul_comm, h2, hc', one_smul]

theorem star_lift_monoChar {w : FreeMonoid (Letter L T)} (hw : IsCanon w)
    (D : Finset (Fin T × Slot L)) :
    star (FreeMonoid.lift (monoChar D) w) = FreeMonoid.lift (monoChar D) w := by
  rw [lift_monoChar (canon_distinct hw), star_prod]
  exact prod_congr rfl fun l _ => by cases bitsOf w l <;> simp [F2.boolSign]

theorem red_sum_smul {N ι : Type} (s : Finset ι) (c : ι → ℂ)
    (X : ι → Matrix (N × Unit) (N × Unit) ℂ) :
    red (∑ i ∈ s, c i • X i) = ∑ i ∈ s, c i • red (X i) := by
  ext y y'
  simp [red, Matrix.sum_apply]

theorem monoChar_real (C : Finset (Fin T × Slot L)) (a : Letter L T) :
    star (monoChar C a) = monoChar C a ∧ monoChar C a * monoChar C a = 1 := by
  refine ⟨?_, monoChar_mul_self C a⟩
  rw [monoChar, star_prod]
  exact prod_congr rfl fun s _ => by cases a.2.2 s <;> simp [F2.boolSign]

variable [NeZero L]

/-- **The sums over the paths containing `Q₂` and `Q₃`, with a combination of sign characters
times the vacuum kernel of the couplings with those of `Q₁` set to `0`, have trace norm at most
`τ p^#Q₂ p^#Q₃`** (`docs/research/baths/noncommuting_bath_proof.md`, Lemmas 5 and 7). -/
theorem traceNorm_charPairs_le {B : Type} (M : InvariantMachine 2 B) (ℓ : ℕ) {p : ℝ}
    {F G : Fin T → Finset (Slot L)} (N : (t : Fin T) → InsPeriodNoise L Unit p (F t) (G t))
    {U : Finset (Fin T × Slot L)} {τ : ℝ}
    {K : FreeMonoid (Letter L T) → FreeMonoid (Letter L T) → ℂ} (hK : CharBounded U τ K)
    (f : Fin T × Slot L → H) (Q₁ : Finset (Fin T × Slot L)) {Q₂ Q₃ : Finset (Fin T × Slot L)}
    (hQ₂ : Q₂ ⊆ univ \ forcedLocs F) (hQ₃ : Q₃ ⊆ univ \ forcedLocs F)
    (ψ : (Toric.Edge L → F2) → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1) :
    rectangularTraceNorm (red (pairHist (fun w w' => K w w' *
      vacKernel (letterCoupling (restrictTo f Q₁)) w w') (corrPaths M ℓ N Q₂)
        (corrPaths M ℓ N Q₃) (withBath ψ fun _ => 1))) ≤ τ * (p ^ #Q₂ * p ^ #Q₃) := by
  obtain ⟨d, ρ, Ω, hρ, hΩ, hreal⟩ := exists_realization (letterCoupling (restrictTo f Q₁))
  obtain ⟨ι, _, t, D, D', -, ht, hKe⟩ := hK
  set φ : ι → Letter L T → Matrix (Fin d) (Fin d) ℂ := fun i a => monoChar (D i) a • ρ a
  set φ' : ι → Letter L T → Matrix (Fin d) (Fin d) ℂ := fun i a => monoChar (D' i) a • ρ a
  have hφ : ∀ (C : Finset (Fin T × Slot L)) a, monoChar C a • ρ a ∈
      unitary (Matrix (Fin d) (Fin d) ℂ) := fun C a =>
    smul_mem_unitary (by rw [(monoChar_real C a).1]; exact (monoChar_real C a).2) (hρ a)
  set Γ : ι → FreeMonoid (Letter L T) → FreeMonoid (Letter L T) → ℂ := fun i w w' =>
    star (letterEv (φ' i) (MonoidAlgebra.of ℂ _ w') *ᵥ Ω) ⬝ᵥ
      (letterEv (φ i) (MonoidAlgebra.of ℂ _ w) *ᵥ Ω)
  have hker : ∀ w w', w.toList.map letterPer = canon (fun t : Fin T => t) →
      w'.toList.map letterPer = canon (fun t : Fin T => t) →
      K w w' * vacKernel (letterCoupling (restrictTo f Q₁)) w w' = ∑ i, t i * Γ i w w' := by
    intro w w' hw hw'
    rw [hKe w w' hw hw', hreal w w' hw hw', sum_mul]
    refine sum_congr rfl fun i _ => ?_
    simp only [Γ, φ, φ', letterEv_smul_of, smul_mulVec, star_smul, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, star_lift_monoChar hw']
    ring
  rw [pairHist_congr (fun rs => msupp_corrPaths M ℓ N Q₂ rs)
    (fun rs => msupp_corrPaths M ℓ N Q₃ rs) hker, pairHist_kernel_sum]
  simp only [pairHist_kernel_smul]
  rw [red_sum_smul]
  refine (rectangularTraceNorm_sum_smul_le _ _ _).trans ?_
  have hb : ∀ i, rectangularTraceNorm (red (pairHist (Γ i) (corrPaths M ℓ N Q₂)
      (corrPaths M ℓ N Q₃) (withBath ψ fun _ => 1))) ≤ p ^ #Q₂ * p ^ #Q₃ := fun i =>
    traceNorm_corrPairs_le M ℓ N (φ i) (φ' i) (fun a => hφ _ a) (fun a => hφ _ a) Ω hΩ
      (fun _ _ _ _ => rfl) hQ₂ hQ₃ ψ hψ
  have h0 : 0 ≤ p ^ #Q₂ * p ^ #Q₃ := mul_nonneg (nsq_realVec_le M ℓ N ρ hρ Ω hΩ hQ₂ ψ hψ).1
    (nsq_realVec_le M ℓ N ρ hρ Ω hΩ hQ₃ ψ hψ).1
  refine (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hb i) (norm_nonneg _)).trans ?_
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right ht h0

/-- The components of the fault paths of the circuit of histories, after the correction. -/
noncomputable def paths {B : Type} (M : InvariantMachine 2 B) (ℓ : ℕ) {p : ℝ}
    {F G : Fin T → Finset (Slot L)} (N : (t : Fin T) → InsPeriodNoise L Unit p (F t) (G t))
    (Φ : Finset (Fin T × Slot L)) (rs : Fin (T + 1) → Anc L → F2) :
    Matrix ((Toric.Edge L → F2) × Unit) ((Toric.Edge L → F2) × Unit) (Hist (Letter L T)) :=
  ideal (R := Hist (Letter L T)) (Pauli.toMatrix (correction M ℓ T (List.ofFn rs))) *
    histPaths N Φ rs

/-- **The terms of the two-sided expansion**: a set `S` of edges, the fault paths `Φ` of the ket
and `Φ'` of the bra (`docs/research/baths/noncommuting_bath_proof.md`, Lemma 4). -/
noncomputable def Yterm {B : Type} (M : InvariantMachine 2 B) (ℓ : ℕ) {p : ℝ}
    {F G : Fin T → Finset (Slot L)} (N : (t : Fin T) → InsPeriodNoise L Unit p (F t) (G t))
    (f : Fin T × Slot L → H) (ψ : (Toric.Edge L → F2) → ℂ)
    (i : Finset (Finset (Fin T × Slot L)) × Finset (Fin T × Slot L) × Finset (Fin T × Slot L)) :
    Matrix (Toric.Edge L → F2) (Toric.Edge L → F2) ℂ :=
  if i.1 ⊆ edges L T ∧ i.2.1 ⊆ univ \ forcedLocs F ∧ i.2.2 ⊆ univ \ forcedLocs F then
    red (pairHist (fun w w' => ∏ e ∈ i.1, edgeK f e w w') (paths M ℓ N i.2.1) (paths M ℓ N i.2.2)
      (withBath ψ fun _ => 1))
  else 0

theorem red_sum {N ι : Type} (s : Finset ι) (X : ι → Matrix (N × Unit) (N × Unit) ℂ) :
    red (∑ i ∈ s, X i) = ∑ i ∈ s, red (X i) := by
  ext y y'
  simp [red, Matrix.sum_apply]

theorem sum_triple {α β γ V : Type*} [Fintype α] [Fintype β] [Fintype γ] [DecidableEq α]
    [DecidableEq β] [DecidableEq γ] [AddCommMonoid V] (sA : Finset α) (sB : Finset β)
    (sC : Finset γ) (g : α × β × γ → V) :
    ∑ i ∈ univ.filter (fun i : α × β × γ => i.1 ∈ sA ∧ i.2.1 ∈ sB ∧ i.2.2 ∈ sC), g i =
      ∑ a ∈ sA, ∑ b ∈ sB, ∑ c ∈ sC, g (a, b, c) := by
  have e : univ.filter (fun i : α × β × γ => i.1 ∈ sA ∧ i.2.1 ∈ sB ∧ i.2.2 ∈ sC) =
      sA ×ˢ sB ×ˢ sC := by
    ext i
    simp
  rw [e, sum_product]
  exact sum_congr rfl fun a _ => sum_product _ _ _

/-- **The sums of the terms over the sets of edges covering `Q₁` and the paths containing `Q₂`
and `Q₃`.** -/
theorem sum_Yterm {B : Type} (M : InvariantMachine 2 B) (ℓ : ℕ) {p : ℝ}
    {F G : Fin T → Finset (Slot L)} (N : (t : Fin T) → InsPeriodNoise L Unit p (F t) (G t))
    (f : Fin T × Slot L → H) (ψ : (Toric.Edge L → F2) → ℂ) (Q₁ Q₂ Q₃ : Finset (Fin T × Slot L)) :
    ∑ i ∈ univ.filter (fun i : Finset (Finset (Fin T × Slot L)) × Finset (Fin T × Slot L) ×
        Finset (Fin T × Slot L) => Q₁ ⊆ i.1.biUnion id ∧ Q₂ ⊆ i.2.1 ∧ Q₃ ⊆ i.2.2),
      Yterm M ℓ N f ψ i =
    red (pairHist (fun w w' => coverKernel f Q₁ w w' *
      vacKernel (letterCoupling (restrictTo f Q₁)) w w') (corrPaths M ℓ N Q₂)
        (corrPaths M ℓ N Q₃) (withBath ψ fun _ => 1)) := by
  classical
  set A := univ \ forcedLocs F
  have hY : ∑ i ∈ univ.filter (fun i : Finset (Finset (Fin T × Slot L)) ×
      Finset (Fin T × Slot L) × Finset (Fin T × Slot L) =>
        Q₁ ⊆ i.1.biUnion id ∧ Q₂ ⊆ i.2.1 ∧ Q₃ ⊆ i.2.2), Yterm M ℓ N f ψ i =
      ∑ i ∈ univ.filter (fun i : Finset (Finset (Fin T × Slot L)) × Finset (Fin T × Slot L) ×
        Finset (Fin T × Slot L) => i.1 ∈ (edges L T).powerset.filter (Q₁ ⊆ ·.biUnion id) ∧
          i.2.1 ∈ A.powerset.filter (Q₂ ⊆ ·) ∧ i.2.2 ∈ A.powerset.filter (Q₃ ⊆ ·)),
        red (pairHist (fun w w' => ∏ e ∈ i.1, edgeK f e w w') (paths M ℓ N i.2.1)
          (paths M ℓ N i.2.2) (withBath ψ fun _ => 1)) := by
    rw [sum_filter, sum_filter]
    refine sum_congr rfl fun i _ => ?_
    simp only [Yterm, mem_filter, mem_powerset]
    by_cases h1 : i.1 ⊆ edges L T <;> by_cases h2 : i.2.1 ⊆ A <;> by_cases h3 : i.2.2 ⊆ A <;>
      by_cases h4 : Q₁ ⊆ i.1.biUnion id <;> by_cases h5 : Q₂ ⊆ i.2.1 <;>
      by_cases h6 : Q₃ ⊆ i.2.2 <;> simp [h1, h2, h3, h4, h5, h6, A]
  rw [hY, sum_triple]
  have hc : ∀ (Q : Finset (Fin T × Slot L)), corrPaths M ℓ N Q =
      fun rs => ∑ Φ ∈ A.powerset.filter (Q ⊆ ·), paths M ℓ N Φ rs := fun Q => by
    funext rs
    rw [corrPaths, Matrix.mul_sum]
    rfl
  have hk : ∀ w w' : FreeMonoid (Letter L T),
      w.toList.map letterPer = canon (fun t : Fin T => t) →
      w'.toList.map letterPer = canon (fun t : Fin T => t) →
      coverKernel f Q₁ w w' * vacKernel (letterCoupling (restrictTo f Q₁)) w w' =
        ∑ S ∈ (edges L T).powerset.filter (Q₁ ⊆ ·.biUnion id), ∏ e ∈ S, edgeK f e w w' :=
    fun w w' hw hw' => (sum_cover_eq f Q₁ hw hw').symm
  rw [pairHist_congr (fun rs => msupp_corrPaths M ℓ N Q₂ rs)
    (fun rs => msupp_corrPaths M ℓ N Q₃ rs) hk, pairHist_kernel_sum, hc, hc]
  simp only [pairHist_sum_left, pairHist_sum_right, red_sum]
  exact sum_congr rfl fun S _ => sum_comm

/-- The locations of a term: those of the edges, of the ket and of the bra. -/
def locs (i : Finset (Finset (Fin T × Slot L)) × Finset (Fin T × Slot L) ×
    Finset (Fin T × Slot L)) : Fin 3 → Finset (Fin T × Slot L) :=
  ![i.1.biUnion id, i.2.1, i.2.2]

/-- **The sums of the terms whose locations cover `Q`** have trace norm at most
`((1 + q_v e^{q_v²}) (1 + p)² − 1)^#Q` (`docs/research/baths/noncommuting_bath_proof.md`, Lemma 7).
-/
theorem traceNorm_cover_le {B : Type} (M : InvariantMachine 2 B) (ℓ : ℕ) {p : ℝ}
    {F G : Fin T → Finset (Slot L)} (N : (t : Fin T) → InsPeriodNoise L Unit p (F t) (G t))
    (f : Fin T × Slot L → H) {qv : ℝ} (hqv0 : 0 ≤ qv) (hqv1 : qv ≤ 1)
    (hf : ∀ x, 160 * ∑ m, ‖⟪f x, f m⟫_ℂ‖ ≤ qv ^ 2) (ψ : (Toric.Edge L → F2) → ℂ)
    (hψ : star ψ ⬝ᵥ ψ = 1) {Q : Finset (Fin T × Slot L)} (hQ : Q ⊆ univ \ forcedLocs F) :
    rectangularTraceNorm (∑ i ∈ univ.filter fun i => Q ⊆ univ.biUnion (locs i),
      Yterm M ℓ N f ψ i) ≤ ((1 + qv * Real.exp (qv ^ 2)) * (1 + p) * (1 + p) - 1) ^ #Q := by
  classical
  apply rectangularTraceNorm_le_of_forall_contraction
  intro U hU
  rw [conjTranspose_sum, Matrix.sum_mul, trace_sum]
  have h := UnionCover.norm_sum_cover_le (fun j i => locs i j)
    (fun i => ((Yterm M ℓ N f ψ i)ᴴ * U).trace) ![qv * Real.exp (qv ^ 2), p, p]
    (univ \ forcedLocs F) ?_ hQ
  · simpa [Fin.prod_univ_three, mul_assoc] using h
  intro Qs hQs
  have e1 : (univ.filter fun i : Finset (Finset (Fin T × Slot L)) × Finset (Fin T × Slot L) ×
      Finset (Fin T × Slot L) => ∀ j, Qs j ⊆ locs i j) = univ.filter fun i =>
        Qs 0 ⊆ i.1.biUnion id ∧ Qs 1 ⊆ i.2.1 ∧ Qs 2 ⊆ i.2.2 := by
    refine filter_congr fun i _ => ?_
    simp [Fin.forall_fin_succ, locs]
  rw [e1, ← trace_sum, ← Matrix.sum_mul, ← conjTranspose_sum, sum_Yterm]
  refine (norm_trace_mul_le_l2_opNorm_mul_rectangularTraceNorm _ _).trans ?_
  rw [rectangularTraceNorm_conjTranspose]
  have hb := traceNorm_charPairs_le M ℓ N (charBounded_cover f hqv0 hqv1 hf (Qs 0)) f (Qs 0)
    (hQs 1) (hQs 2) ψ hψ
  have h0 := rectangularTraceNorm_nonneg (red (pairHist (fun w w' => coverKernel f (Qs 0) w w' *
      vacKernel (letterCoupling (restrictTo f (Qs 0))) w w') (corrPaths M ℓ N (Qs 1))
        (corrPaths M ℓ N (Qs 2)) (withBath ψ fun _ => 1)))
  simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons]
  rw [mul_assoc]
  nlinarith

theorem msupp_paths {B : Type} (M : InvariantMachine 2 B) (ℓ : ℕ) {p : ℝ}
    {F G : Fin T → Finset (Slot L)} (N : (t : Fin T) → InsPeriodNoise L Unit p (F t) (G t))
    (Φ : Finset (Fin T × Slot L)) (rs : Fin (T + 1) → Anc L → F2) :
    MSupp letterPer (canon fun t => t) (paths M ℓ N Φ rs) :=
  msupp_mul (ps := []) (msupp_ideal _) (msupp_histPaths N Φ rs)

theorem letterEv_one_of {α : Type*} (w : FreeMonoid α) :
    letterEv (fun _ => (1 : Matrix Unit Unit ℂ)) (MonoidAlgebra.of ℂ _ w) = 1 := by
  induction w using FreeMonoid.inductionOn' with
  | one => rw [map_one, map_one]
  | of_mul a w ih => rw [map_mul, map_mul, ih, letterEv_of, mul_one]

/-- The term of a pair of sign monomials is a state of pairs of noisy circuits with `Z` inserted
at the locations of the monomials. -/
theorem red_monoPairs {B : Type} (M : InvariantMachine 2 B) (ℓ : ℕ) {p : ℝ}
    {F G : Fin T → Finset (Slot L)} (N : (t : Fin T) → InsPeriodNoise L Unit p (F t) (G t))
    (D D' Φ Φ' : Finset (Fin T × Slot L)) (ψ : (Toric.Edge L → F2) → ℂ) :
    red (pairHist (fun w w' => FreeMonoid.lift (monoChar D') w' * FreeMonoid.lift (monoChar D) w)
      (paths M ℓ N Φ) (paths M ℓ N Φ') (withBath ψ fun _ => 1)) =
    pairState (recVec M ℓ ψ (fun _ : Unit => 1)
        fun rs => flat ((histPaths N Φ rs).map (letterEv fun a => monoChar D a • 1)))
      (recVec M ℓ ψ (fun _ : Unit => 1)
        fun rs => flat ((histPaths N Φ' rs).map (letterEv fun a => monoChar D' a • 1))) := by
  set φ : Letter L T → Matrix Unit Unit ℂ := fun a => monoChar D a • 1
  set φ' : Letter L T → Matrix Unit Unit ℂ := fun a => monoChar D' a • 1
  have hk : ∀ w w' : FreeMonoid (Letter L T),
      w.toList.map letterPer = canon (fun t : Fin T => t) →
      w'.toList.map letterPer = canon (fun t : Fin T => t) →
      FreeMonoid.lift (monoChar D') w' * FreeMonoid.lift (monoChar D) w =
        star (letterEv φ' (MonoidAlgebra.of ℂ _ w') *ᵥ fun _ => 1) ⬝ᵥ
          (letterEv φ (MonoidAlgebra.of ℂ _ w) *ᵥ fun _ => 1) := by
    intro w w' _ hw'
    simp only [φ, φ', letterEv_smul_of, letterEv_one_of, smul_mulVec, one_mulVec, star_smul,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, star_lift_monoChar hw']
    simp [dotProduct, mul_comm]
  rw [pairHist_congr (fun rs => msupp_paths M ℓ N Φ rs) (fun rs => msupp_paths M ℓ N Φ' rs) hk,
    pairHist_realized₂]
  have hf : ∀ (C : Finset (Fin T × Slot L)) (Ψ : Finset (Fin T × Slot L)) rs,
      flat ((paths M ℓ N Ψ rs).map (letterEv fun a => monoChar C a • 1)) =
        onSystem Unit (Pauli.toMatrix (correction M ℓ T (List.ofFn rs))) *
          flat ((histPaths N Ψ rs).map (letterEv fun a => monoChar C a • 1)) := by
    intro C Ψ rs
    rw [paths, map_mul_hom, flat_mul, map_ideal_hom, flat_ideal]
  ext y y'
  simp only [red, pairState, Matrix.sum_apply, vecMulVec_apply, Pi.star_apply]
  refine sum_congr rfl fun q _ => ?_
  rw [realVec_eq, realVec_eq, hf, hf]
  rfl

omit [NeZero L] in
/-- The circuit with `Z` inserted at the locations of `D` has its faults in `Φ`, `D` and the
forced locations. -/
theorem faultFamily_mono {p : ℝ} {F G : Fin T → Finset (Slot L)}
    (N : (t : Fin T) → InsPeriodNoise L Unit p (F t) (G t)) (D Φ : Finset (Fin T × Slot L)) :
    FaultFamily Unit (Φ ∪ D ∪ forcedLocs G)
      fun rs => flat ((histPaths N Φ rs).map (letterEv fun a => monoChar D a • 1)) := by
  intro rs
  beta_reduce
  rw [flat_histPaths_mono]
  refine PeriodAmplitudes.faultSpan_mono ?_ ((insPaths_amplitudes _).mem Φ rs)
  intro l hl
  rcases mem_union.1 hl with h | h
  · exact mem_union_left _ (mem_union_left _ (mem_inter.1 h).1)
  · have h1 := (mem_filter.1 h).2
    rcases mem_union.1 h1 with h2 | h2
    · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, h2⟩)
    · exact mem_union_left _ (mem_union_right _ (mem_filter.1 h2).2.1)

/-- **Every term of the two-sided expansion is a combination of pairs of noisy circuits with
their faults in its locations and the forced locations** (`docs/research/
noncommuting_bath_proof.md`, Lemma 4). -/
theorem Yterm_mem {B : Type} (M : InvariantMachine 2 B) (ℓ : ℕ) {p : ℝ}
    {F G : Fin T → Finset (Slot L)} (N : (t : Fin T) → InsPeriodNoise L Unit p (F t) (G t))
    (f : Fin T × Slot L → H) (ψ : (Toric.Edge L → F2) → ℂ)
    (i : Finset (Finset (Fin T × Slot L)) × Finset (Fin T × Slot L) × Finset (Fin T × Slot L)) :
    Yterm M ℓ N f ψ i ∈
      twoSpan M ℓ ψ (fun _ : Unit => 1) (univ.biUnion (locs i) ∪ forcedLocs G) := by
  unfold Yterm
  split_ifs with hi
  swap
  · exact Submodule.zero_mem _
  obtain ⟨ι, _, t, D, D', hD, -, hKe⟩ := charBounded_edgeProd f i.1
  have hk : ∀ w w' : FreeMonoid (Letter L T),
      w.toList.map letterPer = canon (fun t : Fin T => t) →
      w'.toList.map letterPer = canon (fun t : Fin T => t) →
      ∏ e ∈ i.1, edgeK f e w w' = ∑ j, t j * (FreeMonoid.lift (monoChar (D' j)) w' *
        FreeMonoid.lift (monoChar (D j)) w) := by
    intro w w' hw hw'
    exact (hKe w w' hw hw').trans (sum_congr rfl fun j _ => by ring)
  rw [pairHist_congr (fun rs => msupp_paths M ℓ N i.2.1 rs)
    (fun rs => msupp_paths M ℓ N i.2.2 rs) hk, pairHist_kernel_sum]
  simp only [pairHist_kernel_smul]
  rw [red_sum_smul]
  refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
  rw [red_monoPairs]
  have hsub : ∀ (C Φ : Finset (Fin T × Slot L)), C ⊆ i.1.biUnion id →
      Φ ⊆ univ.biUnion (locs i) → Φ ∪ C ∪ forcedLocs G ⊆ univ.biUnion (locs i) ∪ forcedLocs G := by
    intro C Φ hC hΦ
    refine union_subset_union (union_subset hΦ (hC.trans ?_)) subset_rfl
    exact subset_biUnion_of_mem (locs i) (mem_univ (0 : Fin 3))
  refine Submodule.subset_span ⟨_, _, fun rs => PeriodAmplitudes.faultSpan_mono
    (hsub _ _ (hD j).1 ?_) (faultFamily_mono N (D j) i.2.1 rs), fun rs =>
    PeriodAmplitudes.faultSpan_mono (hsub _ _ (hD j).2 ?_) (faultFamily_mono N (D' j) i.2.2 rs),
    rfl⟩
  · exact subset_biUnion_of_mem (locs i) (mem_univ (1 : Fin 3))
  · exact subset_biUnion_of_mem (locs i) (mem_univ (2 : Fin 3))

end LocalDecoder.Sweep.Circuit
