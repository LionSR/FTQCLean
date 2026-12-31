/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Assumptions.DiagonalCircuitECPlaced

/-!
# The good part of the memory extended rectangle under coherent dephasing faults

The Hilbert-space meaning of the good part (part (c2) of
`docs/research/biased-hamiltonian-plan.md`) for the memory extended rectangle of the phase code
built from `|+⟩` preparations, `CZ` and `X` measurements (`PhaseCodeThreshold.ExRec.mem`).

In the expansion of the noisy circuit into fault paths (Aliferis–Preskill, arXiv:0710.1301,
Section 4; `BiasedHam.location_decomposition`), the operator of a location splits as
`V_l = G_l + D_l + O_l`, with `G_l + D_l` block diagonal in the computational basis of the
location's qubits for the `CZ` and wait locations. A good fault path (at most `t` dephasing
faults, no other fault) replaces each location by `G_l` or `D_l`. Its run is the run of the
diagonal circuit with a fault `T l` diagonal on the qubits of each location (`hloc`), acting on
the bath only at the ideal locations (`hid`), at most `t` locations being faulty.

**Scope.** Faults at the `|+⟩` preparations and at the `X` measurements enter here as faults
diagonal on the ancilla, before its first step or before its measurement. This is justified by
`BiasedHam.exists_mul_plusProj` and `BiasedHam.exists_plusProj_mul` (on `|+⟩`, and before `⟨±|`,
any operator acts as one of the form `1 ⊗ A + Z ⊗ B`), which are cited, not composed here: the
circuit model takes the preparations as part of the input state. Only the records are described,
not the output state passed on (part (c3)). The good part is the sum of the runs of the good fault
paths; its failure probability bound (`≤ κ²`, with `q ~ T‖H‖` in the role of `√ε`) is part (c1)
(`BiasedHam.norm_sum_isBad_pathOp_le`), not this file.

## Main statements

* `DiagCirc.exists_rho_of_placement`: coherent faults at placed locations reduce to phase faults
  of the record theorems.
* `DiagCirc.MemQ.coherent_mem`: a good fault path of the memory extended rectangle gives a nonzero
  branch only on records whose decoded outcomes are those of an ideal record.
-/

open Finset PhaseCodeThreshold

namespace DiagCirc

variable {Q : Type*} [Fintype Q] [DecidableEq Q] {H : Type*} [AddCommGroup H] [Module ℂ H]
  {L : Type*} [Fintype L] [DecidableEq L]

theorem toF2_injective : Function.Injective F2.ofBool := by
  intro a b h; cases a <;> cases b <;> simp_all [F2.ofBool]

omit [Fintype Q] [DecidableEq Q] [Fintype L] [DecidableEq L] in
theorem toF2_zl (zc : L → Pat → Q → Bool) (ρ : L → Pat) (q : Q) :
    ∀ ls : List L, F2.ofBool (zl zc ls ρ q) = (ls.map fun l => F2.ofBool (zc l (ρ l) q)).sum
  | [] => by simp [zl, F2.ofBool]
  | l :: ls => by
    rw [List.map_cons, List.sum_cons, ← toF2_zl zc ρ q ls, ← toF2_xor]
    rfl

/-- The bath-valued input does not depend on the bit of `a` (it is `|+⟩` on `a`). -/
def FreshH (a : Q) (Ψ : HVec Q H) : Prop := ∀ x, Ψ (flipAt a x) = Ψ x

omit [Fintype Q] in
theorem FreshH.comp {a : Q} {Ψ : HVec Q H} (h : FreshH a Ψ) (f : H →ₗ[ℂ] ℂ) :
    Fresh a fun x => f (Ψ x) := fun x => by simp only [h x]

omit [DecidableEq L] in
/-- **Coherent faults diagonal on the qubits of their locations reduce to phase faults.** Let the
locations `L` act on the qubits `q₁ l`, `q₂ l` (distinct when `two l`, equal otherwise), before
the step `pos l`, in the order of the lists `ls k`; let the fault `T l` be diagonal on the qubits
of the location (`hloc`), and act on the bath only outside `Φ` (`hid`); and let the phase faults
`Zρ ρ` be the sums of the `Z` strings of the phase patterns of the locations (`hZ`). If the
coherent run does not vanish on the record `m`, then for some phase pattern `ρ` with at most
`#Φ` faulty locations and some linear functional `h` of the bath, the scalar circuit with the
phase faults `Zρ ρ` on the input `h ∘ Ψ` gives the record `m` with positive probability; the
faulty locations of `ρ` are in `Φ`. -/
theorem exists_rho_of_placement (ss : List (Step Q)) (pos : L → ℕ) (ls : ℕ → List L)
    (hnd : ∀ k, (ls k).Nodup) (hmem : ∀ l k, l ∈ ls k ↔ pos l = k)
    (hpos : ∀ l, pos l < ss.length) (q₁ q₂ : L → Q) (two : L → Bool)
    (htwo : ∀ l, two l = true → q₁ l ≠ q₂ l) (hone : ∀ l, two l = false → q₂ l = q₁ l)
    (Zρ : (L → Pat) → ℕ → Q → Bool)
    (hZ : ∀ ρ k q, F2.ofBool (Zρ ρ k q) =
      ∑ l, if pos l = k then F2.ofBool (zcOf q₁ q₂ two l (ρ l) q) else 0)
    (T : L → (Q → Bool) → H →ₗ[ℂ] H)
    (hloc : ∀ l x y, x (q₁ l) = y (q₁ l) → x (q₂ l) = y (q₂ l) → T l x = T l y)
    (Φ : Finset L) (hid : ∀ l ∉ Φ, ∀ x y, T l x = T l y) (m : ℕ → Bool) (Ψ : HVec Q H)
    (hne : evolveH ss (fun k => prodL T (ls k)) m Ψ ≠ 0) :
    ∃ ρ : L → Pat, (∀ l, ρ l ≠ 0 → l ∈ Φ) ∧ count ρ ≤ Φ.card ∧
      ∃ h : H →ₗ[ℂ] ℂ, prob ss (Zρ ρ) m (fun x => h (Ψ x)) ≠ 0 := by
  classical
  -- the expansion of each location
  have hexp : ∀ l, ∃ B : Pat → H →ₗ[ℂ] H, (∀ x, T l x = ∑ p, chi (zcOf q₁ q₂ two l p) x • B p) ∧
      (l ∉ Φ → ∀ p, p ≠ 0 → B p = 0) := by
    intro l
    by_cases hl : l ∈ Φ
    · cases ht : two l
      · obtain ⟨B, -, hB⟩ := expand₁ (q₁ l)
          (fun u => T l (Function.update (fun _ => false) (q₁ l) u))
        refine ⟨B, fun x => ?_, fun h => absurd hl h⟩
        simp only [zcOf, ht, Bool.false_eq_true, ↓reduceIte]
        rw [← hB x]
        exact hloc l _ _ (by simp) (by rw [hone l ht]; simp)
      · obtain ⟨B, hB⟩ := expand₂ (htwo l ht)
          (fun u v => T l (Function.update (Function.update (fun _ => false) (q₁ l) u) (q₂ l) v))
        refine ⟨B, fun x => ?_, fun h => absurd hl h⟩
        simp only [zcOf, ht, ↓reduceIte]
        rw [← hB x]
        refine hloc l _ _ ?_ (by simp)
        rw [Function.update_of_ne (htwo l ht)]
        simp
    · refine ⟨fun p => if p = 0 then T l (fun _ => false) else 0, fun x => ?_,
        fun _ p hp => by simp [hp]⟩
      rw [sum_eq_single 0 (fun p _ hp => by simp [hp]) (fun h => absurd (mem_univ _) h)]
      have h0 : chi (zcOf q₁ q₂ two l 0) x = 1 := by
        unfold chi zcOf
        split_ifs <;> simp [zstr, F2.boolSign]
      simp only [h0, ↓reduceIte, one_smul]
      exact hid l hl x _
  choose Bl hT hBl using hexp
  obtain ⟨ρ, hρ, h, hp⟩ := exists_rho ss pos ls hnd hmem hpos T (zcOf q₁ q₂ two) Bl hT Φ hBl m Ψ hne
  refine ⟨ρ, hρ, count_le_of_supp hρ, h, ?_⟩
  convert hp using 2
  funext k q
  apply toF2_injective
  rw [hZ, toF2_zl, ← List.sum_toFinset _ (hnd k), ← sum_filter]
  congr 1
  ext l
  simp [hmem]

namespace ECQ

variable {t : ℕ} (E : ECQ Q t)

omit [Fintype Q] [DecidableEq Q] in
theorem lq_ne (l : ECLoc t) (h : ltwo l = true) : E.lq₁ l ≠ E.lq₂ l := by
  rcases l with i | ⟨r, ⟨⟩ | p | ⟨⟩⟩ | i <;> simp [ltwo, rtwo] at h
  exact E.dq_ne_anc r p

omit [Fintype Q] [DecidableEq Q] in
theorem lq_eq (l : ECLoc t) (h : ltwo l = false) : E.lq₂ l = E.lq₁ l := by
  rcases l with i | ⟨r, ⟨⟩ | p | ⟨⟩⟩ | i <;> simp [ltwo, rtwo, lq₁, lq₂, rq₁] at h ⊢

end ECQ

namespace MemQ

variable {t : ℕ} (M : MemQ Q t)

/-- The step before which a location of the memory extended rectangle acts. -/
noncomputable def pos : ECLoc t ⊕ ECLoc t → ℕ :=
  Sum.elim ECQ.lpos fun l => M.E₁.steps.length + ECQ.lpos l

/-- The qubits and the type of the locations. -/
def q₁ : ECLoc t ⊕ ECLoc t → Q := Sum.elim M.E₁.lq₁ M.E₂.lq₁

/-- The second qubit of the locations. -/
def q₂ : ECLoc t ⊕ ECLoc t → Q := Sum.elim M.E₁.lq₂ M.E₂.lq₂

/-- The locations on two qubits. -/
def two (t : ℕ) : ECLoc t ⊕ ECLoc t → Bool := Sum.elim ECQ.ltwo ECQ.ltwo

omit [Fintype Q] in
theorem toF2_Z_eq_sum (ρ : ECLoc t ⊕ ECLoc t → Pat) (k : ℕ) (q : Q) :
    F2.ofBool (M.Z ρ k q) = ∑ l, if M.pos l = k then
      F2.ofBool (zcOf M.q₁ M.q₂ (two t) l (ρ l) q) else 0 := by
  rw [Fintype.sum_sum_type]
  simp only [pos, q₁, q₂, two, Sum.elim_inl, Sum.elim_inr]
  have h1 : ∀ l, zcOf (Sum.elim M.E₁.lq₁ M.E₂.lq₁) (Sum.elim M.E₁.lq₂ M.E₂.lq₂)
      (Sum.elim ECQ.ltwo ECQ.ltwo) (.inl l) = zcOf M.E₁.lq₁ M.E₁.lq₂ ECQ.ltwo l := fun _ => rfl
  have h2 : ∀ l, zcOf (Sum.elim M.E₁.lq₁ M.E₂.lq₁) (Sum.elim M.E₁.lq₂ M.E₂.lq₂)
      (Sum.elim ECQ.ltwo ECQ.ltwo) (.inr l) = zcOf M.E₂.lq₁ M.E₂.lq₂ ECQ.ltwo l := fun _ => rfl
  simp only [h1, h2]
  by_cases hk : k < M.E₁.steps.length
  · have hz : ∑ l : ECLoc t, (if M.E₁.steps.length + ECQ.lpos l = k then
        F2.ofBool (zcOf M.E₂.lq₁ M.E₂.lq₂ ECQ.ltwo l (ρ (.inr l)) q) else 0) = 0 :=
      sum_eq_zero fun l _ => ite_eq_right (by omega)
    rw [hz, add_zero, ← M.E₁.toF2_Z_eq_sum]
    simp [Z, hk]
  · have hz : ∑ l : ECLoc t, (if ECQ.lpos l = k then
        F2.ofBool (zcOf M.E₁.lq₁ M.E₁.lq₂ ECQ.ltwo l (ρ (.inl l)) q) else 0) = 0 :=
      sum_eq_zero fun l _ => ite_eq_right (by have := M.E₁.lpos_lt l; omega)
    rw [hz, zero_add]
    have hc : ∀ l : ECLoc t, (M.E₁.steps.length + ECQ.lpos l = k ↔
        ECQ.lpos l = k - M.E₁.steps.length) := fun l => by omega
    simp only [hc]
    rw [← M.E₂.toF2_Z_eq_sum]
    simp [Z, hk]

/-- **The good part of the memory extended rectangle under coherent dephasing faults** (part (c2)
of `docs/research/biased-hamiltonian-plan.md`; the support form of Aliferis–Preskill,
arXiv:0710.1301, Lemma 2, for the records of `PhaseCodeThreshold.ExRec.mem`).

Let the input `Ψ` of qubits and bath be arbitrary on the data block `D₁`, with the block `A₁` and
the ancillas of the rounds fresh (`|+⟩`). Let the fault `T l` of each location be diagonal on its
qubits (`hloc`: block diagonal in their computational basis, as `G_l + D_l` is for the `CZ` and
wait locations, `BiasedHam.location_decomposition`), act on the bath only outside a set `Φ` of at
most `t` locations (`hid`), and act before the step `pos l`, in any order `ls k` among the
locations before the same step. If the run does not vanish on the record `m`, then for some
linear functional `h` of the bath there is an ideal record `m₀`, whose fault-free run on the input
`h ∘ Ψ` does not vanish, such that the majority of the rounds of each error correction and the
majority of the data outcomes of the trailing one, on `m`, are the common outcomes of `m₀`.

**Linearity.** The run is linear in `Ψ`: for a superposed input `∑ α_x Ψ^{(x)}`, the run is
`∑ α_x` of the runs, and the statement applies to the sum. For the memory extended rectangle no
record depends on the logical input (the logical `X̄` value appears only in the output frame,
part (c3)); see `DiagCirc.MXQ.mx_decode` for the record that does.

**Scope.** Faults at the `|+⟩` preparations and the `X` measurements enter as faults diagonal on
the ancilla, justified by `BiasedHam.exists_mul_plusProj` and `BiasedHam.exists_plusProj_mul`,
which are cited, not composed here. Only the records are described, not the output state passed on
(part (c3)). The good part is the sum of the runs of the good fault paths (`coherent_mem_sum`); its
complement has norm at most `failBound`, with `q ~ T‖H‖` in the role of `√ε` and failure
probability `≤ κ²` (part (c1), `BiasedHam.norm_sum_isBad_pathOp_le`), which is not composed here.
-/
theorem coherent_mem (ls : ℕ → List (ECLoc t ⊕ ECLoc t)) (hnd : ∀ k, (ls k).Nodup)
    (hmem : ∀ l k, l ∈ ls k ↔ M.pos l = k) (T : ECLoc t ⊕ ECLoc t → (Q → Bool) → H →ₗ[ℂ] H)
    (hloc : ∀ l x y, x (M.q₁ l) = y (M.q₁ l) → x (M.q₂ l) = y (M.q₂ l) → T l x = T l y)
    (Φ : Finset (ECLoc t ⊕ ECLoc t)) (hΦ : Φ.card ≤ t) (hid : ∀ l ∉ Φ, ∀ x y, T l x = T l y)
    {Ψ : HVec Q H} (hA₁ : ∀ i, FreshH (M.E₁.A i) Ψ) (hanc₁ : ∀ k, FreshH (M.E₁.anc k) Ψ)
    (hanc₂ : ∀ k, FreshH (M.E₂.anc k) Ψ) (m : ℕ → Bool)
    (hne : evolveH M.steps (fun k => prodL T (ls k)) m Ψ ≠ 0) :
    ∃ h : H →ₗ[ℂ] ℂ, ∃ m₀ : ℕ → Bool, evolve M.steps (fun _ _ => false) m₀ (fun x => h (Ψ x)) ≠ 0 ∧
      PhaseRepetition.majority t (fun k : Fin (2 * t + 1) => F2.ofBool (m (ridx t k))) =
        F2.ofBool (m₀ (ridx t 0)) ∧
      PhaseRepetition.majority t
        (fun k : Fin (2 * t + 1) => F2.ofBool (m (M.E₁.steps.length + ridx t k))) =
          F2.ofBool (m₀ (M.E₁.steps.length + ridx t 0)) ∧
      PhaseRepetition.majority t
        (fun i : Fin (2 * t + 1) => F2.ofBool (m (M.E₁.steps.length + (ECQ.nR t + i)))) =
          F2.ofBool (m₀ (M.E₁.steps.length + ECQ.nR t)) := by
  have hpos : ∀ l, M.pos l < M.steps.length := by
    intro l
    rw [steps, List.length_append]
    rcases l with l | l
    · have := M.E₁.lpos_lt l; simp only [pos, Sum.elim_inl]; omega
    · have := M.E₂.lpos_lt l; simp only [pos, Sum.elim_inr]; omega
  obtain ⟨ρ, -, hc, h, hp⟩ := exists_rho_of_placement M.steps M.pos ls hnd hmem hpos M.q₁ M.q₂
    (two t) (fun l hl => by rcases l with l | l <;> [exact M.E₁.lq_ne l hl; exact M.E₂.lq_ne l hl])
    (fun l hl => by rcases l with l | l <;> [exact M.E₁.lq_eq l hl; exact M.E₂.lq_eq l hl])
    M.Z M.toF2_Z_eq_sum T hloc Φ hid m Ψ hne
  obtain ⟨m₀, h0, h1, h2, h3⟩ := M.mem_decode ρ (hc.trans hΦ) (fun i => (hA₁ i).comp h)
    (fun k => (hanc₁ k).comp h) (fun k => (hanc₂ k).comp h) m hp
  exact ⟨h, m₀, h0, h1, h2, h3⟩

/-- **The good part is supported on the good records.** The good part of the memory extended
rectangle is the sum of the runs of the good fault paths `π ∈ P`, each with its faults `T π`
satisfying the hypotheses of `coherent_mem` with a set `Φ π` of at most `t` faulty locations. If it
does not vanish on the record `m`, then the conclusion of `coherent_mem` holds on `m`. -/
theorem coherent_mem_sum {ι : Type*} (P : Finset ι) (ls : ℕ → List (ECLoc t ⊕ ECLoc t))
    (hnd : ∀ k, (ls k).Nodup) (hmem : ∀ l k, l ∈ ls k ↔ M.pos l = k)
    (T : ι → ECLoc t ⊕ ECLoc t → (Q → Bool) → H →ₗ[ℂ] H)
    (hloc : ∀ π l x y, x (M.q₁ l) = y (M.q₁ l) → x (M.q₂ l) = y (M.q₂ l) → T π l x = T π l y)
    (Φ : ι → Finset (ECLoc t ⊕ ECLoc t)) (hΦ : ∀ π, (Φ π).card ≤ t)
    (hid : ∀ π, ∀ l ∉ Φ π, ∀ x y, T π l x = T π l y)
    {Ψ : HVec Q H} (hA₁ : ∀ i, FreshH (M.E₁.A i) Ψ) (hanc₁ : ∀ k, FreshH (M.E₁.anc k) Ψ)
    (hanc₂ : ∀ k, FreshH (M.E₂.anc k) Ψ) (m : ℕ → Bool)
    (hne : (fun x => ∑ π ∈ P, evolveH M.steps (fun k => prodL (T π) (ls k)) m Ψ x) ≠ 0) :
    ∃ h : H →ₗ[ℂ] ℂ, ∃ m₀ : ℕ → Bool, evolve M.steps (fun _ _ => false) m₀ (fun x => h (Ψ x)) ≠ 0 ∧
      PhaseRepetition.majority t (fun k : Fin (2 * t + 1) => F2.ofBool (m (ridx t k))) =
        F2.ofBool (m₀ (ridx t 0)) ∧
      PhaseRepetition.majority t
        (fun k : Fin (2 * t + 1) => F2.ofBool (m (M.E₁.steps.length + ridx t k))) =
          F2.ofBool (m₀ (M.E₁.steps.length + ridx t 0)) ∧
      PhaseRepetition.majority t
        (fun i : Fin (2 * t + 1) => F2.ofBool (m (M.E₁.steps.length + (ECQ.nR t + i)))) =
          F2.ofBool (m₀ (M.E₁.steps.length + ECQ.nR t)) := by
  obtain ⟨π, -, hπ⟩ : ∃ π ∈ P, evolveH M.steps (fun k => prodL (T π) (ls k)) m Ψ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hne (funext fun x => sum_eq_zero fun π hπ => by rw [hall π hπ]; rfl)
  exact M.coherent_mem ls hnd hmem (T π) (hloc π) (Φ π) (hΦ π) (hid π) hA₁ hanc₁ hanc₂ m hπ

end MemQ

end DiagCirc
