/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Noise.BiasedNoise.DiagonalCircuit.Coherent

/-!
# Coherent faults at the locations of a diagonal circuit

The locations `L` of a circuit are placed before its steps: the faults of the locations in the
list `ls k` act, in that order, before step `k`. A coherent fault `T l` at a location is diagonal
on the qubits and a combination `∑ p, chi (zc l p) x • Bl l p` of the `Z` strings `zc l p` of the
phase patterns `p` at the location (`DiagCirc.expand₁`, `DiagCirc.expand₂`). A location outside
the set `Φ` of faulty locations is ideal: only `p = 0` has a nonzero bath operator.

The product of the faults before a step expands over the phase patterns `ρ` of its locations
(`prodL_expand`). With `DiagCirc.exists_prob_ne_zero`: if the coherent run does not vanish, there
is a phase pattern `ρ` supported on `Φ` and a linear functional `h` of the bath such that the
scalar circuit with the `Z` faults of `ρ` on the input `h ∘ Ψ` gives the same record with positive
probability (`exists_rho`).
-/

open Finset PhaseCodeThreshold

namespace DiagCirc

variable {Q : Type*} [Fintype Q] [DecidableEq Q] {H : Type*} [AddCommGroup H] [Module ℂ H]
  {L : Type*} [Fintype L] [DecidableEq L]

/-- The `Z` string of the phase patterns `ρ` of the locations in `ls`. -/
def zl (zc : L → Pat → Q → Bool) (ls : List L) (ρ : L → Pat) : Q → Bool :=
  fun q => ls.foldr (fun l acc => xor (zc l (ρ l) q) acc) false

/-- The bath operator of the phase patterns `ρ` of the locations in `ls`. -/
noncomputable def bl (Bl : L → Pat → H →ₗ[ℂ] H) (ls : List L) (ρ : L → Pat) : H →ₗ[ℂ] H :=
  ls.foldr (fun l acc => Bl l (ρ l) ∘ₗ acc) LinearMap.id

/-- The product of the faults of the locations in `ls`, in that order. -/
noncomputable def prodL (T : L → (Q → Bool) → H →ₗ[ℂ] H) (ls : List L) (x : Q → Bool) :
    H →ₗ[ℂ] H :=
  ls.foldr (fun l acc => T l x ∘ₗ acc) LinearMap.id

/-- The phase patterns supported on the locations in `ls`. -/
def suppL (ls : List L) : Finset (L → Pat) := univ.filter fun ρ => ∀ l, l ∉ ls → ρ l = 0

omit [DecidableEq Q] in
theorem chi_xor (z z' x : Q → Bool) :
    chi (fun q => xor (z q) (z' q)) x = chi z x * chi z' x := by
  unfold chi
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun q _ => ?_
  rw [← sgn_xor]
  beta_reduce
  cases z q <;> cases z' q <;> cases x q <;> rfl

omit [Fintype Q] [DecidableEq Q] [Fintype L] [DecidableEq L] in
theorem zl_congr (zc : L → Pat → Q → Bool) {ls : List L} {ρ ρ' : L → Pat}
    (h : ∀ l ∈ ls, ρ l = ρ' l) : zl zc ls ρ = zl zc ls ρ' := by
  funext q
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    simp only [zl, List.foldr_cons] at ih ⊢
    rw [h l (List.mem_cons_self ..), ih fun l' hl' => h l' (List.mem_cons_of_mem _ hl')]

omit [Fintype L] [DecidableEq L] in
theorem bl_congr (Bl : L → Pat → H →ₗ[ℂ] H) {ls : List L} {ρ ρ' : L → Pat}
    (h : ∀ l ∈ ls, ρ l = ρ' l) : bl Bl ls ρ = bl Bl ls ρ' := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    simp only [bl, List.foldr_cons] at ih ⊢
    rw [h l (List.mem_cons_self ..), ih fun l' hl' => h l' (List.mem_cons_of_mem _ hl')]

omit [Fintype L] [DecidableEq L] in
theorem bl_ne_zero {Bl : L → Pat → H →ₗ[ℂ] H} {ρ : L → Pat} :
    ∀ {ls : List L}, bl Bl ls ρ ≠ 0 → ∀ l ∈ ls, Bl l (ρ l) ≠ 0
  | [], _, _, h => by simp at h
  | l' :: ls, hne, l, hl => by
    simp only [bl, List.foldr_cons] at hne
    rcases List.mem_cons.mp hl with rfl | hl
    · exact fun h0 => hne (by rw [h0, LinearMap.zero_comp])
    · refine bl_ne_zero (ls := ls) (fun h0 => hne ?_) l hl
      change Bl l' (ρ l') ∘ₗ bl Bl ls ρ = 0
      rw [h0, LinearMap.comp_zero]

omit [DecidableEq Q] in
/-- **The product of the faults before a step expands over the phase patterns of its
locations.** -/
theorem prodL_expand (T : L → (Q → Bool) → H →ₗ[ℂ] H) (zc : L → Pat → Q → Bool)
    (Bl : L → Pat → H →ₗ[ℂ] H) (hT : ∀ l x, T l x = ∑ p, chi (zc l p) x • Bl l p) :
    ∀ (ls : List L), ls.Nodup → ∀ x, prodL T ls x =
      ∑ ρ ∈ suppL ls, chi (zl zc ls ρ) x • bl Bl ls ρ
  | [], _, x => by
    have hS : suppL ([] : List L) = {fun _ => 0} := by
      ext ρ; simp [suppL, funext_iff]
    simp [hS, prodL, zl, bl, chi, F2.boolSign]
  | l :: ls, hnd, x => by
    have hl : l ∉ ls := (List.nodup_cons.mp hnd).1
    have hS : suppL (l :: ls) = (univ ×ˢ suppL ls).image fun pr => Function.update pr.2 l pr.1 := by
      ext ρ
      simp only [suppL, mem_filter, mem_univ, true_and, List.mem_cons, not_or, mem_image,
        mem_product]
      constructor
      · intro h
        refine ⟨(ρ l, Function.update ρ l 0), fun l' hl' => ?_, by simp⟩
        by_cases hll : l' = l
        · simp [hll]
        · change Function.update ρ l 0 l' = 0
          rw [Function.update_of_ne hll]; exact h l' ⟨hll, hl'⟩
      · rintro ⟨⟨p, ρ'⟩, hρ', rfl⟩ l' ⟨hll, hl'⟩
        rw [Function.update_of_ne hll]; exact hρ' l' hl'
    have hinj : Set.InjOn (fun pr : Pat × (L → Pat) => Function.update pr.2 l pr.1)
        ((univ ×ˢ suppL ls : Finset (Pat × (L → Pat))) : Set (Pat × (L → Pat))) := by
      rintro ⟨p, ρ⟩ hρ ⟨p', ρ'⟩ hρ' h
      simp only [coe_product, coe_univ, Set.mem_prod, Set.mem_univ, true_and, mem_coe, suppL,
        mem_filter] at hρ hρ'
      have h1 := congrFun h l
      simp only [Function.update_self] at h1
      refine Prod.ext h1 (funext fun l' => ?_)
      by_cases hll : l' = l
      · change ρ l' = ρ' l'
        rw [hll, hρ.2 l hl, hρ'.2 l hl]
      · have := congrFun h l'
        simpa [Function.update_of_ne hll] using this
    rw [hS, sum_image hinj, sum_product]
    have hcons : prodL T (l :: ls) x = T l x ∘ₗ prodL T ls x := rfl
    rw [hcons, prodL_expand T zc Bl hT ls (List.nodup_cons.mp hnd).2 x, hT,
      ← Module.End.mul_eq_comp, sum_mul]
    refine sum_congr rfl fun p _ => ?_
    rw [smul_mul_assoc, mul_sum, smul_sum]
    refine sum_congr rfl fun ρ hρ => ?_
    have hρl : ∀ l' ∈ ls, Function.update ρ l p l' = ρ l' := fun l' hl' =>
      Function.update_of_ne (by rintro rfl; exact hl hl') _ _
    have hz : zl zc (l :: ls) (Function.update ρ l p) =
        fun q => xor (zc l p q) (zl zc ls ρ q) := by
      funext q
      have := congrFun (zl_congr zc hρl) q
      simp only [zl, List.foldr_cons, Function.update_self] at this ⊢
      rw [this]
    have hb : bl Bl (l :: ls) (Function.update ρ l p) = Bl l p ∘ₗ bl Bl ls ρ := by
      have := bl_congr Bl hρl
      simp only [bl, List.foldr_cons, Function.update_self] at this ⊢
      rw [this]
    rw [hz, hb, chi_xor, ← Module.End.mul_eq_comp, mul_smul_comm, smul_smul]

omit [Fintype L] [DecidableEq L] in
/-- **Coherent faults at the locations reduce to phase faults.** Let the faults of the locations
in `ls k` act before step `k`, each a combination of the `Z` strings `zc l p` with bath operators
`Bl l p`, and let the locations outside `Φ` be ideal (`Bl l p = 0` for `p ≠ 0`). If the coherent
run does not vanish on the record `m`, then for some phase pattern `ρ` supported on `Φ` and some
linear functional `h` of the bath, the scalar circuit with the `Z` faults `zl zc (ls k) ρ` before
step `k` on the input `h ∘ Ψ` gives the record `m` with positive probability. -/
theorem exists_rho [Finite L] (ss : List (Step Q)) (pos : L → ℕ) (ls : ℕ → List L)
    (hnd : ∀ k, (ls k).Nodup) (hmem : ∀ l k, l ∈ ls k ↔ pos l = k)
    (hpos : ∀ l, pos l < ss.length) (T : L → (Q → Bool) → H →ₗ[ℂ] H)
    (zc : L → Pat → Q → Bool) (Bl : L → Pat → H →ₗ[ℂ] H)
    (hT : ∀ l x, T l x = ∑ p, chi (zc l p) x • Bl l p) (Φ : Finset L)
    (hid : ∀ l ∉ Φ, ∀ p, p ≠ 0 → Bl l p = 0) (m : ℕ → Bool) (Ψ : HVec Q H)
    (hne : evolveH ss (fun k => prodL T (ls k)) m Ψ ≠ 0) :
    ∃ ρ : L → Pat, (∀ l, ρ l ≠ 0 → l ∈ Φ) ∧
      ∃ h : H →ₗ[ℂ] ℂ, prob ss (fun k => zl zc (ls k) ρ) m (fun x => h (Ψ x)) ≠ 0 := by
  classical
  have := Fintype.ofFinite L
  obtain ⟨sel, hsel, h, hp⟩ := exists_prob_ne_zero ss
    (fun k => (suppL (ls k)).filter fun ρ => bl Bl (ls k) ρ ≠ 0)
    (fun k ρ => zl zc (ls k) ρ) (fun k ρ => bl Bl (ls k) ρ) (fun k => prodL T (ls k))
    (fun k x => by
      rw [prodL_expand T zc Bl hT (ls k) (hnd k) x, sum_filter_of_ne]
      intro ρ _ hρ h0
      exact hρ (by rw [h0, smul_zero]))
    m Ψ hne
  refine ⟨fun l => sel (pos l) l, fun l hl => ?_, h, ?_⟩
  · have hs := (mem_filter.mp (hsel (pos l) (hpos l))).2
    have := bl_ne_zero hs l ((hmem l _).mpr rfl)
    by_contra hΦ
    exact this (hid l hΦ _ hl)
  · convert hp using 3 with k
    exact zl_congr zc fun l hl => by rw [(hmem l k).mp hl]

omit [DecidableEq L] in
theorem count_le_of_supp {ρ : L → Pat} {Φ : Finset L} (h : ∀ l, ρ l ≠ 0 → l ∈ Φ) :
    count ρ ≤ Φ.card :=
  card_le_card fun l hl => h l (mem_filter.mp hl).2

end DiagCirc
