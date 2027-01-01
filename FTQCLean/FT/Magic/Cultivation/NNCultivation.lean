/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Magic.Cultivation.NNCheck
import FTQCLean.FT.Magic.Cultivation.PathRounds

/-!
# A round of cultivation with nearest-neighbour gates

A round of cultivation on the octagon codes, every check laid out on the square grid as in
`FTQCLean/FT/Magic/Cultivation/NNCheck.lean`: the `X` and `Z` check of every face and the check of
`M = ∏ U_q X_q U_q†`, each with a cat along all the columns of the row of data qubits, coupled only
to the qubits of its support. Every two-qubit gate acts on neighbours of the grid. With `2 k + 1`
rounds of parities in every check and at least `2 k + 1` rounds of cultivation, fewer than
`2 k + 1` faulty locations leave, from any input, a state whose projection onto the code is a
multiple of the magic state.

## Main statements

* `VerifiedCat.rounds_reach`: the data after checks with more rounds than faults.
* `VerifiedCat.ext_rounds_distance`: checks on the data and the bridges keep the full distance.
* `VerifiedCat.Rounds.isExt`: checks that touch no data qubit of a bridge keep it in `|0⟩`.
* `VerifiedCat.Rounds.ext_fixed`: checks without faults leave a common eigenvector.
* `VerifiedCat.pattern_cultivation_nn`: the round from an encoded input.
* `VerifiedCat.pattern_cultivation_nn_noisy`: at least `d` rounds from any input.
* `VerifiedCat.octagon_grid_cultivation`: the octagon codes at every distance.

## What is not proved

The data qubits sit in a row (`VerifiedCat.nnPos`), not in the plane of the code, and every check,
even that of a face of weight `8`, has a cat along all the columns: the gates are local, the
layout is not. The `2 k + 1` rounds of parities per check are the count of the fault-free round
argument, not an optimized one. The acceptance probability is not bounded here.
-/

open Matrix Cultivation

namespace VerifiedCat

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **The charged qubits of a sequence of checks with rounds.** -/
theorem rounds_reach {ψ : (ι → F2) → ℂ} {d : ℕ} :
    ∀ {cs : List (AnyCheck ι)} {s : ℕ} {v w : (ι → F2) → ℂ}, Rounds cs s v w → s < d →
      (∀ c ∈ cs, c.HasRoundsAtLeast d) → (∀ c ∈ cs, ∃ z : ℂ, c.check.measured *ᵥ ψ = z • ψ) →
      ∃ W : Finset ι, W.card ≤ s ∧ ∀ W', W ⊆ W' → ∀ C : Finset ι, Disjoint C W' →
        v ∈ reach Cᶜ ψ → w ∈ reach Cᶜ ψ := by
  intro cs s v w hrun
  induction hrun with
  | nil v => exact fun _ _ _ => ⟨∅, le_rfl, fun _ _ _ _ h => h⟩
  | @cons c cs s s' K v w m hK _ ih =>
    intro hs hrd heig
    obtain ⟨W₁, hW₁, hK₁⟩ := hK.exists_runW
    obtain ⟨W₂, hW₂, h₂⟩ := ih (by omega) (fun c' h => hrd c' (List.mem_cons_of_mem _ h))
      fun c' h => heig c' (List.mem_cons_of_mem _ h)
    obtain ⟨z, hz⟩ := heig c List.mem_cons_self
    obtain ⟨rs, cpl, hc, hR⟩ := hrd c List.mem_cons_self
    refine ⟨W₁ ∪ W₂, (Finset.card_union_le _ _).trans (by omega), fun W' hW' C hCW hv => ?_⟩
    refine h₂ W' (Finset.union_subset_right hW') C hCW ?_
    exact c.check.slice_mem_reach_rounds hc hCW (hK₁.mono (Finset.union_subset_left hW'))
      (by omega) hz hv m

/-! ### The bridges stay in `|0⟩` -/

section Ext

variable {κ : Type} [Fintype κ]

/-- A state of the data and the bridges with the bridges in `|0⟩`. -/
def IsExt (v : (ι ⊕ κ → F2) → ℂ) : Prop := ∀ σ : ι ⊕ κ → F2, (∃ b, σ (Sum.inr b) ≠ 0) → v σ = 0

omit [Fintype ι] [DecidableEq ι] in
theorem IsExt.eq_ext {v : (ι ⊕ κ → F2) → ℂ} (h : IsExt v) :
    v = ext (κ := κ) fun x => v (Sum.elim x 0) := by
  funext σ
  simp only [ext]
  split_ifs with h0
  · congr 1
    funext j
    rcases j with q | b
    · rfl
    · exact congrFun h0 b
  · exact h σ (by
      obtain ⟨b, hb⟩ := Function.ne_iff.1 h0
      exact ⟨b, hb⟩)

omit [Fintype ι] [DecidableEq ι] in
theorem isExt_ext (v : (ι → F2) → ℂ) : IsExt (ext (κ := κ) v) := by
  intro σ ⟨b, hb⟩
  have : (fun b => σ (Sum.inr b)) ≠ 0 := fun h => hb (congrFun h b)
  simp [ext, this]

omit [Fintype ι] [DecidableEq ι] in
theorem ext_injective {u v : (ι → F2) → ℂ} (h : ext (κ := κ) u = ext v) : u = v := by
  funext x
  have := congrFun h (Sum.elim x 0)
  simp only [ext] at this
  split_ifs at this with h0
  · simpa using this
  · exact absurd rfl h0

variable [DecidableEq κ] {E : Type} [Fintype E] [DecidableEq E]

/-- Operators off the data qubits of the bridges keep them in `|0⟩`. -/
theorem slice_isExt_of_mulVec {T : Finset (Site (ι ⊕ κ) E)}
    {A : Matrix (Site (ι ⊕ κ) E → F2) (Site (ι ⊕ κ) E → F2) ℂ}
    (hA : A.IsSupportedOn (X := fun _ : Site (ι ⊕ κ) E => F2) T)
    (hT : ∀ b, data (Sum.inr b) ∉ T) {Φ : (Site (ι ⊕ κ) E → F2) → ℂ}
    (h : ∀ m, IsExt (slice Φ m)) : ∀ m, IsExt (slice (A *ᵥ Φ) m) := by
  intro m σ ⟨b, hb⟩
  simp only [slice, Matrix.mulVec, dotProduct]
  refine Finset.sum_eq_zero fun τ _ => ?_
  by_cases hτ : τ (data (Sum.inr b)) = (Sum.elim σ m : Site (ι ⊕ κ) E → F2) (data (Sum.inr b))
  · have := h (fun j => τ (Sum.inr j)) (fun j => τ (Sum.inl j)) ⟨b, by simpa [hτ] using hb⟩
    simp only [slice] at this
    have e : (Sum.elim (fun j => τ (Sum.inl j)) fun j => τ (Sum.inr j) :
        Site (ι ⊕ κ) E → F2) = τ := by
      funext j; rcases j with j | j <;> rfl
    rw [e] at this
    rw [this, mul_zero]
  · rw [hA.1 _ _ ⟨data (Sum.inr b), hT b, fun h' => hτ h'.symm⟩, zero_mul]

/-- A run of a check whose locations avoid the data qubits of the bridges keeps them in `|0⟩`. -/
theorem Check.Run.isExt {c : Check (ι ⊕ κ) E}
    (hc : ∀ ℓ ∈ c.circuit, ∀ b, data (Sum.inr b) ∉ c.support ℓ) {s : ℕ}
    {K : Matrix (Site (ι ⊕ κ) E → F2) (Site (ι ⊕ κ) E → F2) ℂ} (hK : c.Run c.circuit s K)
    {v : (ι ⊕ κ → F2) → ℂ} (hv : IsExt v) : ∀ m, IsExt (slice (K *ᵥ input v) m) := by
  have key : ∀ (l : List (Loc (ι ⊕ κ) E)) (s : ℕ) K, c.Run l s K →
      (∀ ℓ ∈ l, ∀ b, data (Sum.inr b) ∉ c.support ℓ) → ∀ Φ : (Site (ι ⊕ κ) E → F2) → ℂ,
        (∀ m, IsExt (slice Φ m)) → ∀ m, IsExt (slice (K *ᵥ Φ) m) := by
    intro l s K h
    induction h with
    | nil => intro _ Φ hΦ; simpa using hΦ
    | ok ℓ _ ih =>
      intro hl Φ hΦ
      rw [← Matrix.mulVec_mulVec]
      exact ih (fun ℓ' h' => hl ℓ' (List.mem_cons_of_mem _ h')) _
        (slice_isExt_of_mulVec (c.isSupportedOn_op ℓ) (hl ℓ List.mem_cons_self) hΦ)
    | fault ℓ A hA _ ih =>
      intro hl Φ hΦ
      rw [← Matrix.mulVec_mulVec]
      exact ih (fun ℓ' h' => hl ℓ' (List.mem_cons_of_mem _ h')) _
        (slice_isExt_of_mulVec hA (hl ℓ List.mem_cons_self) hΦ)
  refine key _ s K hK hc _ fun m => ?_
  rw [slice_input]
  split_ifs
  · exact hv
  · intro _ _; rfl

/-- Checks whose locations avoid the data qubits of the bridges keep them in `|0⟩`. -/
theorem Rounds.isExt {cs : List (AnyCheck (ι ⊕ κ))}
    (hcs : ∀ c ∈ cs, ∀ ℓ ∈ c.check.circuit, ∀ b, data (Sum.inr b) ∉ c.check.support ℓ)
    {s : ℕ} {v w : (ι ⊕ κ → F2) → ℂ} (h : Rounds cs s v w) (hv : IsExt v) : IsExt w := by
  induction h with
  | nil => exact hv
  | @cons c cs s s' K v w m hK _ ih =>
    exact ih (fun c' h => hcs c' (List.mem_cons_of_mem _ h))
      (Check.Run.isExt (hcs c List.mem_cons_self) hK hv m)

end Ext

/-! ### Checks with the bridges in `|0⟩` -/

section Distance

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- **Distance of a sequence of checks on data and bridges.** Checks on the data qubits and the
bridges, each with at least `d` rounds of parities and with `ext ψ` an eigenvector of what it
measures, from `ψ` in a code of distance at least `d` with the bridges in `|0⟩` and with fewer than
`d` faulty locations, leave a state whose overlap with every `ext φ`, `φ` in the code, is a fixed
multiple of `⟨φ|ψ⟩`. -/
theorem ext_rounds_distance {S : StabCode ι} {d : ℕ} (hd : S.DistGE d)
    {cs : List (AnyCheck (ι ⊕ κ))} (hcs : ∀ c ∈ cs, c.HasRoundsAtLeast d)
    {ψ : (ι → F2) → ℂ} (hψ : ψ ∈ S.codeSpace)
    (heig : ∀ c ∈ cs, ∃ z : ℂ, c.check.measured *ᵥ ext (κ := κ) ψ = z • ext ψ) {s : ℕ}
    (hs : s < d) {w : (ι ⊕ κ → F2) → ℂ} (hrun : Rounds cs s (ext ψ) w) :
    ∃ y : ℂ, ∀ φ ∈ S.codeSpace, star (ext (κ := κ) φ) ⬝ᵥ w = y * (star φ ⬝ᵥ ψ) := by
  obtain ⟨W, hWs, hW⟩ := rounds_reach hrun hs hcs heig
  have hw := hW W subset_rfl Wᶜ disjoint_compl_left (by
    rw [compl_compl]; exact self_mem_reach _ _)
  rw [compl_compl] at hw
  obtain ⟨O, hO, rfl⟩ := hw
  have hCe := StabCode.correctsErasure_of_card_lt hd
    ((card_preimage_inl W).trans_lt (hWs.trans_lt hs))
  have hdet : QCode.Detects S.codeSpace (supportedOperators (fun _ : ι => F2)
      (W.preimage Sum.inl Sum.inl_injective.injOn)) :=
    StabCode.detects_supportedOperators_codeSpace fun v hv hvD =>
      StabCode.correctsErasure_iff_symp.1 hCe
        ⟨hvD, Symp.mem_supported_iff.2 (Finset.coe_subset.2 hv)⟩
  obtain ⟨y, hy⟩ := hdet (isSupportedOn_compress hO)
  exact ⟨y, fun φ hφ => by rw [dotProduct_ext]; exact hy φ hφ ψ hψ⟩

end Distance

/-! ### Rounds without faults on the data next to the bridges -/

section Zero

variable {κ : Type} [Fintype κ] [DecidableEq κ]

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
theorem ext_add (u v : (ι → F2) → ℂ) : ext (κ := κ) (u + v) = ext u + ext v := by
  funext σ
  simp only [ext, Pi.add_apply]
  split_ifs <;> simp

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
theorem ext_smul (a : ℂ) (v : (ι → F2) → ℂ) : ext (κ := κ) (a • v) = a • ext v := by
  funext σ
  simp only [ext, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> simp

omit [DecidableEq ι] [DecidableEq κ] in
theorem compress_piKron (f : ι ⊕ κ → Matrix F2 F2 ℂ) (hf : ∀ b, f (Sum.inr b) = 1) :
    compress (piKron f) = piKron fun q => f (Sum.inl q) := by
  ext x y
  simp [compress, piKron_apply, Fintype.prod_sum_type, hf]

/-- A check that measures an operator acting as the identity on the bridges. -/
def AnyCheck.OnData (c : AnyCheck (ι ⊕ κ)) : Prop :=
  ∀ v, c.check.measured *ᵥ ext (κ := κ) v = ext (compress c.check.measured *ᵥ v)

theorem AnyCheck.OnData.mulVec_mulVec {c : AnyCheck (ι ⊕ κ)} (h : c.OnData) (v : (ι → F2) → ℂ) :
    compress c.check.measured *ᵥ (compress c.check.measured *ᵥ v) = v := by
  refine ext_injective (κ := κ) ?_
  rw [← h, ← h, Matrix.mulVec_mulVec, Check.measured_mul_self, Matrix.one_mulVec]

/-- Checks without faults, on the data next to the bridges in `|0⟩`, preserve the eigenvectors of
the operators commuting with what they measure. -/
theorem Rounds.ext_fixed_of_commute (G : Matrix (ι → F2) (ι → F2) ℂ) :
    ∀ {cs : List (AnyCheck (ι ⊕ κ))} {s : ℕ} {v w : (ι ⊕ κ → F2) → ℂ}, Rounds cs s v w → s = 0 →
      (∀ c ∈ cs, c.Ideal) → (∀ c ∈ cs, c.OnData) →
      (∀ c ∈ cs, Commute G (compress c.check.measured)) → ∀ u, v = ext u → G *ᵥ u = u →
      ∃ u', w = ext u' ∧ G *ᵥ u' = u' := by
  intro cs s v w h
  induction h with
  | nil v => exact fun _ _ _ _ u hv hu => ⟨u, hv, hu⟩
  | @cons c cs s s' K v w m hK _ ih =>
    intro hs hid hon hG u hv hu
    obtain ⟨rfl, rfl⟩ : s = 0 ∧ s' = 0 := by omega
    obtain ⟨a, ha⟩ := hid c List.mem_cons_self K v m hK
    refine ih rfl (fun c' h => hid c' (List.mem_cons_of_mem _ h))
      (fun c' h => hon c' (List.mem_cons_of_mem _ h)) (fun c' h => hG c' (List.mem_cons_of_mem _ h))
      (a • (u + compress c.check.measured *ᵥ u)) ?_ ?_
    · rw [ha, hv, hon c List.mem_cons_self, ext_smul, ext_add]
    · rw [Matrix.mulVec_smul, Matrix.mulVec_add, hu, Matrix.mulVec_mulVec,
        (hG c List.mem_cons_self).eq, ← Matrix.mulVec_mulVec, hu]

/-- Commuting checks without faults, on the data next to the bridges in `|0⟩`, leave a common `+1`
eigenvector of what they measure, with the bridges in `|0⟩`. -/
theorem Rounds.ext_fixed :
    ∀ {cs : List (AnyCheck (ι ⊕ κ))} {s : ℕ} {v w : (ι ⊕ κ → F2) → ℂ}, Rounds cs s v w → s = 0 →
      (∀ c ∈ cs, c.Ideal) → (∀ c ∈ cs, c.OnData) →
      (∀ c ∈ cs, ∀ c' ∈ cs, Commute (compress c.check.measured) (compress c'.check.measured)) →
      ∀ u, v = ext u → ∃ u', w = ext u' ∧ ∀ c ∈ cs, compress c.check.measured *ᵥ u' = u' := by
  intro cs s v w h
  induction h with
  | nil v => exact fun _ _ _ _ u hv => ⟨u, hv, fun c hc => absurd hc List.not_mem_nil⟩
  | @cons c cs s s' K v w m hK h ih =>
    intro hs hid hon hcomm u hv
    obtain ⟨rfl, rfl⟩ : s = 0 ∧ s' = 0 := by omega
    obtain ⟨a, ha⟩ := hid c List.mem_cons_self K v m hK
    have hid' := fun c' h => hid c' (List.mem_cons_of_mem c h)
    have hon' := fun c' h => hon c' (List.mem_cons_of_mem c h)
    have h1 : slice (K *ᵥ input v) m = ext (a • (u + compress c.check.measured *ᵥ u)) := by
      rw [ha, hv, hon c List.mem_cons_self, ext_smul, ext_add]
    obtain ⟨u₁, hw₁, hu₁⟩ := ih rfl hid' hon'
      (fun a ha b hb => hcomm a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)) _ h1
    obtain ⟨u₂, hw₂, hu₂⟩ := Rounds.ext_fixed_of_commute (compress c.check.measured) h rfl hid'
      hon' (fun c' h => hcomm _ List.mem_cons_self c' (List.mem_cons_of_mem _ h)) _ h1 (by
        rw [Matrix.mulVec_smul, Matrix.mulVec_add, (hon c List.mem_cons_self).mulVec_mulVec,
          add_comm])
    obtain rfl : u₁ = u₂ := ext_injective (hw₁.symm.trans hw₂)
    refine ⟨u₁, hw₁, fun c' hc' => ?_⟩
    rcases List.mem_cons.1 hc' with rfl | hc'
    · exact hu₂
    · exact hu₁ c' hc'

/-- Among more rounds than faults some round has no fault, for inputs in a class that the rounds
preserve. -/
theorem exists_clean_round_of {V : Type} [Fintype V] [DecidableEq V] {round : List (AnyCheck V)}
    {ψ : (V → F2) → ℂ}
    (P : ((V → F2) → ℂ) → Prop) (hP : ∀ s v w, Rounds round s v w → P v → P w)
    (hproj : ∀ v w, P v → Rounds round 0 v w → ∃ z : ℂ, w = z • ψ) {r : ℕ} :
    ∀ {s : ℕ} {v w : (V → F2) → ℂ}, s < r → P v → Rounds (List.replicate r round).flatten s v w →
      ∃ (r' s' : ℕ) (z : ℂ), s' ≤ s ∧
        Rounds (List.replicate r' round).flatten s' (z • ψ) w := by
  induction r with
  | zero => exact fun h => absurd h (Nat.not_lt_zero _)
  | succ r ih =>
    intro s v w hs hv hrun
    rw [List.replicate_succ, List.flatten_cons] at hrun
    obtain ⟨s₁, s₂, u, rfl, h1, h2⟩ := hrun.exists_append
    rcases Nat.eq_zero_or_pos s₁ with rfl | hpos
    · obtain ⟨z, rfl⟩ := hproj v u hv h1
      exact ⟨r, s₂, z, by omega, h2⟩
    · obtain ⟨r', s', z, hs', h⟩ := ih (by omega) (hP _ _ _ h1 hv) h2
      exact ⟨r', s', z, by omega, h⟩

end Zero

/-! ### A round of cultivation on the grid -/

section Cultivation

variable {κ : Type} [Fintype κ] [DecidableEq κ] {Φ : Type} [Fintype Φ] (H : Matrix Φ κ F2)
  {n : ℕ} (e : κ ≃ Fin n) (hn : 0 < n)

/-- One round on the grid: the `X` and the `Z` check of every face, and then the check of `M` with
`T` or `T†` on each qubit, each laid out as `nnCheck` with `R` rounds of parities. -/
noncomputable def nnRound (D : Finset κ) (R : ℕ) : List (AnyCheck (NNQ κ n)) :=
  (Finset.univ.toList.map fun f => nnAny e hn (fun _ => 1) (fun _ => by simp) (faceSupp H f) R) ++
    (Finset.univ.toList.map fun f =>
      nnAny e hn (fun _ => hadamard) (fun _ => hadamard_unitary) (faceSupp H f) R) ++
      [nnAny e hn (patGate D) (patGate_unitary D) Finset.univ R]

/-- Every check of the round is an `nnCheck`, so its two-qubit gates act on neighbours of the grid
(`VerifiedCat.nnCheck_adj`). -/
theorem mem_nnRound {D : Finset κ} {R : ℕ} {c : AnyCheck (NNQ κ n)} (hc : c ∈ nnRound H e hn D R) :
    ∃ (U : κ → Matrix F2 F2 ℂ) (hU : ∀ q, U q * (U q)ᴴ = 1) (T : Finset κ),
      c = nnAny e hn U hU T R := by
  rcases List.mem_append.1 hc with hc | hc
  · rcases List.mem_append.1 hc with hc | hc <;> obtain ⟨f, -, rfl⟩ := List.mem_map.1 hc <;>
      exact ⟨_, _, _, rfl⟩
  · obtain rfl := List.mem_singleton.1 hc
    exact ⟨_, _, _, rfl⟩

omit [Fintype κ] in
theorem nnAny_hasRounds (U : κ → Matrix F2 F2 ℂ) (hU : ∀ q, U q * (U q)ᴴ = 1) (T : Finset κ)
    {R d : ℕ} (hR : d ≤ R) : (nnAny e hn U hU T R).HasRoundsAtLeast d := by
  obtain ⟨cpl, hc⟩ := nnCheck_hasRounds e hn U hU T R
  exact ⟨gridRounds R (n - 1), cpl, hc, hR.trans (length_gridRounds R (n - 1)).ge⟩

/-- **A round of cultivation with nearest-neighbour gates.** From an encoded state `ψ` with
`M ψ = ψ`, any number of rounds `nnRound`, each check with `R ≥ d` rounds of parities, with fewer
than `d` faulty locations in all leave a state whose projection onto the code (with the bridges
in `|0⟩`) is a multiple of `ψ`. -/
theorem pattern_cultivation_nn (h : H * Hᵀ = 0) {D : Finset κ} {d R : ℕ}
    (hd : (CSSCode.ofCheck H H h).toStabCode.DistGE d) (hR : d ≤ R) {ψ : (κ → F2) → ℂ}
    (hψ : ψ ∈ (CSSCode.ofCheck H H h).toStabCode.codeSpace) (hψM : patM D *ᵥ ψ = ψ) {r s : ℕ}
    (hs : s < d) {w : (NNQ κ n → F2) → ℂ}
    (hrun : Rounds (List.replicate r (nnRound H e hn D R)).flatten s (ext ψ) w) :
    ∃ y : ℂ, ∀ φ ∈ (CSSCode.ofCheck H H h).toStabCode.codeSpace,
      star (ext (κ := Fin (2 * n - 1)) φ) ⬝ᵥ w = y * (star φ ⬝ᵥ ψ) := by
  have hgenby := CSSCode.ofCheck_isGeneratedBy H H h
  have hmem : ∀ c ∈ (List.replicate r (nnRound H e hn D R)).flatten, c ∈ nnRound H e hn D R := by
    intro c hc
    obtain ⟨l, hl, hcl⟩ := List.mem_flatten.1 hc
    rwa [List.eq_of_mem_replicate hl] at hcl
  have heig1 : ∀ (U : κ → Matrix F2 F2 ℂ) (hU : ∀ q, U q * (U q)ᴴ = 1) (T : Finset κ),
      piKron (fun q => if q ∈ T then U q * xpow 1 * (U q)ᴴ else 1) *ᵥ ψ = ψ →
      ∃ z : ℂ, (nnAny e hn U hU T R).check.measured *ᵥ ext (κ := Fin (2 * n - 1)) ψ =
        z • ext ψ := fun U hU T hT =>
    ⟨1, by rw [one_smul]; exact (nnCheck_measured_ext e hn U hU T R ψ).trans (by rw [hT])⟩
  refine ext_rounds_distance hd (fun c hc => by
    obtain ⟨U, hU, T, rfl⟩ := mem_nnRound H e hn (hmem c hc)
    exact nnAny_hasRounds e hn U hU T hR) hψ
    (fun c hc => ?_) hs hrun
  rcases List.mem_append.1 (hmem c hc) with hc | hc
  · rcases List.mem_append.1 hc with hc | hc <;> obtain ⟨f, -, rfl⟩ := List.mem_map.1 hc
    · refine heig1 _ _ _ ?_
      have := hgenby.mem_codeSpace_iff.1 hψ (.inl f)
      rw [piKron_X, colorIndicator_faceSupp]
      exact this
    · refine heig1 _ _ _ ?_
      have := hgenby.mem_codeSpace_iff.1 hψ (.inr f)
      rw [piKron_Z, colorIndicator_faceSupp]
      exact this
  · obtain rfl := List.mem_singleton.1 hc
    refine heig1 _ _ _ ?_
    simp only [Finset.mem_univ, ↓reduceIte]
    exact hψM

omit [Fintype κ] in
theorem nnCheck_avoids (U : κ → Matrix F2 F2 ℂ) (hU : ∀ q, U q * (U q)ᴴ = 1) (T : Finset κ)
    (R : ℕ) : ∀ ℓ ∈ (nnCheck e hn U hU T R).circuit, ∀ b,
      data (Sum.inr b) ∉ (nnCheck e hn U hU T R).support ℓ := by
  intro ℓ hℓ b hb
  change ℓ ∈ (Loc.root (site e hn 0) :: (growth e hn).map fun pq => Loc.grow pq.1 pq.2) ++
    ((gridRounds R (n - 1)).flatten.flatMap verifyLocs ++
      ((site e hn 0 :: (growth e hn).map Prod.snd).filter (· ∈ nnSupp T)).flatMap coupleLocs) ++
    (site e hn 0 :: (growth e hn).map Prod.snd).map Loc.read at hℓ
  simp only [List.mem_append, List.mem_cons, List.mem_map, List.mem_flatMap] at hℓ
  rcases hℓ with ((rfl | ⟨pq, -, rfl⟩) | (⟨p, -, hp⟩ | ⟨q, hq, hql⟩)) | ⟨q, -, rfl⟩
  · simp [Check.support] at hb
  · simp [Check.support] at hb
  · simp only [verifyLocs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> simp [Check.support] at hb
  · obtain ⟨q', -, rfl⟩ := mem_nnSupp.1 (of_decide_eq_true (List.mem_filter.1 hq).2)
    simp only [coupleLocs, List.mem_cons, List.not_mem_nil, or_false] at hql
    rcases hql with rfl | rfl | rfl <;> simp [Check.support] at hb
  · simp [Check.support] at hb

theorem nnAny_ideal (U : κ → Matrix F2 F2 ℂ) (hU : ∀ q, U q * (U q)ᴴ = 1) (T : Finset κ)
    (R : ℕ) : (nnAny e hn U hU T R).Ideal := by
  intro K v m hK
  obtain ⟨a, -, ha⟩ := nnCheck_ideal e hn U hU T R
  have hK' : K = (nnCheck e hn U hU T R).ideal (nnCheck e hn U hU T R).circuit := hK.eq_ideal
  rw [hK']
  exact ⟨_, ha v m⟩

theorem compress_nnAny_measured (U : κ → Matrix F2 F2 ℂ) (hU : ∀ q, U q * (U q)ᴴ = 1)
    (T : Finset κ) (R : ℕ) : compress (κ := Fin (2 * n - 1)) (nnAny e hn U hU T R).check.measured =
      piKron (fun q => if q ∈ T then U q * xpow 1 * (U q)ᴴ else 1) := by
  have hf : (fun q => (nnCheck e hn U hU T R).factor (Sum.inl q)) =
      fun q => if q ∈ T then U q * xpow 1 * (U q)ᴴ else 1 := by
    funext q
    have : (Sum.inl q : NNQ κ n) ∈ (nnCheck e hn U hU T R).supp ↔ q ∈ T := by
      change _ ∈ nnSupp T ↔ _
      rw [mem_nnSupp]
      simp
    simp only [Check.factor, this]
    rfl
  have hb : ∀ b, (nnCheck e hn U hU T R).factor (Sum.inr b) = 1 := by
    intro b
    have : (Sum.inr b : NNQ κ n) ∉ (nnCheck e hn U hU T R).supp := fun h => by
      obtain ⟨q, -, hq⟩ := mem_nnSupp.1 h
      exact Sum.inr_ne_inl hq
    simp only [Check.factor, this, ↓reduceIte]
  change compress (Check.measured (nnCheck e hn U hU T R)) = _
  rw [Check.measured, compress_piKron _ hb, hf]

theorem nnAny_onData (U : κ → Matrix F2 F2 ℂ) (hU : ∀ q, U q * (U q)ᴴ = 1) (T : Finset κ)
    (R : ℕ) : (nnAny e hn U hU T R).OnData := by
  intro v
  rw [compress_nnAny_measured]
  exact nnCheck_measured_ext e hn U hU T R v

/-- **A round of cultivation with nearest-neighbour gates, from any input.** Let `D` be a pattern
of `T` and `T†` on a self-dual CSS code with one logical qubit, an odd number of qubits and
distance at least `d`, and `ψ ≠ 0` its magic state. Run at least `d` rounds `nnRound`, every check
with `R ≥ d` rounds of parities, on any state `v` of the data (the bridges, whose data qubits no
gate touches, in `|0⟩`), with fewer than `d` faulty locations in all, each an arbitrary operator
on its qubits. Then for every outcome the state, projected onto the code with the bridges in
`|0⟩`, is a multiple of `ψ`. -/
theorem pattern_cultivation_nn_noisy (h : H * Hᵀ = 0) {D : Finset κ} (hD : IsPattern H D)
    (hodd : Odd (Fintype.card κ)) (hk : (CSSCode.ofCheck H H h).toStabCode.numLogical = 1)
    {d R : ℕ} (hd : (CSSCode.ofCheck H H h).toStabCode.DistGE d) (hR : d ≤ R)
    {ψ : (κ → F2) → ℂ} (hψ : ψ ∈ (CSSCode.ofCheck H H h).toStabCode.codeSpace) (hψ0 : ψ ≠ 0)
    (hψM : patM D *ᵥ ψ = ψ) {r s : ℕ} (hr : d ≤ r) (hs : s < d) {v : (κ → F2) → ℂ}
    {w : (NNQ κ n → F2) → ℂ}
    (hrun : Rounds (List.replicate r (nnRound H e hn D R)).flatten s (ext v) w) :
    ∃ y : ℂ, ∀ φ ∈ (CSSCode.ofCheck H H h).toStabCode.codeSpace,
      star (ext (κ := Fin (2 * n - 1)) φ) ⬝ᵥ w = y * (star φ ⬝ᵥ ψ) := by
  set S := (CSSCode.ofCheck H H h).toStabCode with hS
  have hline : ∀ v ∈ S.codeSpace, patM D *ᵥ v = v → ∃ z : ℂ, v = z • ψ := by
    obtain ⟨χ, -, -, -, hall⟩ := exists_magic h hD hodd hk
    obtain ⟨y, hy⟩ := hall ψ hψ hψM
    have hy0 : y ≠ 0 := by
      rintro rfl
      exact hψ0 (by rw [hy, zero_smul])
    intro v hv hMv
    obtain ⟨z, hz⟩ := hall v hv hMv
    exact ⟨z * y⁻¹, by rw [hz, hy, smul_smul, inv_mul_cancel_right₀ hy0]⟩
  have hgenby := CSSCode.ofCheck_isGeneratedBy H H h
  let st : List (AnyCheck (NNQ κ n)) :=
    (Finset.univ.toList.map fun f =>
      nnAny e hn (fun _ => 1) (fun _ => by simp) (faceSupp H f) R) ++
    (Finset.univ.toList.map fun f =>
      nnAny e hn (fun _ => hadamard) (fun _ => hadamard_unitary) (faceSupp H f) R)
  have hst : ∀ c ∈ st, ∃ i, compress (κ := Fin (2 * n - 1)) c.check.measured =
      Pauli.toMatrix (CSSCode.checkGenerators H H i) := by
    intro c hc
    rcases List.mem_append.1 hc with hc | hc <;> obtain ⟨f, -, rfl⟩ := List.mem_map.1 hc
    · refine ⟨.inl f, ?_⟩
      rw [compress_nnAny_measured, piKron_X, colorIndicator_faceSupp]
      rfl
    · refine ⟨.inr f, ?_⟩
      rw [compress_nnAny_measured, piKron_Z, colorIndicator_faceSupp]
      rfl
  have hTm : compress (κ := Fin (2 * n - 1))
      (nnAny e hn (patGate D) (patGate_unitary D) Finset.univ R).check.measured = patM D := by
    rw [compress_nnAny_measured, patM]
    congr 1
    funext q
    rw [ite_eq_left (Finset.mem_univ q)]
    rfl
  have hproj : ∀ v w, IsExt v → Rounds (nnRound H e hn D R) 0 v w → ∃ z : ℂ, w = z • ext ψ := by
    intro v w hv hr
    obtain ⟨s₁, s₂, u, h0, h1, h2⟩ := Rounds.exists_append (cs := st) hr
    obtain ⟨rfl, rfl⟩ : s₁ = 0 ∧ s₂ = 0 := by omega
    have hmem : ∀ c ∈ st, ∃ (U : κ → Matrix F2 F2 ℂ) (hU : ∀ q, U q * (U q)ᴴ = 1)
        (T : Finset κ), c = nnAny e hn U hU T R := fun c hc =>
      mem_nnRound H e hn (D := D) (List.mem_append_left [nnAny e hn (patGate D)
        (patGate_unitary D) Finset.univ R] hc)
    obtain ⟨u', rfl, hfix⟩ := Rounds.ext_fixed h1 rfl
      (fun c hc => by obtain ⟨U, hU, T, rfl⟩ := hmem c hc; exact nnAny_ideal e hn U hU T R)
      (fun c hc => by obtain ⟨U, hU, T, rfl⟩ := hmem c hc; exact nnAny_onData e hn U hU T R)
      (fun c hc c' hc' => by
        obtain ⟨i, hi⟩ := hst c hc
        obtain ⟨j, hj⟩ := hst c' hc'
        rw [hi, hj]
        exact (hgenby.commute i j).map Pauli.toMatrix) _ hv.eq_ext
    have hu : u' ∈ S.codeSpace := by
      refine hgenby.mem_codeSpace_iff.2 ?_
      rintro (f | f)
      · have := hfix _ (List.mem_append_left _ (List.mem_map_of_mem
          (Finset.mem_toList.2 (Finset.mem_univ f))))
        rw [compress_nnAny_measured, piKron_X, colorIndicator_faceSupp] at this
        exact this
      · have := hfix _ (List.mem_append_right _ (List.mem_map_of_mem
          (Finset.mem_toList.2 (Finset.mem_univ f))))
        rw [compress_nnAny_measured, piKron_Z, colorIndicator_faceSupp] at this
        exact this
    generalize hs2 : 0 = s₂ at h2
    cases h2 with
    | @cons _ _ s s' K' _ _ m hK h3 =>
      obtain ⟨rfl, rfl⟩ : s = 0 ∧ s' = 0 := by omega
      cases h3
      obtain ⟨a, ha⟩ := nnAny_ideal e hn (patGate D) (patGate_unitary D) Finset.univ R K'
        (ext u') m hK
      rw [nnAny_onData, hTm] at ha
      have hMM : patM D *ᵥ (patM D *ᵥ u') = u' := by
        rw [Matrix.mulVec_mulVec, patM_mul_self, Matrix.one_mulVec]
      obtain ⟨z, hz⟩ := hline (u' + patM D *ᵥ u')
        (Submodule.add_mem _ hu (patM_mem h hD hu)) (by rw [Matrix.mulVec_add, hMM, add_comm])
      exact ⟨a * z, by rw [ha, ← ext_add, hz, ext_smul, smul_smul]⟩
  have hP : ∀ s v w, Rounds (nnRound H e hn D R) s v w → IsExt v → IsExt w :=
    fun s v w hr hv => Rounds.isExt (fun c hc => by
      obtain ⟨U, hU, T, rfl⟩ := mem_nnRound H e hn hc
      exact nnCheck_avoids e hn U hU T R) hr hv
  obtain ⟨r', s', z, hs', h'⟩ :=
    exists_clean_round_of IsExt hP hproj (hs.trans_le hr) (isExt_ext v) hrun
  rw [← ext_smul] at h'
  obtain ⟨y, hy⟩ := pattern_cultivation_nn H e hn h hd hR (S.codeSpace.smul_mem z hψ)
    (by rw [Matrix.mulVec_smul, hψM]) (hs'.trans_lt hs) h'
  exact ⟨y * z, fun φ hφ => by rw [hy φ hφ, dotProduct_smul, smul_eq_mul, mul_assoc]⟩

end Cultivation

/-! ### The octagon codes -/

section Octagon

open OctagonCode

/-- A shortcut for the equality of qubits, which keeps the search for instances short. -/
local instance instDecEqQubitNNCultivation (k : ℕ) : DecidableEq (Qubit k) := instDecidableEqSum

/-- **A round of cultivation with nearest-neighbour gates on the octagon codes, at every
distance.** For every `k` there are a pattern `D` of `T` and `T†` and a magic state `ψ` of the
octagon code of distance `2 k + 1` such that, for every number `R ≥ 2 k + 1` of rounds of parities,

* every check of the round `nnRound` (the `X` and the `Z` check of every face, then the check of
  `M`) is an `nnCheck`, so that its two-qubit gates act on neighbours of the square grid
  (`VerifiedCat.nnCheck_adj`);
* at least `2 k + 1` rounds, on any state of the data with the bridges in `|0⟩`, with fewer than
  `2 k + 1` faulty locations in all, each an arbitrary operator on its qubits, leave for every
  outcome a state whose projection onto the code, with the bridges in `|0⟩`, is a multiple of
  `ψ`. -/
theorem octagon_grid_cultivation (k : ℕ) :
    ∃ (D : Finset (Qubit k)) (ψ : (Qubit k → F2) → ℂ), ψ ∈ (code k).toStabCode.codeSpace ∧
      ψ ≠ 0 ∧ patM D *ᵥ ψ = ψ ∧ ∀ R : ℕ, 2 * k + 1 ≤ R →
        (∀ c ∈ nnRound (check k) (Fintype.equivFin (Qubit k)) (card_qubit_pos k) D R,
          ∃ (U : Qubit k → Matrix F2 F2 ℂ) (hU : ∀ q, U q * (U q)ᴴ = 1) (T : Finset (Qubit k)),
            c = nnAny (Fintype.equivFin (Qubit k)) (card_qubit_pos k) U hU T R) ∧
        ∀ (r s : ℕ) (v : (Qubit k → F2) → ℂ)
          (w : (NNQ (Qubit k) (Fintype.card (Qubit k)) → F2) → ℂ),
          2 * k + 1 ≤ r → s < 2 * k + 1 →
          Rounds (List.replicate r (nnRound (check k) (Fintype.equivFin (Qubit k))
            (card_qubit_pos k) D R)).flatten s (ext v) w →
          ∃ y : ℂ, ∀ φ ∈ (code k).toStabCode.codeSpace,
            star (ext (κ := Fin (2 * Fintype.card (Qubit k) - 1)) φ) ⬝ᵥ w =
              y * (star φ ⬝ᵥ ψ) := by
  obtain ⟨D, hD⟩ := exists_pattern (check k) check_mul_transpose linearIndependent_check
  obtain ⟨ψ, h1, h2, h3, -⟩ := exists_magic check_mul_transpose hD odd_card numLogical_code
  exact ⟨D, ψ, h1, h2, h3, fun R hR => ⟨fun c hc => mem_nnRound _ _ _ hc,
    fun r s v w hr hs hrun => pattern_cultivation_nn_noisy (check k) _ _ check_mul_transpose hD
      odd_card numLogical_code distGE_code hR h1 h2 h3 hr hs hrun⟩⟩

end Octagon

end VerifiedCat
