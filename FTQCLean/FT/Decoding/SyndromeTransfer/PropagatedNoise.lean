/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Decoding.SyndromeTransfer.EncodedRecovery

/-!
# Interleaved local channels and logical gates

Push the faults of a noisy circuit to its output by conjugating with ideal gates.
Track the maximum size of a support and the number of errors that can affect one
output site separately. With disjoint layers of arity `r` their bounds at depth `t`
are `r^t` and `1 + r + ... + r^(t-1)`. No coloring of the propagated supports is needed.

Compare Han et al., [arXiv:2609.20537, Appendix A, Eqs. (A10)–(A19)](https://arxiv.org/abs/2609.20537).
Here each error can be a channel, and there is also a direct rule for a unitary with
distinct forward and backward support bounds, even without a given gate decomposition.
-/

open Finset Matrix IndependentNoise
open scoped MatrixOrder ComplexOrder

namespace SyndromeTransfer.LocalChannel

variable {V J : Type} [Fintype V] [DecidableEq V] [Fintype J]
  {m n D r f b : ℕ} {T : Fin m → Finset V} {S : Fin n → Finset V}
  {K : Fin m → J → QubitOp V} {L : Fin n → J → QubitOp V} {η : ℝ} {mode : Charge}

/-- A bound on operator propagation. `R v` lists the allowed outputs for input site
`v`. The forward and backward cardinality bounds need not coincide. -/
structure Influence (U : QubitOp V) (R : V → Finset V) (f b : ℕ) : Prop where
  isometry : Uᴴ * U = 1
  forward : ∀ v, #(R v) ≤ f
  backward : ∀ v, #{u | v ∈ R u} ≤ b
  support : ∀ A : QubitOp V, ∀ X : Finset V, Matrix.IsSupportedOn (X := fun _ : V => F2) A X →
    Matrix.IsSupportedOn (X := fun _ : V => F2) (U * A * Uᴴ) (X.biUnion R)

variable {U : QubitOp V} {R : V → Finset V}

theorem Influence.spread (h : Influence U R f b) (ht : ∀ i, #(T i) ≤ r) (i : Fin m) :
    #((T i).biUnion R) ≤ r * f :=
  calc
    _ ≤ ∑ v ∈ T i, #(R v) := card_biUnion_le
    _ ≤ ∑ _v ∈ T i, f := sum_le_sum fun v _ => h.forward v
    _ = #(T i) * f := by rw [sum_const, smul_eq_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ (ht i)

theorem Influence.incidence (h : Influence U R f b) (ht : ∀ v, #(near T v) ≤ D) (v : V) :
    #(near (fun i => (T i).biUnion R) v) ≤ b * D := by
  let X := univ.filter fun u => v ∈ R u
  have hs : near (fun i => (T i).biUnion R) v ⊆ X.biUnion (near T) := by
    intro i hi
    obtain ⟨u, hu, huv⟩ := mem_biUnion.mp (mem_filter.mp hi).2
    exact mem_biUnion.mpr ⟨u, mem_filter.mpr ⟨mem_univ _, huv⟩,
      mem_filter.mpr ⟨mem_univ _, hu⟩⟩
  calc
    _ ≤ ∑ u ∈ X, #(near T u) := (card_le_card hs).trans card_biUnion_le
    _ ≤ ∑ _u ∈ X, D := sum_le_sum fun u _ => ht u
    _ = #X * D := by rw [sum_const, smul_eq_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ (h.backward v)

omit [Fintype V] in
theorem near_append (T : Fin m → Finset V) (S : Fin n → Finset V) (v : V) :
    #(near (Fin.append T S) v) = #(near T v) + #(near S v) := by
  simp only [near, card_filter, Fin.sum_univ_add, Fin.append_left, Fin.append_right]

/-- The composed channel uses an independent choice of Kraus index at each location. -/
noncomputable def chain (K : Fin m → J → QubitOp V) : KrausFamily (V → F2) (V → F2) :=
  KrausFamily.mk (Fin m → J) (ordered K)

omit [Fintype J] in
theorem ordered_append (K : Fin m → J → QubitOp V) (L : Fin n → J → QubitOp V)
    (u : Fin m → J) (v : Fin n → J) :
    ordered (Fin.append K L) (Fin.append u v) = ordered K u * ordered L v := by
  rw [ordered, List.ofFn_add, List.prod_append]
  change (List.ofFn fun i : Fin m =>
    Fin.append K L (Fin.castAdd n i) (Fin.append u v (Fin.castAdd n i))).prod * _ = _
  simp only [Fin.append_left, Fin.append_right, ordered]

theorem chain_append (K : Fin m → J → QubitOp V) (L : Fin n → J → QubitOp V) :
    (chain (Fin.append K L)).map = (chain K).map ∘ₗ (chain L).map := by
  refine LinearMap.ext fun x => ?_
  rw [LinearMap.comp_apply, ← KrausFamily.map_comp, KrausFamily.map_apply, KrausFamily.map_apply]
  symm
  refine Fintype.sum_equiv (Fin.appendEquiv m n) _ _ fun ⟨u, v⟩ => ?_
  change (ordered K u * ordered L v) * x * (ordered K u * ordered L v)ᴴ =
    ordered (Fin.append K L) (Fin.append u v) * x * (ordered (Fin.append K L) (Fin.append u v))ᴴ
  rw [ordered_append]

theorem Noise.append (hK : Noise T K η mode) (hL : Noise S L η mode) :
    Noise (Fin.append T S) (Fin.append K L) η mode := by
  constructor
  · intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [Fin.append_left, hK.complete]
    · simp only [Fin.append_right, hL.complete]
  · intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa only [Fin.append_left] using hK.support j
    · simpa only [Fin.append_right] using hL.support j
  · intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa only [Fin.append_left] using hK.small j
    · simpa only [Fin.append_right] using hL.small j

/-- Push a location to the output of an ideal unitary. -/
noncomputable def push (U : QubitOp V) (K : Fin m → J → QubitOp V) (i : Fin m) (j : J) :=
  U * K i j * Uᴴ

omit [Fintype J] in
theorem ordered_push (hU : Uᴴ * U = 1) (K : Fin m → J → QubitOp V) (u : Fin m → J) :
    ordered (push U K) u * U = U * ordered K u := by
  induction m with
  | zero => simp [ordered]
  | succ m ih =>
    have hi := ih (fun i => K i.succ) (fun i => u i.succ)
    simp only [ordered, List.ofFn_succ, List.prod_cons, push] at hi ⊢
    rw [Matrix.mul_assoc, hi, ← Matrix.mul_assoc, Matrix.mul_assoc _ Uᴴ, hU, Matrix.mul_one,
      Matrix.mul_assoc]

theorem map_push (hU : Uᴴ * U = 1) (K : Fin m → J → QubitOp V) :
    (chain (push U K)).map ∘ₗ (KrausFamily.single U).map =
      (KrausFamily.single U).map ∘ₗ (chain K).map := by
  refine LinearMap.ext fun x => ?_
  simp only [LinearMap.comp_apply, KrausFamily.map_single]
  simp only [chain, KrausFamily.map_apply, Matrix.mul_sum, Matrix.sum_mul]
  refine sum_congr rfl fun i _ => ?_
  change ordered (push U K) i * (U * x * Uᴴ) * (ordered (push U K) i)ᴴ =
    U * (ordered K i * x * (ordered K i)ᴴ) * Uᴴ
  have hh := congrArg Matrix.conjTranspose (ordered_push hU K i)
  rw [conjTranspose_mul, conjTranspose_mul] at hh
  simp only [Matrix.mul_assoc]
  rw [hh, ← Matrix.mul_assoc (ordered (push U K) i), ordered_push hU, Matrix.mul_assoc]

private theorem sum_push (hU : Uᴴ * U = 1) (A : J → QubitOp V) :
    ∑ j, (U * A j * Uᴴ)ᴴ * (U * A j * Uᴴ) = U * (∑ j, (A j)ᴴ * A j) * Uᴴ := by
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine sum_congr rfl fun j _ => ?_
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Uᴴ U, hU, Matrix.one_mul]

/-- Conjugation cannot increase the diamond distance to the identity. -/
theorem diamondNorm_push_le (hU : Uᴴ * U = 1) (K : Fin m → J → QubitOp V) (i : Fin m) :
    diamondNorm ((KrausFamily.mk J (push U K i)).map - LinearMap.id) ≤
      diamondNorm ((KrausFamily.mk J (K i)).map - LinearMap.id) := by
  have hu := mul_eq_one_comm.mp hU
  let F := (KrausFamily.single U).map
  let G := (KrausFamily.single Uᴴ).map
  let E := (KrausFamily.mk J (K i)).map - LinearMap.id
  have hf : diamondNorm F ≤ 1 := diamondNorm_map_le_one
    ((Fintype.sum_unique (ι := Unit) _).trans hU)
  have hg : diamondNorm G ≤ 1 := diamondNorm_map_le_one
    ((Fintype.sum_unique (ι := Unit) _).trans (by
      change (Uᴴ)ᴴ * Uᴴ = 1
      rw [conjTranspose_conjTranspose, hu]))
  have he : (KrausFamily.mk J (push U K i)).map - LinearMap.id = F ∘ₗ (E ∘ₗ G) := by
    apply LinearMap.ext
    intro X
    simp only [F, G, E, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply,
      KrausFamily.map_single, conjTranspose_conjTranspose, Matrix.mul_sub, Matrix.sub_mul]
    have hclean : U * (Uᴴ * X * U) * Uᴴ = X := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, hu, Matrix.mul_one, ← Matrix.mul_assoc, hu,
        Matrix.one_mul]
    rw [hclean, KrausFamily.map_apply, KrausFamily.map_apply, Matrix.mul_sum, Matrix.sum_mul]
    refine congrArg (· - X) (sum_congr rfl fun j _ => ?_)
    change U * K i j * Uᴴ * X * (U * K i j * Uᴴ)ᴴ = U * (K i j * _ * (K i j)ᴴ) * Uᴴ
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [he]
  exact (diamondNorm_comp_le F _).trans
    ((mul_le_of_le_one_left (diamondNorm_nonneg _) hf).trans
      ((diamondNorm_comp_le E G).trans (mul_le_of_le_one_right (diamondNorm_nonneg _) hg)))

/-- Conjugating *every* Kraus operator by the same ideal unitary preserves the
operator-valued strength, with new supports given by the forward influence sets. -/
theorem Noise.push (hK : Noise T K η mode) (h : Influence U R f b) :
    Noise (fun i => (T i).biUnion R) (LocalChannel.push U K) η mode := by
  have hU := h.isometry
  have hu := mul_eq_one_comm.mp hU
  constructor
  · intro i
    unfold LocalChannel.push
    rw [sum_push hU (K i), hK.complete, Matrix.mul_one, hu]
  · exact fun i j => h.support _ _ (hK.support i j)
  · intro i
    cases mode with
    | joint => exact (diamondNorm_push_le hU K i).trans (hK.small i)
    | paired =>
      obtain ⟨c, hc, he⟩ := hK.small i
      refine ⟨c, hc, ?_⟩
      have hd (j : J) : LocalChannel.push U K i j - c j • 1 =
          U * (K i j - c j • 1) * Uᴴ := by
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hu]
        rfl
      simp_rw [hd]
      rw [sum_push hU (fun j => K i j - c j • 1)]
      have hm := (Matrix.le_iff.mp he).mul_mul_conjTranspose_same U
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_one, hu] at hm
      exact Matrix.le_iff.mpr hm

/-- Exact decomposition of a noisy implementation `P` into the ideal unitary `W`
followed by a sequence of local errors of arity at most `r`, with at most `D` of
them meeting any site. `J` is the common Kraus label set for a single location. -/
structure Effective (J : Type) [Fintype J] (P : KrausFamily (V → F2) (V → F2))
    (W : QubitOp V) (D r : ℕ) (η : ℝ) (mode : Charge := .paired) : Prop where
  isometry : Wᴴ * W = 1
  decomp : ∃ (m : ℕ) (T : Fin m → Finset V) (K : Fin m → J → QubitOp V),
    Noise T K η mode ∧ (∀ v, #(near T v) ≤ D) ∧ (∀ i, #(T i) ≤ r) ∧
    P.map = (chain K).map ∘ₗ (KrausFamily.single W).map

variable {P : KrausFamily (V → F2) (V → F2)} {W : QubitOp V}

/-- A noiseless starting point, with no error locations. -/
theorem Effective.start (J : Type) [Fintype J] (hW : Wᴴ * W = 1) (η : ℝ) :
    Effective J (KrausFamily.single W) W 0 1 η mode := by
  let T : Fin 0 → Finset V := Fin.elim0
  let K : Fin 0 → J → QubitOp V := Fin.elim0
  refine ⟨hW, 0, T, K, ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩, ?_,
    fun i => i.elim0, ?_⟩
  · intro v
    simp [near]
  · refine LinearMap.ext fun x => ?_
    rw [LinearMap.comp_apply, KrausFamily.map_apply (chain K)]
    change _ = ∑ i : Fin 0 → J, ordered K i * _ * (ordered K i)ᴴ
    simp [ordered]

/-- One layer with arbitrary bounded influence, followed by an arbitrary ordered
noise layer. For a disjoint layer with `f = b = s` and `d = 1` this yields the recurrences
`D' = 1 + s D` and `r' = max s (r s)`. -/
theorem Effective.step (h : Effective J P W D r η mode) (hU : Influence U R f b)
    {d s : ℕ} (hL : Noise S L η mode) (hd : ∀ v, #(near S v) ≤ d) (hs : ∀ i, #(S i) ≤ s) :
    Effective J ((chain L).comp ((KrausFamily.single U).comp P)) (U * W)
      (d + b * D) (max s (r * f)) η mode := by
  obtain ⟨m, T, K, hK, hD, hr, he⟩ := h.decomp
  refine ⟨?_, n + m, _, _, hL.append (hK.push hU), ?_, ?_, ?_⟩
  · rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ, hU.isometry,
      Matrix.one_mul, h.isometry]
  · intro v
    rw [near_append]
    exact add_le_add (hd v) (hU.incidence hD v)
  · intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [Fin.append_left]
      exact (hs j).trans (le_max_left _ _)
    · rw [Fin.append_right]
      exact (hU.spread hr j).trans (le_max_right _ _)
  · have hUW : (KrausFamily.single (U * W)).map =
        (KrausFamily.single U).map ∘ₗ (KrausFamily.single W).map := by
      refine LinearMap.ext fun x => ?_
      simp only [KrausFamily.map_single, LinearMap.comp_apply, conjTranspose_mul, Matrix.mul_assoc]
    rw [chain_append, hUW]
    refine LinearMap.ext fun x => ?_
    simp only [KrausFamily.map_comp, he, LinearMap.comp_apply]
    exact congrArg (chain L).map (LinearMap.congr_fun (map_push hU.isometry K).symm
      ((KrausFamily.single W).map x))

/-- The support and incidence estimates can be weakened without changing the
physical description of the process. -/
theorem Effective.mono (h : Effective J P W D r η mode) {D' r' : ℕ} (hD : D ≤ D') (hr : r ≤ r') :
    Effective J P W D' r' η mode := by
  obtain ⟨m, T, K, hK, hd, hs, he⟩ := h.decomp
  exact ⟨h.isometry, m, T, K, hK, fun v => (hd v).trans hD, fun i => (hs i).trans hr, he⟩

/-- One ideal layer of disjoint local gates with an explicit arity bound. -/
structure Layer (T : Fin m → Finset V) (G : Fin m → QubitOp V) (r : ℕ) : Prop where
  arity : 1 ≤ r
  size : ∀ i, #(T i) ≤ r
  disjoint : ∀ i j, i ≠ j → Disjoint (T i) (T j)
  unitary : ∀ i, (G i)ᴴ * G i = 1
  support : ∀ i, Matrix.IsSupportedOn (X := fun _ : V => F2) (G i) (T i)

variable {G : Fin m → QubitOp V}

/-- A live gate on `v` supplies all possible outputs. An idle site influences itself. -/
def mates (T : Fin m → Finset V) (v : V) : Finset V :=
  univ.filter fun w => v = w ∨ ∃ i, v ∈ T i ∧ w ∈ T i

theorem mem_mates {v w : V} : w ∈ mates T v ↔ v = w ∨ ∃ i, v ∈ T i ∧ w ∈ T i := by
  simp [mates]

theorem mem_mates_comm {v w : V} : w ∈ mates T v ↔ v ∈ mates T w := by
  simp only [mem_mates]
  exact or_congr eq_comm (exists_congr fun _ => and_comm)

theorem Layer.mates_eq (h : Layer T G r) {v : V} {i : Fin m} (hv : v ∈ T i) :
    mates T v = T i := by
  ext w
  rw [mem_mates]
  refine ⟨?_, fun hw => Or.inr ⟨i, hv, hw⟩⟩
  rintro (rfl | ⟨j, hj, hw⟩)
  · exact hv
  · have he : i = j := Classical.byContradiction fun hne =>
      disjoint_left.mp (h.disjoint i j hne) hv hj
    rwa [he]

theorem Layer.card_mates (h : Layer T G r) (v : V) : #(mates T v) ≤ r := by
  by_cases hv : ∃ i, v ∈ T i
  · obtain ⟨i, hi⟩ := hv
    rw [h.mates_eq hi]
    exact h.size i
  · have he : mates T v = {v} := by
      ext w
      rw [mem_mates, mem_singleton]
      exact ⟨fun x => (x.resolve_right (fun ⟨i, hi, _⟩ => hv ⟨i, hi⟩)).symm,
        fun x => Or.inl x.symm⟩
    rw [he, card_singleton]
    exact h.arity

theorem Layer.cover (h : Layer T G r) (X : Finset V) (i : Fin m) :
    T i ⊆ X.biUnion (mates T) ∨ Disjoint (T i) (X.biUnion (mates T)) := by
  rw [or_iff_not_imp_right]
  intro hn
  obtain ⟨w, hw, hw'⟩ := not_disjoint_iff.mp hn
  obtain ⟨v, hv, hv'⟩ := mem_biUnion.mp hw'
  have hm := mem_mates_comm.mp hv'
  rw [h.mates_eq hw] at hm
  exact fun u hu => mem_biUnion.mpr ⟨v, hv, by rwa [h.mates_eq hm]⟩

theorem Layer.influence (h : Layer T G r) : Influence (List.ofFn G).prod (mates T) r r := by
  constructor
  · refine List.prod_induction (fun A : QubitOp V => Aᴴ * A = 1) ?_ ?_ ?_
    · intro A B hA hB
      rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Aᴴ, hA, Matrix.one_mul, hB]
    · rw [conjTranspose_one, Matrix.one_mul]
    · intro A hA
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hA
      exact h.unitary i
  · exact h.card_mates
  · intro v
    have he : univ.filter (fun u => v ∈ mates T u) = mates T v := by
      ext u
      rw [mem_filter, and_iff_right (mem_univ _), mem_mates_comm]
    rw [he]
    exact h.card_mates v
  · intro A X hA
    let Y := X.biUnion (mates T)
    let supported (B : QubitOp V) := Matrix.IsSupportedOn (X := fun _ : V => F2) B Y
    have hs : X ⊆ Y := fun v hv => mem_biUnion.mpr ⟨v, hv, mem_mates.mpr (Or.inl rfl)⟩
    refine List.prod_induction (l := List.ofFn G)
      (fun U : QubitOp V => ∀ B, supported B → supported (U * B * Uᴴ))
      ?_ ?_ ?_ A (hA.mono hs)
    · intro U W hU hW B hB
      have hx := hU _ (hW B hB)
      simpa only [conjTranspose_mul, Matrix.mul_assoc] using hx
    · intro B hB
      rwa [conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
    · intro U hU B hB
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hU
      rcases h.cover X i with hi | hi
      · have hg := (h.support i).mono hi
        exact (hg.mul hB).mul hg.conjTranspose
      · rw [(h.support i).commute_of_disjoint hB hi, Matrix.mul_assoc,
          mul_eq_one_comm.mp (h.unitary i), Matrix.mul_one]
        exact hB

/-- For disjoint supports, applying a local noise channel after each gate is
exactly the same as applying all the noise channels after the ideal layer. -/
theorem Layer.interleaved (h : Layer T G r) (hK : Noise T K η mode) (u : Fin m → J) :
    ordered (fun i j => K i j * G i) u = ordered K u * (List.ofFn G).prod := by
  induction m with
  | zero => simp [ordered]
  | succ m ih =>
    have ht : Layer (fun i : Fin m => T i.succ) (fun i => G i.succ) r :=
      ⟨h.arity, fun i => h.size i.succ, fun i j hn =>
        h.disjoint _ _ (Fin.succ_injective _ |>.ne hn),
        fun i => h.unitary i.succ, fun i => h.support i.succ⟩
    have hk : Noise (fun i : Fin m => T i.succ) (fun i => K i.succ) η mode :=
      ⟨fun i => hK.complete i.succ, fun i => hK.support i.succ, fun i => hK.small i.succ⟩
    have hi := ih ht hk (fun i => u i.succ)
    have hc : Commute (G 0) (List.ofFn fun i : Fin m => K i.succ (u i.succ)).prod := by
      refine List.prod_induction (Commute (G 0)) (fun _ _ hx hy => hx.mul_right hy)
        (Commute.one_right _) ?_
      intro A hA
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hA
      exact (h.support 0).commute_of_disjoint (hK.support i.succ _) (h.disjoint _ _
        (Fin.succ_ne_zero _).symm)
    rw [ordered] at hi
    simp only [ordered, List.ofFn_succ, List.prod_cons]
    rw [hi]
    unfold ordered
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (G 0), hc.eq]
    simp only [Matrix.mul_assoc]

/-- Actual noisy layer with explicit physical Kraus operators `K i j * G i`. -/
noncomputable def noisy (G : Fin m → QubitOp V) (K : Fin m → J → QubitOp V) :
    KrausFamily (V → F2) (V → F2) :=
  chain fun i j => K i j * G i

theorem Layer.noisy_map (h : Layer T G r) (hK : Noise T K η mode) :
    (noisy G K).map = (chain K).map ∘ₗ (KrausFamily.single (List.ofFn G).prod).map := by
  refine LinearMap.ext fun x => ?_
  rw [LinearMap.comp_apply, KrausFamily.map_single]
  simp only [noisy, chain, KrausFamily.map_apply]
  refine sum_congr rfl fun i _ => ?_
  change ordered (fun i j => K i j * G i) i * x * (ordered (fun i j => K i j * G i) i)ᴴ =
    ordered K i * ((List.ofFn G).prod * x * (List.ofFn G).prodᴴ) * (ordered K i)ᴴ
  rw [h.interleaved hK]
  simp only [conjTranspose_mul, Matrix.mul_assoc]

/-- Depth-dependent incidence estimate for adding a disjoint noisy layer. -/
theorem Effective.layer {t : ℕ} (h : Effective J P W (∑ i ∈ range t, r ^ i) (r ^ t) η mode)
    (hg : Layer T G r) (hK : Noise T K η mode) :
    Effective J ((noisy G K).comp P) ((List.ofFn G).prod * W)
      (∑ i ∈ range (t + 1), r ^ i) (r ^ (t + 1)) η mode := by
  have hd : ∀ v, #(near T v) ≤ 1 :=
    near_le_of_layers (fun _ => (0 : Fin 1)) (fun i j _ => hg.disjoint i j)
  have hs := h.step hg.influence hK hd hg.size
  have h₁ : 1 + r * ∑ i ∈ range t, r ^ i = ∑ i ∈ range (t + 1), r ^ i := by
    rw [sum_range_succ', pow_zero, add_comm, Finset.mul_sum]
    exact congrArg (· + 1) (sum_congr rfl fun i _ => (pow_succ' r i).symm)
  have h₂ : max r (r ^ t * r) = r ^ (t + 1) := by
    rw [pow_succ, max_eq_right (Nat.le_mul_of_pos_left _ (pow_pos hg.arity _))]
  rw [h₁, h₂] at hs
  obtain ⟨m', T', K', hK', hD', hr', he⟩ := hs.decomp
  refine ⟨hs.isometry, m', T', K', hK', hD', hr', Eq.trans ?_ he⟩
  refine LinearMap.ext fun x => ?_
  rw [KrausFamily.map_comp, hg.noisy_map hK, LinearMap.comp_apply, KrausFamily.map_comp,
    KrausFamily.map_comp]

/-- A finite sequence of actual noisy layers, each specified gate by gate. The index
`t` is depth. The pair of outputs comprises the noisy channel and the ideal unitary. -/
inductive Circuit (J : Type) [Fintype J] (V : Type) [Fintype V] [DecidableEq V]
    (r : ℕ) (η : ℝ) (mode : Charge) : ℕ → KrausFamily (V → F2) (V → F2) → QubitOp V → Prop
  | empty : Circuit J V r η mode 0 (KrausFamily.single 1) 1
  | next {t m : ℕ} {P : KrausFamily (V → F2) (V → F2)} {W : QubitOp V}
      {T : Fin m → Finset V} {G : Fin m → QubitOp V} {K : Fin m → J → QubitOp V}
      (prev : Circuit J V r η mode t P W) (hg : Layer T G r) (hk : Noise T K η mode) :
      Circuit J V r η mode (t + 1) ((noisy G K).comp P) ((List.ofFn G).prod * W)

/-- No reordering or recoloring of the propagated errors is required. -/
theorem Circuit.effective {t : ℕ} (h : Circuit J V r η mode t P W) :
    Effective J P W (∑ i ∈ range t, r ^ i) (r ^ t) η mode := by
  induction h with
  | empty =>
    rw [pow_zero, range_zero, sum_empty]
    exact Effective.start J (by rw [conjTranspose_one, Matrix.one_mul]) η
  | next _ hg hk ih => exact ih.layer hg hk

open ClusterChannels

variable {κ k l : Type} [Fintype κ] [DecidableEq κ] [Fintype k] [DecidableEq k]
  [Fintype l] [DecidableEq l] {A : QCode (V → F2)} {B : StabCode V}
  {M : κ → Pauli V} {C : (κ → F2) → Symp V F2}

/-- **Noisy logical implementation.** If the ideal circuit acts as the logical
isometry `Y`, the actual noisy circuit followed by ideal syndrome recovery implements
`Y` with a finite half-diamond error. Apply to `Circuit.effective` for a depth-`t`
circuit and to `Implements.comp` for a sequence of such protected operations. -/
theorem Effective.implements (h : Effective J P W D r η mode) (Uin : Encoder A k)
    (Uout : Encoder B.codeSpace l) {Y : Matrix l k ℂ}
    (hY : Yᴴ * Y = 1) (hideal : W * Uin.toMatrix = Uout.toMatrix * Y)
    (hM : B.IsGeneratedBy M) (hC : IsMinWeight M C)
    {w a : ℕ} (hw : ∀ i, Symp.weight (M i).toSymp ≤ w)
    (ha : ∀ v, #{i | v ∈ Symp.support (M i).toSymp} ≤ a)
    {p z : ℝ} (hrate : Rates (a * (w - 1)) (mode.copies * D) r mode.copies η p z)
    {d : ℕ} (hd : B.DistGE d) :
    Implements Uin Uout ((KrausFamily.mk (κ → F2) (correct M C)).comp P)
      (KrausFamily.single Y) (Real.exp (z ^ mode.distance d * (Fintype.card V * p)) - 1) := by
  obtain ⟨m, T, K, hK, hD, hr, he⟩ := h.decomp
  have hi := Implements.isometry h.isometry hY hideal
  have hi' := hi.protect (hK.process_isTP hM) (hK.diamond Uout hM hC hw ha hD hr hrate hd)
  rw [zero_add] at hi'
  have he' : ((KrausFamily.mk (κ → F2) (correct M C)).comp P).map =
      ((process M C (ordered K)).comp (KrausFamily.single W)).map := by
    refine LinearMap.ext fun x => ?_
    rw [KrausFamily.map_comp, he, LinearMap.comp_apply, KrausFamily.map_comp,
      process, KrausFamily.map_comp]
    rfl
  refine ⟨KrausFamily.isTP_iff_forall_trace_map.mpr fun x => ?_, hi'.logical, ?_⟩
  · rw [he', KrausFamily.trace_map hi'.physical]
  · rw [he']
    exact hi'.bound

end SyndromeTransfer.LocalChannel
