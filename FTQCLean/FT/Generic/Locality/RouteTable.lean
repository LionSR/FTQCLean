/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.Locality.Route
import FTQCLean.FT.Generic.Scheduling.TableWait
import FTQCLean.FT.MeasurementFree.General.Kit.Code

/-!
# The gadget table with routed `CNOT`s (Section 15.2.2)

A block gets additional ancillas, and every `CNOT` of the gadgets of a table runs along a path of
them. The code of the larger block is the code of the block next to arbitrary basis states of the
additional ancillas. A run of a routed gadget with `s` faults is a combination of runs of the gadget
with at most `s` faults, so the routed table is fault tolerant if the lists of the table satisfy the
properties of `Kit.ofTableW_isFTFOn`.

## Main definitions

* `KitRoute.dataEmb`: the qubits of several blocks among those of the larger blocks.
* `Kit.routeTable`: the gadget table with routed `CNOT`s, in time steps with a wait location on
  every idle qubit.

## Main statements

* `KitRoute.route_mem_outs`, `KitRoute.route_mem_outs1`: routed lists satisfy the GPP, the GCP, the
  ECRP and the ECCP if the lists do.
* `Kit.routeTable_isFTF`, `Kit.routeTable_fragLocal`, `Kit.routeTable_inTimeSteps`: the properties
  of the routed table.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 15.2.2; Definitions 10.1, 10.5, 10.10, 10.11, 10.17, 10.18.
-/

open Finset Matrix

namespace HilbertMB

open HilbertStrip

namespace KitRoute

open Wire Kit StabKit KitCode KitMeas

/-! ### The code of the larger blocks -/

/-- **The qubits of the blocks among those of the larger blocks.** -/
def dataEmb (B V X : Type) : B × V ↪ B × (V ⊕ X) :=
  ⟨Prod.map id Sum.inl, Function.injective_id.prodMap Sum.inl_injective⟩

/-- An additional ancilla is not a qubit of the blocks. -/
theorem inr_notMem_range {B V X : Type} (b : B) (x : X) :
    (b, Sum.inr x) ∉ Set.range (dataEmb B V X) := by
  rintro ⟨_, h⟩
  exact Sum.inl_ne_inr (congrArg Prod.snd h)

/-- A property of the additional ancillas. -/
theorem forall_notMem_range {B V X : Type} {p : B × (V ⊕ X) → Prop} :
    (∀ v, v ∉ Set.range (dataEmb B V X) → p v) ↔ ∀ b x, p (b, .inr x) :=
  ⟨fun h b x => h _ (inr_notMem_range b x), fun h => by
    rintro ⟨b, v | x⟩ hv
    · exact absurd ⟨(b, v), rfl⟩ hv
    · exact h b x⟩

section Code

variable {V X Rq B : Type} [Fintype V] [DecidableEq V] [Fintype X] [DecidableEq X] [Fintype Rq]
  [DecidableEq Rq] [Fintype B] [DecidableEq B] (Cq : BlockCode (V → F2) F2 Rq)

/-- The basis state of the additional ancillas in the syndromes of the larger blocks. -/
def ancZ (ρ : B → Rq × (X → F2)) (v : B × (V ⊕ X)) : F2 := Sum.elim (fun _ => 0) (ρ v.1).2 v.2

omit [DecidableEq B] in
/-- **The encoded states of the larger blocks** are those of the blocks next to basis states of the
additional ancillas. -/
theorem encCol_qubitCode (ρ : B → Rq × (X → F2)) : encCol (qubitCode (Bt := X) Cq) ρ =
    ket (dataEmb B V X) (ancZ ρ) (encCol Cq fun b => (ρ b).1) := by
  classical
  ext q l
  rw [ket_apply]
  change star (∏ b, (qubitCode (Bt := X) Cq).D (l b, ρ b) fun a => q (b, a)) = _
  have h : (∀ b ∈ univ, (ρ b).2 = (fun a => q (b, a)) ∘ Sum.inr) ↔
      ∀ v, v ∉ Set.range (dataEmb B V X) → q v = ancZ ρ v := by
    rw [forall_notMem_range]
    exact ⟨fun h b x => (congrFun (h b (mem_univ b)) x).symm,
      fun h b _ => funext fun x => (h b x).symm⟩
  rw [prod_congr rfl fun b _ => qubitCode_D_apply Cq (l b) (ρ b) fun a => q (b, a),
    prod_ite_zero]
  by_cases h1 : ∀ v, v ∉ Set.range (dataEmb B V X) → q v = ancZ ρ v
  · rw [ite_eq_left (h.2 h1), ite_eq_left h1]
    rfl
  · rw [ite_eq_right fun h2 => h1 (h.1 h2), ite_eq_right h1, star_zero]

/-- The encoded states of one larger block. -/
theorem enc1_qubitCode (ρ : Rq × (X → F2)) : enc1 (qubitCode (Bt := X) Cq) ρ =
    ket Function.Embedding.inl (Sum.elim 0 ρ.2) (enc1 Cq ρ.1) := by
  classical
  ext q l
  rw [ket_apply]
  change star ((qubitCode (Bt := X) Cq).D (l, ρ) q) = _
  have h : ρ.2 = q ∘ Sum.inr ↔ ∀ v : V ⊕ X, v ∉ Set.range Function.Embedding.inl →
      q v = (Sum.elim 0 ρ.2 : V ⊕ X → F2) v := by
    refine ⟨fun h => ?_, fun h => funext fun x => (h (.inr x) fun ⟨_, h⟩ =>
      Sum.inl_ne_inr h).symm⟩
    rintro (v | x) hv
    · exact absurd ⟨v, rfl⟩ hv
    · exact (congrFun h x).symm
  rw [qubitCode_D_apply]
  by_cases h1 : ρ.2 = q ∘ Sum.inr
  · rw [ite_eq_left h1, ite_eq_left (h.1 h1)]
    rfl
  · rw [ite_eq_right h1, ite_eq_right fun h2 => h1 (h.2 h2), star_zero]

variable {pass : ℕ → Rq → Prop} {Cq}

/-- **The outputs of the gadgets on the larger blocks.** -/
theorem ket_mem_outs {r : B → ℕ} {𝓛 : Set (Matrix (B → F2) (B → F2) ℂ)}
    {T : Matrix (B × V → F2) (B → F2) ℂ} (hT : T ∈ outs Cq pass r 𝓛) (z : B × (V ⊕ X) → F2) :
    ket (dataEmb B V X) z T ∈ outs (qubitCode (Bt := X) Cq) (fun r x => pass r x.1) r 𝓛 := by
  induction hT using Submodule.span_induction with
  | mem T hT =>
    obtain ⟨ρ, hρ, L, hL, rfl⟩ := hT
    refine Submodule.subset_span ⟨fun b => (ρ b, fun x => z (b, .inr x)), hρ, L, hL, ?_⟩
    rw [encCol_qubitCode, ket_mul]
    refine ket_congr ?_ _
    exact forall_notMem_range.2 fun b x => rfl
  | zero =>
    rw [ket_zero]
    exact zero_mem _
  | add T T' _ _ h h' =>
    rw [ket_add]
    exact add_mem h h'
  | smul c T _ h =>
    rw [ket_smul]
    exact Submodule.smul_mem _ c h

/-- The outputs of the error correction on one larger block. -/
theorem ket_mem_outs1 {s : ℕ} {𝓛 : Set (Matrix F2 F2 ℂ)} {T : Matrix (V → F2) F2 ℂ}
    (hT : T ∈ outs1 Cq pass s 𝓛) (z : V ⊕ X → F2) : ket Function.Embedding.inl z T ∈
      outs1 (qubitCode (Bt := X) Cq) (fun r x => pass r x.1) s 𝓛 := by
  induction hT using Submodule.span_induction with
  | mem T hT =>
    obtain ⟨ρ, hρ, L, hL, rfl⟩ := hT
    refine Submodule.subset_span ⟨(ρ, fun x => z (.inr x)), hρ, L, hL, ?_⟩
    rw [enc1_qubitCode, ket_mul]
    refine ket_congr (fun v hv => ?_) _
    rcases v with v | x
    · exact absurd ⟨v, rfl⟩ hv
    · rfl
  | zero =>
    rw [ket_zero]
    exact zero_mem _
  | add T T' _ _ h h' =>
    rw [ket_add]
    exact add_mem h h'
  | smul c T _ h =>
    rw [ket_smul]
    exact Submodule.smul_mem _ c h

/-- **Waiting qubits of the larger blocks do not spread errors** if those of the blocks do not. -/
theorem waits_mem_outs (hm : ∀ r r' x, r ≤ r' → pass r x → pass r' x) {r : B → ℕ}
    {Q : Finset (V ⊕ X)} {ρ : B → Rq × (X → F2)}
    (hw : ∀ N : Matrix (B × V → F2) (B × V → F2) ℂ,
      Matrix.IsSupportedOn (X := fun _ : B × V => F2) N (univ ×ˢ Q.toLeft) →
        N * encCol Cq (fun b => (ρ b).1) ∈ outs Cq pass (fun b => r b + #Q.toLeft) {1})
    {M : Matrix (B × (V ⊕ X) → F2) (B × (V ⊕ X) → F2) ℂ}
    (hM : Matrix.IsSupportedOn (X := fun _ : B × (V ⊕ X) => F2) M
      (univ.filter fun v => v.2 ∈ Q)) :
    M * encCol (qubitCode (Bt := X) Cq) ρ ∈
      outs (qubitCode (Bt := X) Cq) (fun r x => pass r x.1) (fun b => r b + #Q) {1} := by
  rw [encCol_qubitCode]
  refine Submodule.span_le.2 ?_ (mul_ket_mem_span_supported (dataEmb B V X) hM (ancZ ρ) _)
  rintro _ ⟨N, z', hN, rfl⟩
  refine ket_mem_outs (outs_mono Cq (fun b x => hm _ _ x (Nat.add_le_add_left card_toLeft_le _))
    subset_rfl (hw N (hN.mono fun v hv => ?_))) z'
  exact mem_product.2 ⟨mem_univ _, mem_toLeft.2 (mem_filter.1 (mem_filter.1 hv).2).2⟩

/-! ### Routed lists on encoded states -/

variable {Bc : Type} {θ : Bc → F2} {D : ℕ}

/-- **A routed gadget satisfies the GPP and the GCP** (Gottesman, Definitions 10.10, 10.11) if the
gadget does. -/
theorem route_mem_outs {path : B × V → B × V → List (B × (V ⊕ X))}
    (hpath : ∀ a b, (path a b).Nodup ∧ ∀ x ∈ path a b, x ∉ Set.range (dataEmb B V X))
    (hD : ∀ a b, 4 * (path a b).length + 2 ≤ D) (hD1 : 1 ≤ D) {P : List (MLoc (B × V) Bc)}
    (hP : ∀ k ∈ P, k.Ok) {s : ℕ} {r' : ℕ → F2} {M : Matrix (B × (V ⊕ X) → F2) (B × (V ⊕ X) → F2) ℂ}
    (h : MRun id θ 0 (route (dataEmb B V X) path D P) s 0 r' M) (ρ : B → Rq × (X → F2))
    {r₁ : B → ℕ} {𝓛 : Set (Matrix (B → F2) (B → F2) ℂ)}
    (hN : ∀ s' ≤ s, ∀ N : Matrix (B × V → F2) (B × V → F2) ℂ,
      MRun id θ 0 P s' 0 (fun i => r' (D * i)) N →
        N * encCol Cq (fun b => (ρ b).1) ∈ outs Cq pass r₁ 𝓛) :
    M * encCol (qubitCode (Bt := X) Cq) ρ ∈
      outs (qubitCode (Bt := X) Cq) (fun r x => pass r x.1) r₁ 𝓛 := by
  rw [encCol_qubitCode]
  refine Submodule.span_le.2 ?_ (route_run hpath hD hD1 hP (j := 0) h (ancZ ρ) _)
  rintro _ ⟨s', hs, N, z', hN', rfl⟩
  exact ket_mem_outs (hN s' hs N hN') z'

/-- **A routed error correction satisfies the ECRP and the ECCP** (Gottesman, Definitions 10.17,
10.18) if the error correction does. -/
theorem route_mem_outs1 {path : V → V → List (V ⊕ X)}
    (hpath : ∀ a b, (path a b).Nodup ∧
      ∀ x ∈ path a b, x ∉ Set.range (Function.Embedding.inl : V ↪ V ⊕ X))
    (hD : ∀ a b, 4 * (path a b).length + 2 ≤ D) (hD1 : 1 ≤ D) {P : List (MLoc V Bc)}
    (hP : ∀ k ∈ P, k.Ok) {s : ℕ} {r' : ℕ → F2} {M : Matrix (V ⊕ X → F2) (V ⊕ X → F2) ℂ}
    (h : MRun id θ 0 (route Function.Embedding.inl path D P) s 0 r' M) (ρ : Rq × (X → F2)) {r₁ : ℕ}
    {𝓛 : Set (Matrix F2 F2 ℂ)}
    (hN : ∀ s' ≤ s, ∀ N : Matrix (V → F2) (V → F2) ℂ,
      MRun id θ 0 P s' 0 (fun i => r' (D * i)) N → N * enc1 Cq ρ.1 ∈ outs1 Cq pass r₁ 𝓛) :
    M * enc1 (qubitCode (Bt := X) Cq) ρ ∈
      outs1 (qubitCode (Bt := X) Cq) (fun r x => pass r x.1) r₁ 𝓛 := by
  rw [enc1_qubitCode]
  refine Submodule.span_le.2 ?_ (route_run hpath hD hD1 hP (j := 0) h (Sum.elim 0 ρ.2) _)
  rintro _ ⟨s', hs, N, z', hN', rfl⟩
  exact ket_mem_outs1 (hN s' hs N hN') z'

end Code

/-! ### Routed lists as programs -/

section Lists

variable {V W Bc : Type} {ι : V ↪ W} {path : V → V → List W} {D : ℕ} {u : Prop}

/-- **A routed list is a program over the alphabet** if the list is. -/
theorem fits_route (hpath : ∀ a b, (path a b).Nodup ∧ ∀ x ∈ path a b, x ∉ Set.range ι)
    {P : List (MLoc V Bc)} (hP : Fits u P) : Fits u (route ι path D P) := fun k hk => by
  rcases mem_route hk with ⟨x, rfl⟩ | ⟨k₀, h₀, hc, rfl⟩ | ⟨a, b, x, y, h₀, rfl, hi⟩
  · exact ⟨trivial, fun _ h => nomatch h⟩
  · refine ⟨?_, fun a ha => ?_⟩
    · cases k₀ with
      | cnot a b => exact absurd rfl (hc a b)
      | _ => trivial
    · obtain ⟨a', ha'⟩ := place_eq_prepT ha
      exact (hP k₀ h₀).2 a' ha'
  · refine ⟨fun h => ?_, fun _ h => nomatch h⟩
    have h1 := nodup_path hpath (hP _ h₀).1
    have h2 : (ι b :: path a b ++ [ι a]).Nodup :=
      (List.perm_append_singleton (ι a) (ι b :: path a b)).nodup_iff.2 h1
    have h3 := h2.sublist hi.sublist
    exact (List.nodup_cons.1 h3).1 (List.mem_singleton.2 h.symm)

/-- **The preparations of a magic state of a routed list** are those of the list. -/
theorem getElem?_route_prepT (hD : ∀ a b, 4 * (path a b).length + 2 ≤ D) (hD1 : 1 ≤ D) {x : W} :
    ∀ {P : List (MLoc V Bc)} {i : ℕ}, (route ι path D P)[i]? = some (.prepT x) →
      ∃ i₀ a, i = D * i₀ ∧ P[i₀]? = some (.prepT a)
  | [], i, h => by simp [route] at h
  | k :: P, i, h => by
    rw [route, List.flatMap_cons] at h
    by_cases hi : i < D
    · rw [List.getElem?_append_left (by rwa [length_routeLoc hD hD1]), routeLoc] at h
      have key : ∀ {l : List (MLoc W Bc)} {n : ℕ} {y : W} {j : ℕ},
          (l ++ List.replicate n (.idle y))[j]? = some (.prepT x) → l[j]? = some (.prepT x) := by
        intro l n y j h
        rcases lt_or_ge j l.length with hj | hj
        · rwa [List.getElem?_append_left hj] at h
        · rw [List.getElem?_append_right hj] at h
          exact nomatch List.eq_of_mem_replicate (List.mem_of_getElem? h)
      have h1 := key h
      cases k with
      | cnot a b =>
        obtain ⟨_, _, h2, -⟩ := mem_core_cnot (List.mem_of_getElem? h1)
        exact nomatch h2
      | prepT a =>
        have h2 : i = 0 := by
          by_contra h0
          obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0
          exact nomatch h1
        exact ⟨0, a, h2, rfl⟩
      | _ =>
        have h2 := List.mem_singleton.1 (List.mem_of_getElem? h1)
        exact nomatch h2
    · rw [List.getElem?_append_right (by rw [length_routeLoc hD hD1]; omega),
        length_routeLoc hD hD1] at h
      obtain ⟨i₀, a, h1, h2⟩ := getElem?_route_prepT hD hD1 h
      refine ⟨i₀ + 1, a, ?_, h2⟩
      rw [Nat.mul_succ]
      omega

/-- A routed list prepares no magic state if the list prepares none. -/
theorem prepT_notMem_route {P : List (MLoc V Bc)} (h : ∀ a, .prepT a ∉ P) (x : W) :
    .prepT x ∉ route ι path D P := fun hx => by
  rcases mem_route hx with ⟨_, hk⟩ | ⟨k₀, h₀, -, hk⟩ | ⟨_, _, _, _, -, hk, -⟩
  · exact nomatch hk
  · obtain ⟨a, rfl⟩ := place_eq_prepT hk.symm
    exact h a h₀
  · exact nomatch hk

end Lists

end KitRoute

/-! ### The table -/

namespace Kit

open KitMeas KitRoute KitCode SteaneKit

variable {A' : Alphabet F2} {V X Rq : Type} [Fintype V] [DecidableEq V] [Fintype X] [DecidableEq X]
  [Fintype Rq] [DecidableEq Rq] {t : ℕ} {u : Prop} {Rd : Type} (rdL : F2 → Rd)
  (Cq : BlockCode (V → F2) F2 Rq) (rdW : (V → Rd) → A'.Rd)
  (hrd : ∀ l s σ, Cq.D (l, s) σ ≠ 0 → rdW (rdL ∘ σ) = A'.rdL l) {L : ℕ} (hL1 : 1 ≤ L)
  {ecP : List (MLoc V Empty)} (hec : Fits u ecP)
  {sh : ∀ σ : A'.Sh, List (MLoc (Fin (A'.ar σ) × V) (Fin 2))} (hsh : ∀ σ, Fits u (sh σ))
  (par : ∀ σ, A'.P σ → Fin 2 → F2) (lab : ∀ σ, (ℕ → F2) → A'.O σ) (h0 : ∀ σ, 0 < A'.ar σ)
  (amax : ℕ) (har : ∀ σ, A'.ar σ ≤ amax) [Nonempty V]
  {pathE : V → V → List (V ⊕ X)}
  (hpE : ∀ a b, (pathE a b).Nodup ∧
    ∀ x ∈ pathE a b, x ∉ Set.range (Function.Embedding.inl : V ↪ V ⊕ X))
  {path : ∀ σ, Fin (A'.ar σ) × V → Fin (A'.ar σ) × V → List (Fin (A'.ar σ) × (V ⊕ X))}
  (hp : ∀ σ a b, (path σ a b).Nodup ∧ ∀ x ∈ path σ a b, x ∉ Set.range (dataEmb _ V X)) {D : ℕ}
  (hD1 : 1 ≤ D)

include hrd in
omit [Nonempty V] in
/-- The readout of a larger block. -/
theorem rdW_qubitCode (l : F2) (s : Rq × (X → F2)) (σ : V ⊕ X → F2)
    (h : (qubitCode (Bt := X) Cq).D (l, s) σ ≠ 0) : rdW ((rdL ∘ σ) ∘ Sum.inl) = A'.rdL l := by
  rw [qubitCode_D_apply] at h
  exact hrd l s.1 (σ ∘ Sum.inl) fun h' => h (by rw [h', ite_self])

/-- **The gadget table with routed `CNOT`s** (Gottesman, Section 15.2.2): the lists of
`Kit.ofTableW`, with every `CNOT` run along a path of additional ancillas, in time steps with a wait
location on every idle qubit. -/
noncomputable def routeTable : Kit A' (alph u rdL) (V ⊕ X)
    (Fin (amax * waitLen (D * L) (Fintype.card (V ⊕ X))) → F2) (Rq × (X → F2)) :=
  ofTableW rdL (qubitCode (Bt := X) Cq) (fun f => rdW (f ∘ Sum.inl)) (rdW_qubitCode rdL Cq rdW hrd)
    (L := D * L) (Nat.mul_pos hD1 hL1) (fits_route (D := D) hpE hec)
    (sh := fun σ => route (dataEmb _ V X) (path σ) D (sh σ)) (fun σ => fits_route (hp σ) (hsh σ))
    par (fun σ r => lab σ fun i => r (D * i)) h0 amax har id id

variable {pass : ℕ → Rq → Prop} [∀ r x, Decidable (pass r x)]
  (hf : ∀ r, Cq.filt r = diagonal fun x => if pass r x then 1 else 0)
  (hm : ∀ r r' x, r ≤ r' → pass r x → pass r' x) {fr : A'.Sh → Bool}
  (hDE : ∀ a b, 4 * (pathE a b).length + 2 ≤ D) (hD : ∀ σ a b, 4 * (path σ a b).length + 2 ≤ D)

include hf hm hDE hD in
/-- **The routed table is fault tolerant** (Gottesman, Section 15.2.2 and Definition 10.5) if
waiting qubits do not spread errors, the list `ecP` satisfies the ECRP and the ECCP and the lists
`sh σ` satisfy the GPP and the GCP. -/
theorem routeTable_isFTF (ha : 1 ≤ amax)
    (hw : ∀ {B : Type} [Fintype B] [DecidableEq B] (r : B → ℕ) (F : Finset V),
      (∀ b, r b + #F ≤ t) → ∀ ρ : B → Rq, (∀ b, pass (r b) (ρ b)) →
        ∀ M : Matrix (B × V → F2) (B × V → F2) ℂ,
          Matrix.IsSupportedOn (X := fun _ : B × V => F2) M (univ ×ˢ F) →
            M * encCol Cq ρ ∈ outs Cq pass (fun b => r b + #F) {1})
    (hL : ∀ σ, (sh σ).length ≤ L)
    (hg : ∀ (σ : A'.Sh) (q : A'.P σ) (r : Fin (A'.ar σ) → ℕ) (s : ℕ), (fr σ = true → s = 0) →
      ∑ b, r b + s ≤ t → ∀ ρ : Fin (A'.ar σ) → Rq, (∀ b, pass (r b) (ρ b)) → ∀ (r' : ℕ → F2)
        (M : Matrix (Fin (A'.ar σ) × V → F2) (Fin (A'.ar σ) × V → F2) ℂ),
          MRun id (par σ q) 0 (sh σ) s 0 r' M → M * encCol Cq ρ ∈
            outs Cq pass (fun _ => ∑ b, r b + s) {A'.gate σ q (lab σ r')})
    (heL : ecP.length ≤ L)
    (he : ∀ s ≤ t, ∀ (r' : ℕ → F2) (M : Matrix (V → F2) (V → F2) ℂ), MRun id 0 0 ecP s 0 r' M →
      ∀ ρ, M * enc1 Cq ρ ∈ outs1 Cq pass s Set.univ ∧
        ∀ r, r + s ≤ t → pass r ρ → M * enc1 Cq ρ ∈ outs1 Cq pass s {1}) :
    (routeTable rdL Cq rdW hrd hL1 hec hsh par lab h0 amax har hpE hp hD1).IsFTF t fr := by
  refine (ofTableW_isFTFOn (t := t) (pass := fun r x => pass r x.1) _ _ _ _ _ _ _ _ _ _ _ _
    (qubitCode_filt hf) (fun r r' x => hm r r' x.1) (fun _ => rfl) ha
    (fun r Q hr ρ hρ M hM => waits_mem_outs hm (hw r Q.toLeft
      (fun b => (Nat.add_le_add_left card_toLeft_le _).trans (hr b)) _ hρ) hM)
    (fun σ => (length_route (hD σ) hD1 _).trans_le (Nat.mul_le_mul_left D (hL σ)))
    (fun σ q r s hT hs ρ hρ r' M h => ?_)
    ((length_route hDE hD1 _).trans_le (Nat.mul_le_mul_left D heL))
    fun s hs r' M h ρ => ⟨?_, fun r hr hρ => ?_⟩).isFTF
  · rw [Prod.map_id] at h
    refine route_mem_outs (hp σ) (hD σ) hD1 (fun k hk => (hsh σ k hk).1) h ρ fun s' hs' N hN => ?_
    exact outs_mono Cq (fun b x => hm _ _ x (by omega)) subset_rfl
      (hg σ q r s' (fun h => by have := hT h; omega) (by omega) _ hρ _ N hN)
  · refine route_mem_outs1 hpE hDE hD1 (fun k hk => (hec k hk).1) h ρ fun s' hs' N hN => ?_
    exact Submodule.span_mono (by
      rintro _ ⟨ρ', hρ', K, hK, rfl⟩
      exact ⟨ρ', hm _ _ _ hs' hρ', K, hK, rfl⟩) (he s' (by omega) _ N hN ρ.1).1
  · refine route_mem_outs1 hpE hDE hD1 (fun k hk => (hec k hk).1) h ρ fun s' hs' N hN => ?_
    exact Submodule.span_mono (by
      rintro _ ⟨ρ', hρ', K, hK, rfl⟩
      exact ⟨ρ', hm _ _ _ hs' hρ', K, hK, rfl⟩) ((he s' (by omega) _ N hN ρ.1).2 r (by omega) hρ)

include hD in
/-- **The magic state is prepared at most once in a routed gadget**, and only in the gadgets of the
fragile shapes. -/
theorem routeTable_fragLocal (he : ∀ a, .prepT a ∉ ecP)
    (hs : ∀ σ, fr σ = false → ∀ a, .prepT a ∉ sh σ)
    (h1 : ∀ σ {i j : ℕ} {a b : Fin (A'.ar σ) × V}, (sh σ)[i]? = some (.prepT a) →
      (sh σ)[j]? = some (.prepT b) → i = j) :
    (routeTable rdL Cq rdW hrd hL1 hec hsh par lab h0 amax har hpE hp hD1).FragLocal fr isInj := by
  refine ofTableW_fragLocal _ _ _ _ _ _ _ _ _ _ _ _ (prepT_notMem_route he)
    (fun σ hσ => prepT_notMem_route (hs σ hσ)) fun σ {i j a b} hi hj => ?_
  obtain ⟨i₀, a', rfl, hi'⟩ := getElem?_route_prepT (hD σ) hD1 hi
  obtain ⟨j₀, b', rfl, hj'⟩ := getElem?_route_prepT (hD σ) hD1 hj
  rw [h1 σ hi' hj']

include hD in
/-- **The routed gadgets run in time steps with every qubit in a location** (Gottesman,
Definition 10.1). -/
theorem routeTable_inTimeSteps (ha : 1 ≤ amax) (hL : ∀ σ, (sh σ).length ≤ L) :
    (routeTable rdL Cq rdW hrd hL1 hec hsh par lab h0 amax har hpE hp hD1).InTimeSteps id :=
  ofTableW_inTimeSteps _ _ _ _ _ _ _ _ _ _ _ _ (fun _ => rfl) ha fun σ =>
    (length_route (hD σ) hD1 _).trans_le (Nat.mul_le_mul_left D (hL σ))

end Kit

end HilbertMB
