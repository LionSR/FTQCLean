/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Clifford.Synthesis

/-!
# Encoding with specified logical Paulis: Option 2 of Section 6.4.2

**Option 2** (Gottesman, Section 6.4.2, p. 107): to encode a stabilizer code with prescribed
logical Pauli operators, take the standard-form encoder of Procedure 6.6 (`StdEncoder.stdEncoder`),
determine the logical Clifford operation mapping the logical Paulis it produces to the
prescribed ones, find a circuit for it on `k` qubits with Procedure 6.5, and perform that
circuit on the last `k` qubits before the encoder.

`StdEncoder.exists_optionTwo` carries this out. The logical operators `L` produced by the
standard encoder `E` from the prescribed `X̄_j`, `Z̄_j` are pulled back through `E`; they commute
with the images `Z_1, …, Z_r` of the stabilizer, so each one is a `Z`-string on the ancillas
times a Pauli on the last `k` qubits (`StdEncoder.eq_zPart_mul_extP`). These Paulis on `k`
qubits form a valid frame, so by Procedure 6.5 (`CliffordCircuit.exists_eq_length_le`) a circuit
`C_L` of at most `k (5k + 6) + 1` gates on `k` qubits maps `X_j`, `Z_j` to them. Relabelled onto
the last `k` qubits (`CliffordRelabel.mapCirc`, which touches no other qubit) and followed by
`E`, it maps `Z` on the ancilla `i` into the stabilizer exactly as `E` does, and `X`, `Z` on the
`j`-th logical qubit to the prescribed `X̄_j`, `Z̄_j` up to a stabilizer element. The circuit has
at most `3 r (2n + 6) + 1 + k (5k + 6) + 1` gates: the cost of the logical Clifford is `O(k²)`.

The relabelling of circuits along an embedding of qubits (`CliffordRelabel`) is proved on the
normal forms of the Pauli operators: a relabelled gate acts on a Pauli operator extended by the
identity as the original gate does (`CliffordRelabel.mapGate_apply_extP`), and fixes the Pauli
operators that act trivially on the relabelled qubits (`CliffordRelabel.mapGate_apply_of_vanish`).

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (2026 draft),
Section 6.4.2 (p. 107), Procedures 6.5 and 6.6.

## Main definitions

* `CliffordRelabel.extP`: a Pauli operator extended by the identity along an embedding of qubits.
* `CliffordRelabel.mapGate`, `CliffordRelabel.mapCirc`: relabelling of gates and circuits.
* `StdEncoder.lastEmb`: the last `k = n - r` qubits.

## Main statements

* `CliffordRelabel.mapCirc_apply_extP`, `CliffordRelabel.mapCirc_apply_of_vanish`,
  `CliffordRelabel.qubits_mapCirc_subset`: relabelled circuits.
* `StdEncoder.exists_optionTwo`: **Option 2 of Section 6.4.2**, with its gate count.
-/

open Matrix Pauli

noncomputable section

namespace CliffordRelabel

variable {κ ι : Type*} (f : κ ↪ ι)

/-! ### Extending Pauli operators along an embedding -/

/-- The Pauli operator `P` on the qubits `κ` placed on the qubits `f κ` of `ι`, extended by the
identity. -/
def extP (P : Pauli κ) : Pauli ι :=
  ⟨Function.extend f P.x 0, Function.extend f P.z 0, P.phase⟩

@[simp] theorem extend_apply_emb (g : κ → F2) (k : κ) : Function.extend f g 0 (f k) = g k :=
  f.injective.extend_apply g 0 k

theorem extend_apply_of_not {g : κ → F2} {v : ι} (hv : ∀ k, f k ≠ v) :
    Function.extend f g 0 v = 0 :=
  Function.extend_apply' g (0 : ι → F2) v fun ⟨k, hk⟩ => hv k hk

theorem extend_update [DecidableEq κ] [DecidableEq ι] (g : κ → F2) (k : κ) (c : F2) :
    Function.extend f (Function.update g k c) 0 =
      Function.update (Function.extend f g 0) (f k) c := by
  funext v
  by_cases hv : ∃ k', f k' = v
  · obtain ⟨k', rfl⟩ := hv
    rw [extend_apply_emb]
    by_cases h : k' = k
    · subst h; simp
    · rw [Function.update_of_ne h, Function.update_of_ne (f.injective.ne h), extend_apply_emb]
  · push Not at hv
    rw [extend_apply_of_not f hv, Function.update_of_ne (Ne.symm (hv k)),
      extend_apply_of_not f hv]

theorem extend_add (g g' : κ → F2) :
    Function.extend f (g + g') 0 = Function.extend f g 0 + Function.extend f g' 0 := by
  funext v
  by_cases hv : ∃ k, f k = v
  · obtain ⟨k, rfl⟩ := hv; simp
  · push Not at hv; simp [extend_apply_of_not f hv]

theorem dotProduct_extend [Fintype κ] [Fintype ι] (g g' : κ → F2) :
    Function.extend f g 0 ⬝ᵥ Function.extend f g' 0 = g ⬝ᵥ g' := by
  rw [dotProduct, dotProduct, ← Finset.sum_subset (Finset.subset_univ (Finset.univ.map f))
    fun v _ hv => ?_, Finset.sum_map]
  · simp
  · have : ∀ k, f k ≠ v := fun k hk => hv (Finset.mem_map.2 ⟨k, Finset.mem_univ _, hk⟩)
    simp [extend_apply_of_not f this]

theorem extP_mul [Fintype κ] [Fintype ι] (P Q : Pauli κ) :
    extP f (P * Q) = extP f P * extP f Q := by
  refine GenPauli.ext ?_ ?_ ?_
  · exact extend_add f _ _
  · exact extend_add f _ _
  · simp only [extP, GenPauli.mul_phase, dotProduct_extend]

theorem extP_one : extP f (1 : Pauli κ) = 1 := by
  refine GenPauli.ext ?_ ?_ rfl
  · funext v; by_cases hv : ∃ k, f k = v
    · obtain ⟨k, rfl⟩ := hv; simp [extP]
    · push Not at hv; simp [extP]
  · funext v; by_cases hv : ∃ k, f k = v
    · obtain ⟨k, rfl⟩ := hv; simp [extP]
    · push Not at hv; simp [extP]

/-- Extension along an embedding is a group homomorphism. -/
def extPHom [Fintype κ] [Fintype ι] : Pauli κ →* Pauli ι where
  toFun := extP f
  map_one' := extP_one f
  map_mul' := extP_mul f

theorem extP_inv [Fintype κ] [Fintype ι] (P : Pauli κ) : extP f P⁻¹ = (extP f P)⁻¹ :=
  map_inv (extPHom f) P

theorem extP_X [DecidableEq κ] [DecidableEq ι] (j : κ) : extP f (X j) = X (f j) := by
  refine GenPauli.ext ?_ ?_ rfl
  · funext v
    by_cases hv : ∃ k, f k = v
    · obtain ⟨k, rfl⟩ := hv; simp [extP, Pi.single_apply, f.injective.eq_iff]
    · push Not at hv; simp [extP, extend_apply_of_not f hv, Ne.symm (hv j)]
  · funext v
    by_cases hv : ∃ k, f k = v
    · obtain ⟨k, rfl⟩ := hv; simp [extP]
    · push Not at hv; simp [extP]

theorem extP_Z [DecidableEq κ] [DecidableEq ι] (j : κ) : extP f (Z j) = Z (f j) := by
  refine GenPauli.ext ?_ ?_ rfl
  · funext v
    by_cases hv : ∃ k, f k = v
    · obtain ⟨k, rfl⟩ := hv; simp [extP]
    · push Not at hv; simp [extP]
  · funext v
    by_cases hv : ∃ k, f k = v
    · obtain ⟨k, rfl⟩ := hv; simp [extP, Pi.single_apply, f.injective.eq_iff]
    · push Not at hv; simp [extP, extend_apply_of_not f hv, Ne.symm (hv j)]

/-! ### Relabelling gates and circuits -/

/-- A gate on the qubits `κ` relabelled onto the qubits `f κ` of `ι`. -/
def mapGate : CliffordGate κ → CliffordGate ι
  | .H j => .H (f j)
  | .S j => .S (f j)
  | .CNOT c t h => .CNOT (f c) (f t) (f.injective.ne h)
  | .CZ a b h => .CZ (f a) (f b) (f.injective.ne h)
  | .pauli Q => .pauli (extP f Q)

/-- **A relabelled gate acts on extended Pauli operators as the original gate.** -/
theorem mapGate_apply_extP [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι] :
    ∀ (g : CliffordGate κ) (P : Pauli κ), (mapGate f g).apply (extP f P) = extP f (g.apply P)
  | .H j, P => by
    refine GenPauli.ext ?_ ?_ ?_ <;>
      simp [mapGate, CliffordGate.apply, hadamardFun, extP, extend_update]
  | .S j, P => by
    refine GenPauli.ext ?_ ?_ ?_ <;>
      simp [mapGate, CliffordGate.apply, phaseFun, extP, extend_update]
  | .CNOT c t h, P => by
    refine GenPauli.ext ?_ ?_ ?_ <;>
      simp [mapGate, CliffordGate.apply, cnotFun, extP, extend_update]
  | .CZ a b h, P => by
    refine GenPauli.ext ?_ ?_ ?_ <;>
      simp [mapGate, CliffordGate.apply, czFun, extP, extend_update]
  | .pauli Q, P => by
    simp only [mapGate, CliffordGate.apply]
    rw [← extP_inv, ← extP_mul, ← extP_mul]

/-- **A relabelled gate fixes the Pauli operators acting trivially on the relabelled qubits.** -/
theorem mapGate_apply_of_vanish [Fintype ι] [DecidableEq ι] :
    ∀ (g : CliffordGate κ) {P : Pauli ι},
      (∀ k, P.x (f k) = 0) → (∀ k, P.z (f k) = 0) → (mapGate f g).apply P = P
  | .H j, P, hx, hz => by
    refine GenPauli.ext ?_ ?_ ?_ <;>
      simp [mapGate, CliffordGate.apply, hadamardFun, hx, hz, Function.update_eq_self_iff]
  | .S j, P, hx, hz => by
    refine GenPauli.ext ?_ ?_ ?_ <;>
      simp [mapGate, CliffordGate.apply, phaseFun, hx, hz, Function.update_eq_self_iff]
  | .CNOT c t h, P, hx, hz => by
    refine GenPauli.ext ?_ ?_ ?_ <;>
      simp [mapGate, CliffordGate.apply, cnotFun, hx, hz, Function.update_eq_self_iff]
  | .CZ a b h, P, hx, hz => by
    have h1 : Function.update P.z (f a) 0 = P.z := Function.update_eq_self_iff.2 (hz a).symm
    have h2 : Function.update P.z (f b) 0 = P.z := Function.update_eq_self_iff.2 (hz b).symm
    refine GenPauli.ext ?_ ?_ ?_ <;> simp [mapGate, CliffordGate.apply, czFun, hx, hz, h1, h2]
  | .pauli Q, P, hx, hz => by
    simp only [mapGate, CliffordGate.apply]
    have hc : Commute (extP f Q) P := by
      rw [Pauli.commute_iff, Symp.form_apply]
      have h1 : Function.extend f Q.z 0 ⬝ᵥ P.x = 0 := Finset.sum_eq_zero fun v _ => by
        by_cases hv : ∃ k, f k = v
        · obtain ⟨k, rfl⟩ := hv; simp [hx]
        · push Not at hv; simp [extend_apply_of_not f hv]
      have h2 : Function.extend f Q.x 0 ⬝ᵥ P.z = 0 := Finset.sum_eq_zero fun v _ => by
        by_cases hv : ∃ k, f k = v
        · obtain ⟨k, rfl⟩ := hv; simp [hz]
        · push Not at hv; simp [extend_apply_of_not f hv]
      simp [extP, h1, h2]
    rw [hc.eq, mul_inv_cancel_right]

/-- A circuit on the qubits `κ` relabelled onto the qubits `f κ` of `ι`. -/
def mapCirc (C : CliffordCircuit κ) : CliffordCircuit ι := C.map (mapGate f)

@[simp] theorem length_mapCirc (C : CliffordCircuit κ) : (mapCirc f C).length = C.length :=
  List.length_map _

theorem mapCirc_apply_extP [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι] :
    ∀ (C : CliffordCircuit κ) (P : Pauli κ),
      CliffordCircuit.apply (mapCirc f C) (extP f P) = extP f (CliffordCircuit.apply C P)
  | [], _ => rfl
  | g :: C, P => by
    change CliffordCircuit.apply (mapCirc f C) ((mapGate f g).apply (extP f P)) =
      extP f (CliffordCircuit.apply C (g.apply P))
    rw [mapGate_apply_extP, mapCirc_apply_extP C]

theorem mapCirc_apply_of_vanish [Fintype ι] [DecidableEq ι] :
    ∀ (C : CliffordCircuit κ) {P : Pauli ι},
      (∀ k, P.x (f k) = 0) → (∀ k, P.z (f k) = 0) → CliffordCircuit.apply (mapCirc f C) P = P
  | [], _, _, _ => rfl
  | g :: C, P, hx, hz => by
    change CliffordCircuit.apply (mapCirc f C) ((mapGate f g).apply P) = P
    rw [mapGate_apply_of_vanish f g hx hz, mapCirc_apply_of_vanish C hx hz]

/-- A relabelled circuit acts only on the relabelled qubits. -/
theorem qubits_mapCirc_subset [Fintype κ] [DecidableEq ι] : ∀ C : CliffordCircuit κ,
    CliffordCircuit.qubits (mapCirc f C) ⊆ Finset.univ.map f
  | [] => by simp [mapCirc, CliffordCircuit.qubits]
  | g :: C => by
    change CliffordGate.qubits (mapGate f g) ∪ CliffordCircuit.qubits (mapCirc f C) ⊆ _
    refine Finset.union_subset ?_ (qubits_mapCirc_subset C)
    cases g <;> simp [mapGate, CliffordGate.qubits, Finset.insert_subset_iff]

/-! ### The action of a relabelled circuit on an arbitrary Pauli operator -/

/-- The part of a Pauli operator on the qubits `f κ`, read on `κ`. -/
def comapP (P : Pauli ι) : Pauli κ := ⟨P.x ∘ f, P.z ∘ f, P.phase⟩

/-- The part of a Pauli operator off the qubits `f κ`, without phase. -/
def offP (P : Pauli ι) : Pauli ι :=
  ⟨P.x - Function.extend f (P.x ∘ f) 0, P.z - Function.extend f (P.z ∘ f) 0, 0⟩

theorem offP_x_emb (P : Pauli ι) (k : κ) : (offP f P).x (f k) = 0 := by simp [offP]

theorem offP_z_emb (P : Pauli ι) (k : κ) : (offP f P).z (f k) = 0 := by simp [offP]

/-- A Pauli operator is its part off `f κ` times its part on `f κ`. -/
theorem eq_offP_mul_extP [Fintype ι] (P : Pauli ι) : P = offP f P * extP f (comapP f P) := by
  have h0 : (P.z - Function.extend f (P.z ∘ f) 0) ⬝ᵥ Function.extend f (P.x ∘ f) 0 = 0 :=
    Finset.sum_eq_zero fun v _ => by
      by_cases hv : ∃ k, f k = v
      · obtain ⟨k, rfl⟩ := hv; simp
      · push Not at hv; simp [extend_apply_of_not f hv]
  refine GenPauli.ext ?_ ?_ ?_
  · simp [offP, extP, comapP]
  · simp [offP, extP, comapP]
  · simp [offP, extP, comapP, h0]

/-- **The action of a relabelled circuit on an arbitrary Pauli operator**: it replaces the part on
`f κ` by its image under the original circuit. -/
theorem toSymp_mapCirc_apply [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    (C : CliffordCircuit κ) (P : Pauli ι) :
    (CliffordCircuit.apply (mapCirc f C) P).toSymp = P.toSymp - (extP f (comapP f P)).toSymp +
      (extP f (CliffordCircuit.apply C (comapP f P))).toSymp := by
  have hP := congrArg GenPauli.toSymp (eq_offP_mul_extP f P)
  rw [GenPauli.toSymp_mul] at hP
  calc (CliffordCircuit.apply (mapCirc f C) P).toSymp
      = (offP f P).toSymp + (extP f (CliffordCircuit.apply C (comapP f P))).toSymp := by
        conv_lhs => rw [eq_offP_mul_extP f P]
        rw [← CliffordCircuit.toPauliAut_apply, map_mul, CliffordCircuit.toPauliAut_apply,
          CliffordCircuit.toPauliAut_apply, mapCirc_apply_of_vanish f C (offP_x_emb f P)
            (offP_z_emb f P), mapCirc_apply_extP, GenPauli.toSymp_mul]
    _ = _ := by rw [hP]; abel

end CliffordRelabel

namespace StdEncoder

open CliffordRelabel

variable {n r : ℕ} (hr : r ≤ n)

/-- The last `n - r` qubits: the `j`-th logical qubit of the standard encoder is the qubit
`r + j`. -/
def lastEmb : Fin (n - r) ↪ Fin n :=
  ⟨fun j => ⟨r + j, by omega⟩, fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩

@[simp] theorem val_lastEmb (j : Fin (n - r)) : (lastEmb hr j).val = r + j := rfl

theorem lastEmb_ne_qb (i : Fin r) (j : Fin (n - r)) : lastEmb hr j ≠ qb hr i := fun h => by
  have := congrArg Fin.val h
  simp only [val_lastEmb, val_qb] at this
  omega

theorem eq_qb_or_eq_lastEmb (v : Fin n) : (∃ i, v = qb hr i) ∨ ∃ j, v = lastEmb hr j := by
  by_cases hv : v.val < r
  · exact Or.inl ⟨⟨v.val, hv⟩, Fin.ext rfl⟩
  · exact Or.inr ⟨⟨v.val - r, by omega⟩, Fin.ext (by simp; omega)⟩

theorem ancillaFirst_inr (j : Fin (n - r)) : ancillaFirst hr (Sum.inr j) = lastEmb hr j := by
  ext
  simp [ancillaFirst]

/-- A dot product with a vector vanishing on the ancillas, read on the last `n - r` qubits. -/
theorem dotProduct_restrict {a b : Fin n → F2} (ha : ∀ i, a (qb hr i) = 0) :
    a ⬝ᵥ b = (a ∘ lastEmb hr) ⬝ᵥ (b ∘ lastEmb hr) := by
  rw [dotProduct, ← (ancillaFirst hr).sum_comp, Fintype.sum_sum_type]
  simp [ancillaFirst_inl, ancillaFirst_inr, ha, dotProduct]

/-- The part of a Pauli operator on the last `n - r` qubits. -/
def resP (P : Pauli (Fin n)) : Pauli (Fin (n - r)) :=
  ⟨P.x ∘ lastEmb hr, P.z ∘ lastEmb hr, P.phase⟩

/-- The `Z`-string of a Pauli operator on the first `m` qubits (the ancillas, for `m = r`). -/
def zPart (m : ℕ) (P : Pauli (Fin n)) : Pauli (Fin n) :=
  ⟨0, fun v => if v.val < m then P.z v else 0, 0⟩

/-- **A Pauli operator commuting with `Z` on the ancillas is a `Z`-string on the ancillas times a
Pauli operator on the last `n - r` qubits.** -/
theorem eq_zPart_mul_extP {P : Pauli (Fin n)} (hx : ∀ i, P.x (qb hr i) = 0) :
    P = zPart r P * extP (lastEmb hr) (resP hr P) := by
  have hext : ∀ (g : Fin (n - r) → F2) (i : Fin r),
      Function.extend (lastEmb hr) g 0 (qb hr i) = 0 :=
    fun g i => extend_apply_of_not _ fun j => lastEmb_ne_qb hr i j
  refine GenPauli.ext (funext fun v => ?_) (funext fun v => ?_) ?_
  · rcases eq_qb_or_eq_lastEmb hr v with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · simp [zPart, extP, resP, hext, hx]
    · simp [zPart, extP, resP]
  · rcases eq_qb_or_eq_lastEmb hr v with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · simp [zPart, extP, resP, hext]
    · simp [zPart, extP, resP]
  · have h0 : (fun v : Fin n => if v.val < r then P.z v else 0) ⬝ᵥ
        Function.extend (lastEmb hr) (P.x ∘ lastEmb hr) 0 = 0 := by
      refine Finset.sum_eq_zero fun v _ => ?_
      rcases eq_qb_or_eq_lastEmb hr v with ⟨i, rfl⟩ | ⟨j, rfl⟩
      · simp [hext]
      · simp
    simp [zPart, extP, resP, h0]

/-- A `Z`-string on the ancillas lies in the group generated by the `Z`'s on the ancillas. -/
theorem zPart_mem (P : Pauli (Fin n)) :
    zPart r P ∈ Subgroup.closure (Set.range fun i => (Z (qb hr i) : Pauli (Fin n))) := by
  set H := Subgroup.closure (Set.range fun i => (Z (qb hr i) : Pauli (Fin n)))
  let A : AddSubgroup (Fin n → F2) :=
    { carrier := {z | (GenPauli.ofZ z : Pauli (Fin n)) ∈ H}
      add_mem' := fun {a b} ha hb => by
        have : (GenPauli.ofZ (a + b) : Pauli (Fin n)) = GenPauli.ofZ a * GenPauli.ofZ b :=
          GenPauli.ext (by simp [GenPauli.ofZ]) rfl (by simp [GenPauli.ofZ])
        simp only [Set.mem_ofPred_eq] at ha hb ⊢
        rw [this]; exact H.mul_mem ha hb
      zero_mem' := by
        simp only [Set.mem_ofPred_eq]
        exact (show (GenPauli.ofZ 0 : Pauli (Fin n)) = 1 from rfl) ▸ H.one_mem
      neg_mem' := fun {a} ha => by
        simp only [Set.mem_ofPred_eq] at ha ⊢
        rwa [show -a = a from funext fun v => ZMod.neg_eq_self_mod_two (a v)] }
  have hdecomp : (fun v : Fin n => if v.val < r then P.z v else 0) =
      ∑ i : Fin r, Pi.single (qb hr i) (P.z (qb hr i)) := by
    funext v
    rw [Finset.sum_apply]
    rcases eq_qb_or_eq_lastEmb hr v with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · rw [Finset.sum_eq_single i (fun i' _ hi' =>
        Pi.single_eq_of_ne (fun h => hi' (qb_injective hr h).symm) _) (by simp)]
      simp [i.isLt]
    · simp [Ne.symm (lastEmb_ne_qb hr _ j)]
  change (fun v : Fin n => if v.val < r then P.z v else 0) ∈ A
  rw [hdecomp]
  refine AddSubgroup.sum_mem A fun i _ => ?_
  rcases F2.eq_zero_or_eq_one (P.z (qb hr i)) with h | h
  · rw [h, Pi.single_zero]; exact A.zero_mem
  · rw [h]; exact Subgroup.subset_closure ⟨i, rfl⟩

theorem resP_isHermitian {P : Pauli (Fin n)} (hx : ∀ i, P.x (qb hr i) = 0)
    (hP : P.IsHermitian) : (resP hr P).IsHermitian := by
  rw [Pauli.isHermitian_iff_phase] at hP ⊢
  simp only [resP]
  rw [dotProduct_comm, ← dotProduct_restrict hr hx, dotProduct_comm]
  exact hP

theorem form_resP {P Q : Pauli (Fin n)} (hP : ∀ i, P.x (qb hr i) = 0)
    (hQ : ∀ i, Q.x (qb hr i) = 0) :
    Symp.form (resP hr P).toSymp (resP hr Q).toSymp = Symp.form P.toSymp Q.toSymp := by
  simp only [Symp.form_apply, GenPauli.x_toSymp, GenPauli.z_toSymp]
  rw [dotProduct_comm P.z, dotProduct_restrict hr hQ, dotProduct_restrict hr hP,
    dotProduct_comm]
  rfl

theorem x_eq_zero_of_commute_Z {P : Pauli (Fin n)} {v : Fin n} (h : Commute (Z v) P) :
    P.x v = 0 := by
  have := Pauli.commute_iff.1 h
  simpa [Symp.form_apply] using this

/-- **Option 2 of Section 6.4.2** (Gottesman, p. 107): encoding a stabilizer code with specified
logical Pauli operators by the standard-form encoder of Procedure 6.6 preceded by a logical
Clifford circuit on the last `k = n - r` qubits found by Procedure 6.5. For a valid frame `F` (a
basis `F.gen` of the stabilizer and prescribed logical operators `F.logX`, `F.logZ`) there is a
circuit `C_L` of at most `k (5k + 6) + 1` gates on `k` qubits such that the circuit `T` that
performs `C_L` on the last `k` qubits (touching no other qubit) and then the standard encoder
`stdEncoder hr F.gen`, of at most `3 r (2n + 6) + 1 + k (5k + 6) + 1` gates,

* maps `Z` on each ancilla exactly as the standard encoder does, onto generators of the
  stabilizer, and
* maps `X` and `Z` on the `j`-th logical qubit to the prescribed `X̄_j` and `Z̄_j` up to an element
  of the stabilizer, so that it encodes the code with the prescribed logical Paulis. -/
theorem exists_optionTwo {F : StabFrame (Fin n) (Fin r) (Fin (n - r))} (hF : F.IsValid) :
    ∃ CL : CliffordCircuit (Fin (n - r)), CL.length ≤ (n - r) * (5 * (n - r) + 6) + 1 ∧
      CliffordCircuit.qubits (mapCirc (lastEmb hr) CL) ⊆ Finset.univ.map (lastEmb hr) ∧
      (mapCirc (lastEmb hr) CL ++ stdEncoder hr F.gen).length ≤
        3 * r * (2 * n + 6) + 1 + ((n - r) * (5 * (n - r) + 6) + 1) ∧
      (∀ i, CliffordCircuit.apply (mapCirc (lastEmb hr) CL ++ stdEncoder hr F.gen) (Z (qb hr i)) =
        CliffordCircuit.apply (stdEncoder hr F.gen) (Z (qb hr i))) ∧
      Subgroup.closure (Set.range fun i => CliffordCircuit.apply
        (mapCirc (lastEmb hr) CL ++ stdEncoder hr F.gen) (Z (qb hr i))) = F.stabilizer ∧
      (∀ j, ∃ s ∈ F.stabilizer, CliffordCircuit.apply
        (mapCirc (lastEmb hr) CL ++ stdEncoder hr F.gen) (X (lastEmb hr j)) = s * F.logX j) ∧
      (∀ j, ∃ s ∈ F.stabilizer, CliffordCircuit.apply
        (mapCirc (lastEmb hr) CL ++ stdEncoder hr F.gen) (Z (lastEmb hr j)) = s * F.logZ j) := by
  set E := stdEncoder hr F.gen
  set φ := CliffordCircuit.toPauliAut E with hφ
  have hφapply : ∀ P, φ P = CliffordCircuit.apply E P := fun P => by
    rw [hφ, CliffordCircuit.toPauliAut_apply]
  have hS : Subgroup.closure (Set.range fun i => CliffordCircuit.apply E (Z (qb hr i))) =
      F.stabilizer :=
    closure_stdEncoder_apply_Z hr hF.isHermitian_gen hF.commute_gen_gen hF.linearIndependent_gen
  have hSφ : pmap φ (Subgroup.closure (Set.range fun i => (Z (qb hr i) : Pauli (Fin n)))) =
      F.stabilizer := by
    rw [← closure_range_comp, ← hS]
    simp only [hφapply]
  -- the stabilizer commutes with the prescribed logical operators
  have hcomm : ∀ (L : Pauli (Fin n)), (∀ i, Commute (F.gen i) L) →
      ∀ P ∈ F.stabilizer, Commute P L := fun L hL P hP => by
    induction hP using Subgroup.closure_induction with
    | mem P hP => obtain ⟨i, rfl⟩ := hP; exact hL i
    | one => exact Commute.one_left _
    | mul P Q _ _ hP hQ => exact hP.mul_left hQ
    | inv P _ hP => exact hP.inv_left
  -- the logical operators pulled back through the encoder
  have hpull : ∀ L : Pauli (Fin n), (∀ i, Commute (F.gen i) L) →
      ∀ i, (φ⁻¹ L).x (qb hr i) = 0 := fun L hL i => by
    refine x_eq_zero_of_commute_Z ((φ.commute_apply).1 ?_)
    rw [hφapply, show φ (φ⁻¹ L) = L by simp]
    refine hcomm L hL _ ?_
    rw [← hS]
    exact Subgroup.subset_closure ⟨i, rfl⟩
  set Lx : Fin (n - r) → Pauli (Fin n) := fun j => φ⁻¹ (F.logX j)
  set Lz : Fin (n - r) → Pauli (Fin n) := fun j => φ⁻¹ (F.logZ j)
  have hLx := fun j => hpull (F.logX j) fun i => hF.commute_gen_logX i j
  have hLz := fun j => hpull (F.logZ j) fun i => hF.commute_gen_logZ i j
  -- the frame of the logical Clifford on `k` qubits
  let Fk : StabFrame (Fin (n - r)) Empty (Fin (n - r)) :=
    ⟨fun e => e.elim, fun j => resP hr (Lx j), fun j => resP hr (Lz j)⟩
  have hform : ∀ P Q : Pauli (Fin n),
      Symp.form (φ⁻¹ P).toSymp (φ⁻¹ Q).toSymp = Symp.form P.toSymp Q.toSymp :=
    fun P Q => PauliAut.form_toSymp_apply φ⁻¹ P Q
  have hsf := hF.isSymplecticFamily_log
  have hFk : Fk.IsValid :=
    { isHermitian_gen := fun e => e.elim
      isHermitian_logX := fun j => resP_isHermitian hr (hLx j)
        ((PauliAut.isHermitian_apply φ⁻¹).2 (hF.isHermitian_logX j))
      isHermitian_logZ := fun j => resP_isHermitian hr (hLz j)
        ((PauliAut.isHermitian_apply φ⁻¹).2 (hF.isHermitian_logZ j))
      commute_gen_gen := fun e => e.elim
      commute_gen_logX := fun e => e.elim
      commute_gen_logZ := fun e => e.elim
      isSymplecticFamily_log :=
        { apply_x_x := fun i j => by
            change Symp.form (resP hr (Lx i)).toSymp (resP hr (Lx j)).toSymp = 0
            rw [form_resP hr (hLx i) (hLx j), hform]; exact hsf.apply_x_x i j
          apply_z_z := fun i j => by
            change Symp.form (resP hr (Lz i)).toSymp (resP hr (Lz j)).toSymp = 0
            rw [form_resP hr (hLz i) (hLz j), hform]; exact hsf.apply_z_z i j
          apply_z_x_self := fun i => by
            change Symp.form (resP hr (Lz i)).toSymp (resP hr (Lx i)).toSymp = 1
            rw [form_resP hr (hLz i) (hLx i), hform]; exact hsf.apply_z_x_self i
          apply_z_x_of_ne := fun i j hij => by
            change Symp.form (resP hr (Lz i)).toSymp (resP hr (Lx j)).toSymp = 0
            rw [form_resP hr (hLz i) (hLx j), hform]; exact hsf.apply_z_x_of_ne i j hij }
      linearIndependent_gen := linearIndependent_empty_type }
  obtain ⟨ψ, -, hψX, hψZ⟩ := hFk.exists_pauliAut (Equiv.emptySum Empty (Fin (n - r)))
  obtain ⟨C, Q, -, hlen, hCψ⟩ := CliffordCircuit.exists_eq_length_le ψ
  rw [Fintype.card_fin] at hlen
  set CL : CliffordCircuit (Fin (n - r)) := C ++ [.pauli Q]
  have hCL : ∀ P, CliffordCircuit.apply CL P = ψ P := fun P => by
    rw [← CliffordCircuit.toPauliAut_apply, hCψ]
  have happ : ∀ P, CliffordCircuit.apply (mapCirc (lastEmb hr) CL ++ E) P =
      φ (CliffordCircuit.apply (mapCirc (lastEmb hr) CL) P) := fun P => by
    rw [circ_apply_append, hφapply]
  -- the stabilizer element relating the image of a logical operator to the prescribed one
  have hlog : ∀ (L : Pauli (Fin n)) (hL : ∀ i, (φ⁻¹ L).x (qb hr i) = 0) (q : Pauli (Fin (n - r))),
      q = resP hr (φ⁻¹ L) → ∃ s ∈ F.stabilizer, φ (extP (lastEmb hr) q) = s * L := by
    intro L hL q hq
    have hdec := eq_zPart_mul_extP hr hL
    refine ⟨(φ (zPart r (φ⁻¹ L)))⁻¹, F.stabilizer.inv_mem ?_, ?_⟩
    · rw [← hSφ, mem_pmap, show φ⁻¹ (φ (zPart r (φ⁻¹ L))) = zPart r (φ⁻¹ L) by simp]
      exact zPart_mem hr _
    · rw [hq, eq_inv_mul_iff_mul_eq, ← map_mul, ← hdec]
      simp
  refine ⟨CL, ?_, qubits_mapCirc_subset _ CL, ?_, fun i => ?_, ?_, fun j => ?_, fun j => ?_⟩
  · simp only [CL, List.length_append, List.length_singleton]; omega
  · rw [List.length_append, length_mapCirc]
    have : E.length ≤ 3 * r * (2 * n + 6) + 1 := length_stdEncoder hr F.gen
    simp only [CL, List.length_append, List.length_singleton]
    omega
  · rw [happ, mapCirc_apply_of_vanish _ _ (fun k => by simp) (fun k => by
      simp [lastEmb_ne_qb hr i k]), hφapply]
  · rw [← hS]
    refine congrArg (fun f => Subgroup.closure (Set.range f)) (funext fun i => ?_)
    rw [happ, mapCirc_apply_of_vanish _ _ (fun k => by simp) (fun k => by
      simp [lastEmb_ne_qb hr i k]), hφapply]
  · rw [happ, ← extP_X, mapCirc_apply_extP, hCL]
    exact hlog (F.logX j) (hLx j) _ (hψX j)
  · rw [happ, ← extP_Z, mapCirc_apply_extP, hCL]
    exact hlog (F.logZ j) (hLz j) _ (hψZ j)

/-! ### The encoding isometry -/

/-- A circuit mapping `Z` on the ancillas onto generators of `S`, applied after adjoining the
ancillas in `|0⟩`, is an isometry onto the code space of `S`. -/
theorem range_of_closure_eq {T : CliffordCircuit (Fin n)} {S : Subgroup (Pauli (Fin n))}
    (hT : Subgroup.closure (Set.range fun i => CliffordCircuit.apply T (Z (qb hr i))) = S) :
    LinearMap.range (CliffordCircuit.toMatrix T *
      Clifford.ancillaEmbed (ancillaFirst hr)).mulVecLin = Pauli.fixedSpace (S : Set _) := by
  rw [Matrix.mulVecLin_mul, LinearMap.range_comp, Clifford.range_ancillaEmbed,
    Pauli.map_fixedSpace_of_forall_mul_eq (CliffordCircuit.toMatrix_mem_unitaryGroup T)
      (CliffordCircuit.toPauliAut T)
      (fun P => by rw [CliffordCircuit.toMatrix_mul_toMatrix, CliffordCircuit.toPauliAut_apply]),
    ← Set.range_comp]
  have hfun : (CliffordCircuit.toPauliAut T ∘ fun i : Fin r =>
      (Z (ancillaFirst hr (Sum.inl i)) : Pauli (Fin n))) =
        fun j => CliffordCircuit.apply T (Z (qb hr j)) := by
    funext j
    simp [ancillaFirst_inl, CliffordCircuit.toPauliAut_apply]
  rw [hfun, ← Pauli.fixedSpace_closure, hT]

/-- A matrix whose columns are fixed by the Pauli operator `s` is unchanged by `s`. -/
theorem toMatrix_mul_eq_of_range {m : Type*} [Fintype m]
    {W : Matrix (Fin n → F2) m ℂ} {S : Subgroup (Pauli (Fin n))}
    (hW : LinearMap.range W.mulVecLin = Pauli.fixedSpace (S : Set _)) {s : Pauli (Fin n)}
    (hs : s ∈ S) : toMatrix s * W = W := by
  classical
  ext a b
  have hcol : W *ᵥ Pi.single b 1 ∈ Pauli.fixedSpace (S : Set _) :=
    hW ▸ LinearMap.mem_range_self W.mulVecLin (Pi.single b 1)
  have := congrFun (hcol s hs) a
  simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, Pi.single_apply] using this

/-- **The encoder intertwines a logical operator** when it maps the corresponding operator on the
logical qubit to it up to an element of the stabilizer commuting with it. -/
theorem encoder_mul_toMatrix {T : CliffordCircuit (Fin n)} {S : Subgroup (Pauli (Fin n))}
    (hT : Subgroup.closure (Set.range fun i => CliffordCircuit.apply T (Z (qb hr i))) = S)
    {P : Pauli (Fin (n - r))} {L s : Pauli (Fin n)} (hs : s ∈ S) (hsL : Commute s L)
    (hanc : Clifford.ancillaEmbed (ancillaFirst hr) * toMatrix P =
      toMatrix (extP (lastEmb hr) P) * Clifford.ancillaEmbed (ancillaFirst hr))
    (hP : CliffordCircuit.apply T (extP (lastEmb hr) P) = s * L) :
    CliffordCircuit.toMatrix T * Clifford.ancillaEmbed (ancillaFirst hr) * toMatrix P =
      toMatrix L * (CliffordCircuit.toMatrix T * Clifford.ancillaEmbed (ancillaFirst hr)) := by
  have hfix := toMatrix_mul_eq_of_range (range_of_closure_eq hr hT) hs
  rw [Matrix.mul_assoc, hanc, ← Matrix.mul_assoc, CliffordCircuit.toMatrix_mul_toMatrix, hP,
    hsL.eq, map_mul]
  simp only [Matrix.mul_assoc]
  rw [hfix]

theorem commute_of_mem_stabilizer {ρ κ : Type*} {F : StabFrame (Fin n) ρ κ} {L : Pauli (Fin n)}
    (hL : ∀ i, Commute (F.gen i) L) {P : Pauli (Fin n)} (hP : P ∈ F.stabilizer) : Commute P L := by
  induction hP using Subgroup.closure_induction with
  | mem P hP => obtain ⟨i, rfl⟩ := hP; exact hL i
  | one => exact Commute.one_left _
  | mul P Q _ _ hP hQ => exact hP.mul_left hQ
  | inv P _ hP => exact hP.inv_left

/-- **Option 2 of Section 6.4.2 in Hilbert space** (Gottesman, p. 107): the circuit of
`exists_optionTwo`, a logical Clifford of at most `k (5k + 6) + 1` gates on the last `k` qubits
followed by the standard encoder of Procedure 6.6, is an encoder of the code with the prescribed
logical Paulis: applied after adjoining the ancillas in `|0⟩` it is an isometry onto the code
space, and it turns `X_j` and `Z_j` on the `j`-th logical qubit into the prescribed `X̄_j` and
`Z̄_j`. -/
theorem exists_optionTwo_encoder {F : StabFrame (Fin n) (Fin r) (Fin (n - r))}
    (hF : F.IsValid) :
    ∃ CL : CliffordCircuit (Fin (n - r)), CL.length ≤ (n - r) * (5 * (n - r) + 6) + 1 ∧
      CliffordCircuit.qubits (mapCirc (lastEmb hr) CL) ⊆ Finset.univ.map (lastEmb hr) ∧
      (mapCirc (lastEmb hr) CL ++ stdEncoder hr F.gen).length ≤
        3 * r * (2 * n + 6) + 1 + ((n - r) * (5 * (n - r) + 6) + 1) ∧
      LinearMap.range (CliffordCircuit.toMatrix (mapCirc (lastEmb hr) CL ++ stdEncoder hr F.gen) *
        Clifford.ancillaEmbed (ancillaFirst hr)).mulVecLin =
          Pauli.fixedSpace (F.stabilizer : Set (Pauli (Fin n))) ∧
      (∀ j, CliffordCircuit.toMatrix (mapCirc (lastEmb hr) CL ++ stdEncoder hr F.gen) *
        Clifford.ancillaEmbed (ancillaFirst hr) * toMatrix (X j) = toMatrix (F.logX j) *
          (CliffordCircuit.toMatrix (mapCirc (lastEmb hr) CL ++ stdEncoder hr F.gen) *
            Clifford.ancillaEmbed (ancillaFirst hr))) ∧
      ∀ j, CliffordCircuit.toMatrix (mapCirc (lastEmb hr) CL ++ stdEncoder hr F.gen) *
        Clifford.ancillaEmbed (ancillaFirst hr) * toMatrix (Z j) = toMatrix (F.logZ j) *
          (CliffordCircuit.toMatrix (mapCirc (lastEmb hr) CL ++ stdEncoder hr F.gen) *
            Clifford.ancillaEmbed (ancillaFirst hr)) := by
  obtain ⟨CL, hlen, hq, htot, -, hcl, hX, hZ⟩ := exists_optionTwo hr hF
  refine ⟨CL, hlen, hq, htot, range_of_closure_eq hr hcl, fun j => ?_, fun j => ?_⟩
  · obtain ⟨s, hs, hsX⟩ := hX j
    refine encoder_mul_toMatrix hr hcl hs
      (commute_of_mem_stabilizer (fun i => hF.commute_gen_logX i j) hs) ?_ (by rwa [extP_X])
    rw [extP_X, (Clifford.ancillaEmbed_mul_toMatrix _ j).1, ancillaFirst_inr]
  · obtain ⟨s, hs, hsZ⟩ := hZ j
    refine encoder_mul_toMatrix hr hcl hs
      (commute_of_mem_stabilizer (fun i => hF.commute_gen_logZ i j) hs) ?_ (by rwa [extP_Z])
    rw [extP_Z, (Clifford.ancillaEmbed_mul_toMatrix _ j).2, ancillaFirst_inr]

end StdEncoder
