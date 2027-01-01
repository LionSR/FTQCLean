/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.MeasurementFree.General.Stabilizer.Prep
/-!
# The preparation of a cat state without fault (Section 12.2.3)

Gottesman, Section 12.2.3. Without fault the program `prepCat` of
`FTQCLean.FT.MeasurementFree.General.Stabilizer.Prep` prepares the cat state `|0…0⟩ + |1…1⟩`. The
proof uses the symmetry of the state under the flip of all cat qubits, which every round of the
parity checks and the bit flips preserve.

## Main statements

* `prepCat_ideal`: the preparation without fault.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 12.2.3.
-/

open Finset Matrix

namespace HilbertMB

namespace StabKit

open Pauli HilbertStrip SteaneCh Wire

variable {D V J Bc C : Type} [DecidableEq V] [Fintype V] {θ : Bc → F2} [DecidableEq C] {p : V → C}
variable [Fintype D] [DecidableEq D] {w : D ⊕ D ⊕ Unit ↪ V}

/-- The flip of all cat qubits, as a change of the bits. -/
def ind (w : D ⊕ D ⊕ Unit ↪ V) : V → F2 := ∑ x, Pi.single (cW w x) 1

/-- **The operator `X` on all cat qubits.** -/
noncomputable def flipAll (w : D ⊕ D ⊕ Unit ↪ V) : Matrix (V → F2) (V → F2) ℂ :=
  toMatrix (GenPauli.ofX (ind w) : Pauli V)

/-- The operator `X` on some qubits times a matrix. -/
theorem ofX_mul_apply (a : V → F2) (v : Matrix (V → F2) J ℂ) (σ : V → F2) (j : J) :
    (toMatrix (GenPauli.ofX a : Pauli V) * v) σ j = v (σ + a) j := by
  rw [toMatrix_mul_apply]
  simp

omit [Fintype D] [DecidableEq D] in
/-- The operator `X` on ancillas flips their basis states. -/
theorem ofX_mul_ket {a : V → F2} (ha : ∀ x, a (dW w x) = 0) (z : V → F2)
    (T : Matrix (D → F2) J ℂ) :
    toMatrix (GenPauli.ofX a : Pauli V) * ket (dW w) z T = ket (dW w) (z + a) T := by
  classical
  ext σ j
  rw [ofX_mul_apply, ket_apply, ket_apply]
  refine ite_congr (propext (forall₂_congr fun v _ => ⟨fun h => ?_, fun h => ?_⟩)) (fun _ => ?_)
    fun _ => rfl
  · rw [Pi.add_apply, ← h, Pi.add_apply, add_assoc, CharTwo.add_self_eq_zero, add_zero]
  · rw [Pi.add_apply, h, Pi.add_apply, add_assoc, CharTwo.add_self_eq_zero, add_zero]
  · congr 1
    funext x
    rw [Pi.add_apply, ha, add_zero]

omit [Fintype V] [DecidableEq D] in
/-- The indicator of the cat qubits at a cat qubit. -/
theorem ind_cW (x : D) : ind w (cW w x) = 1 := by
  classical
  rw [ind, Finset.sum_apply, sum_eq_single x]
  · rw [Pi.single_eq_same]
  · exact fun y _ hy => Pi.single_eq_of_ne (fun h => hy ((cW w).injective h).symm) _
  · exact fun h => absurd (mem_univ x) h

omit [Fintype V] [DecidableEq D] in
/-- The indicator of the cat qubits at another qubit. -/
theorem ind_of_ne {v : V} (hv : ∀ x, cW w x ≠ v) : ind w v = 0 := by
  rw [ind, Finset.sum_apply]
  exact sum_eq_zero fun x _ => Pi.single_eq_of_ne (hv x).symm _

omit [DecidableEq D] in
/-- The flip of all cat qubits of a basis state. -/
theorem flipAll_mul_ket (z : V → F2) (f : D → F2) (u : F2) (T : Matrix (D → F2) J ℂ) :
    flipAll w * ket (dW w) (conf w z f u) T = ket (dW w) (conf w z (f + 1) u) T := by
  classical
  rw [flipAll, ofX_mul_ket fun x => ind_of_ne fun y => cW_ne_dW w y x]
  congr 1
  funext v
  rw [Pi.add_apply]
  by_cases h : ∃ x, cW w x = v
  · obtain ⟨x, rfl⟩ := h
    rw [conf_cW, conf_cW, ind_cW]
    rfl
  · rw [ind_of_ne fun x hx => h ⟨x, hx⟩, add_zero, conf_of_notMem w _ _ _ fun x hx => h ⟨x, hx⟩,
      conf_of_notMem w _ _ _ fun x hx => h ⟨x, hx⟩]

/-- An operator that commutes with the flip of the cat qubits, on the states of the data `T` with
ancillas in basis states. -/
def Sym (w : D ⊕ D ⊕ Unit ↪ V) (T : Matrix (D → F2) J ℂ) (M : Matrix (V → F2) (V → F2) ℂ) :
    Prop :=
  ∀ v ∈ Submodule.span ℂ {N | ∃ z, N = ket (dW w) z T},
    M * v ∈ Submodule.span ℂ {N | ∃ z, N = ket (dW w) z T} ∧
      flipAll w * (M * v) = M * (flipAll w * v)

omit [DecidableEq D] in
/-- The identity commutes with the flip of the cat qubits. -/
theorem Sym.one (T : Matrix (D → F2) J ℂ) : Sym w T 1 := fun v hv => by
  simpa using hv

omit [DecidableEq D] in
/-- Products of operators that commute with the flip of the cat qubits. -/
theorem Sym.mul {T : Matrix (D → F2) J ℂ} {M M' : Matrix (V → F2) (V → F2) ℂ} (h' : Sym w T M')
    (h : Sym w T M) : Sym w T (M' * M) := fun v hv => by
  rw [Matrix.mul_assoc, (h' _ (h v hv).1).2, (h v hv).2, Matrix.mul_assoc]
  exact ⟨(h' _ (h v hv).1).1, rfl⟩

omit [DecidableEq D] in
/-- The symmetry from the basis states. -/
theorem Sym.of_ket {T : Matrix (D → F2) J ℂ} {M : Matrix (V → F2) (V → F2) ℂ}
    (h : ∀ z : V → F2, M * ket (dW w) z T ∈ Submodule.span ℂ {N | ∃ z, N = ket (dW w) z T} ∧
      flipAll w * (M * ket (dW w) z T) = M * (flipAll w * ket (dW w) z T)) : Sym w T M := by
  intro v hv
  refine ⟨mul_mem_of_span (by rintro _ ⟨z, rfl⟩; exact (h z).1) hv, ?_⟩
  induction hv using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨z, rfl⟩ := hg
    exact (h z).2
  | zero => simp only [Matrix.mul_zero]
  | add a b _ _ ha hb => simp only [Matrix.mul_add, ha, hb]
  | smul c a _ ha => simp only [Matrix.mul_smul, ha]

omit [DecidableEq D] in
/-- The rounds of parity checks without fault commute with the flip of all cat qubits. -/
theorem chks_sym {t : ℕ} {x₀ : D} {l : ℕ} {r r' : ℕ → F2} {M : Matrix (V → F2) (V → F2) ℂ}
    (h : MRun p θ l (chks w t x₀ l) 0 r r' M) (T : Matrix (D → F2) J ℂ) : Sym w T M := by
  classical
  have key : ∀ (N : ℕ) {r' : ℕ → F2} {M : Matrix (V → F2) (V → F2) ℂ},
      MRun p θ l (rds (chkR w x₀) (Fintype.card D * 4) N l) 0 r r' M → Sym w T M := by
    intro N
    induction N with
    | zero =>
      intro r' M h
      cases h
      exact Sym.one T
    | succ N ih =>
      intro r' M h
      obtain ⟨s₁, s₂, r₁, M₁, M₂, h1, h2, hs, rfl⟩ := h.append_inv
      obtain rfl : s₁ = 0 := by omega
      obtain rfl : s₂ = 0 := by omega
      rw [length_rds (length_chkR x₀)] at h2
      refine Sym.mul (Sym.of_ket fun z => ?_) (ih h1)
      obtain ⟨a, u, ha⟩ := chkR_ideal (J := J) h2 (z (qW w))
      have hz := ha z (fun x => z (cW w x)) T
      have hz' := ha z ((fun x => z (cW w x)) + 1) T
      have hp : (fun x => ((fun x => z (cW w x)) + 1 : D → F2) x₀ +
          ((fun x => z (cW w x)) + 1 : D → F2) x) = fun x => z (cW w x₀) + z (cW w x) := by
        funext x
        rw [Pi.add_apply, Pi.add_apply, Pi.one_apply, Pi.one_apply, add_add_add_comm,
          CharTwo.add_self_eq_zero, add_zero]
      rw [hp, ← flipAll_mul_ket, conf_self] at hz'
      rw [conf_self] at hz
      rw [hz, hz']
      split_ifs
      · rw [Matrix.mul_smul, flipAll_mul_ket]
        exact ⟨Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩), rfl⟩
      · rw [Matrix.mul_zero]
        exact ⟨zero_mem _, rfl⟩
  exact key _ h

omit [DecidableEq D] in
/-- The bit flips without fault. -/
theorem flips_ideal {O : (ℕ → F2) → D → F2} {ks : List D} {l : ℕ} {r r' : ℕ → F2}
    {M : Matrix (V → F2) (V → F2) ℂ}
    (h : MRun p θ l (ks.map fun x => MLoc.pauli (Bc := Bc) (cW w x) (fun r _ => O r x)
      fun _ _ => 0) 0 r r' M) (T : Matrix (D → F2) J ℂ) : Sym w T M := by
  classical
  induction ks generalizing l r M with
  | nil =>
    cases h
    exact Sym.one T
  | cons k ks ih =>
    obtain ⟨s₁, s₂, r₁, M₁, M₂, h1, h2, hs, rfl⟩ := h.cons_inv
    obtain rfl : s₁ = 0 := by omega
    obtain rfl : s₂ = 0 := by omega
    refine Sym.mul (ih h2) (Sym.of_ket fun z => ?_)
    cases h1 with | ok h1 => ?_
    obtain ⟨rfl, rfl⟩ := h1
    have h3 : ∀ (f : D → F2), on1 (cW w k) (pauli1 (O r₁ k) 0) *
        ket (dW w) (conf w z f (z (qW w))) T =
          ket (dW w) (conf w z (f + Pi.single k (O r₁ k)) (z (qW w))) T := by
      intro f
      rw [on1_mul_ket_off (cW_notMem w k), conf_cW, sum_eq_single (f k + O r₁ k)]
      · rw [pauli1, of_apply, ite_eq_left rfl, ite_eq_right fun h => zero_ne_one h.1, one_smul,
          update_conf_cW]
        congr 2
        funext x
        by_cases hx : x = k
        · rw [hx, Function.update_self, Pi.add_apply, Pi.single_eq_same]
        · rw [Function.update_of_ne hx, Pi.add_apply, Pi.single_eq_of_ne hx, add_zero]
      · intro y _ hy
        rw [pauli1, of_apply, ite_eq_right hy, zero_smul]
      · exact fun h => absurd (mem_univ _) h
    have h4 := h3 fun x => z (cW w x)
    have h5 := h3 ((fun x => z (cW w x)) + 1)
    rw [← flipAll_mul_ket, conf_self] at h5
    rw [conf_self] at h4
    rw [h4, h5, flipAll_mul_ket, add_right_comm]
    exact ⟨Submodule.subset_span ⟨_, rfl⟩, rfl⟩

omit [Fintype D] [DecidableEq D] in
/-- The preparations of the cat qubits in `|0⟩` without fault. -/
theorem prep0s_ideal {ks : List D} {l : ℕ} {r r' : ℕ → F2} {M : Matrix (V → F2) (V → F2) ℂ}
    (h : MRun p θ l (ks.map fun x => MLoc.prep0 (Bc := Bc) (cW w x)) 0 r r' M) (z : V → F2)
    (T : Matrix (D → F2) J ℂ) :
    M * ket (dW w) z T ∈ Submodule.span ℂ {N | ∃ z' : V → F2, (∀ x ∈ ks, z' (cW w x) = 0) ∧
      (∀ x ∉ ks, z' (cW w x) = z (cW w x)) ∧ N = ket (dW w) z' T} := by
  classical
  induction ks generalizing l r M z with
  | nil =>
    cases h
    rw [Matrix.one_mul]
    exact Submodule.subset_span ⟨z, fun x hx => absurd hx List.not_mem_nil, fun _ _ => rfl, rfl⟩
  | cons k ks ih =>
    obtain ⟨s₁, s₂, r₁, M₁, M₂, h1, h2, hs, rfl⟩ := h.cons_inv
    obtain rfl : s₁ = 0 := by omega
    obtain rfl : s₂ = 0 := by omega
    cases h1 with | ok h1 => ?_
    obtain ⟨rfl, e, rfl⟩ := h1
    rw [Matrix.mul_assoc, on1_mul_ket_off (cW_notMem w k), Matrix.mul_sum]
    refine sum_mem fun y _ => ?_
    rw [Matrix.mul_smul, Matrix.ketbra, of_apply]
    by_cases hy : y = 0
    · refine Submodule.smul_mem _ _ (Submodule.span_mono ?_ (ih h2 _))
      rintro _ ⟨z', h3, h4, rfl⟩
      refine ⟨z', fun x hx => ?_, fun x hx => ?_, rfl⟩
      · by_cases hxk : x ∈ ks
        · exact h3 x hxk
        · rw [h4 x hxk]
          obtain rfl : x = k := (List.mem_cons.1 hx).resolve_right hxk
          rw [Function.update_self, hy]
      · rw [h4 x fun h => hx (List.mem_cons_of_mem _ h), Function.update_of_ne fun h => hx ?_]
        rw [(cW w).injective h]
        exact List.mem_cons_self
    · rw [ite_eq_right hy, ite_self, zero_smul]
      exact zero_mem _

omit [Fintype D] [DecidableEq D] in
/-- The Hadamard gates without fault turn `|0⟩` into a state invariant under `X`. -/
theorem hads_ideal {ks : List D} (hks : ks.Nodup) {l : ℕ} {r r' : ℕ → F2}
    {M : Matrix (V → F2) (V → F2) ℂ}
    (h : MRun p θ l (ks.map fun x => MLoc.had (Bc := Bc) (cW w x)) 0 r r' M)
    (T : Matrix (D → F2) J ℂ) :
    (∀ z : V → F2, (∀ x ∈ ks, z (cW w x) = 0) → ∀ x ∈ ks,
      toMatrix (GenPauli.ofX (Pi.single (cW w x) 1) : Pauli V) * (M * ket (dW w) z T) =
        M * ket (dW w) z T) ∧
    ∀ z : V → F2, ∀ x ∉ ks,
      toMatrix (GenPauli.ofX (Pi.single (cW w x) 1) : Pauli V) * (M * ket (dW w) z T) =
        M * ket (dW w) (z + Pi.single (cW w x) 1) T := by
  classical
  have hX : ∀ (x : D) (z : V → F2),
      toMatrix (GenPauli.ofX (Pi.single (cW w x) 1) : Pauli V) * ket (dW w) z T =
        ket (dW w) (z + Pi.single (cW w x) 1) T := fun x z =>
    ofX_mul_ket (fun y => Pi.single_eq_of_ne (cW_ne_dW w x y).symm _) z T
  induction ks generalizing l r M with
  | nil =>
    cases h
    refine ⟨fun _ _ x hx => absurd hx List.not_mem_nil, fun z x _ => ?_⟩
    rw [Matrix.one_mul, hX, Matrix.one_mul]
  | cons k ks ih =>
    obtain ⟨s₁, s₂, r₁, M₁, M₂, h1, h2, hs, rfl⟩ := h.cons_inv
    obtain rfl : s₁ = 0 := by omega
    obtain rfl : s₂ = 0 := by omega
    cases h1 with | ok h1 => ?_
    obtain ⟨rfl, rfl⟩ := h1
    have hk := List.nodup_cons.1 hks
    obtain ⟨ih1, ih2⟩ := ih hk.2 h2
    refine ⟨fun z hz x hx => ?_, fun z x hx => ?_⟩
    · rw [Matrix.mul_assoc, on1_mul_ket_off (cW_notMem w k), hz k List.mem_cons_self,
        Matrix.mul_sum, Matrix.mul_sum]
      by_cases hxk : x = k
      · subst hxk
        refine Fintype.sum_equiv (Equiv.addRight 1) _ _ fun y => ?_
        rw [Matrix.mul_smul, Matrix.mul_smul, ih2 _ x hk.1, Matrix.mul_smul]
        have h3 : ∀ y y' : F2, hadM y 0 = hadM y' 0 := fun y y' => by
          rw [hadM, of_apply, of_apply, hb, hb, mul_zero, mul_zero]
        have h4 : Function.update z (cW w x) y + Pi.single (cW w x) 1 =
            Function.update z (cW w x) (y + 1) := by
          funext v
          by_cases hv : v = cW w x
          · rw [hv, Pi.add_apply, Function.update_self, Function.update_self, Pi.single_eq_same]
          · rw [Pi.add_apply, Function.update_of_ne hv, Function.update_of_ne hv,
              Pi.single_eq_of_ne hv, add_zero]
        rw [h4, h3 y (y + 1)]
        rfl
      · have hx' : x ∈ ks := (List.mem_cons.1 hx).resolve_left hxk
        refine sum_congr rfl fun y _ => ?_
        rw [Matrix.mul_smul, Matrix.mul_smul, ih1 _ (fun y' hy' => ?_) x hx']
        rw [Function.update_of_ne fun h : cW w y' = cW w k =>
          hk.1 (((cW w).injective h : y' = k) ▸ hy')]
        exact hz y' (List.mem_cons_of_mem _ hy')
    · have hxk : x ≠ k := fun h => hx (h ▸ List.mem_cons_self)
      have hne : cW w x ≠ cW w k := fun h => hxk ((cW w).injective h)
      rw [Matrix.mul_assoc, Matrix.mul_assoc, on1_mul_ket_off (cW_notMem w k),
        on1_mul_ket_off (cW_notMem w k), Matrix.mul_sum, Matrix.mul_sum, Matrix.mul_sum]
      refine sum_congr rfl fun y _ => ?_
      rw [Matrix.mul_smul, Matrix.mul_smul, ih2 _ x fun h => hx (List.mem_cons_of_mem _ h),
        Matrix.mul_smul, Pi.add_apply, Pi.single_eq_of_ne hne.symm, add_zero]
      congr 3
      funext v
      by_cases hv : v = cW w k
      · rw [hv, Pi.add_apply, Function.update_self, Function.update_self,
          Pi.single_eq_of_ne hne.symm, add_zero]
      · rw [Pi.add_apply, Function.update_of_ne hv, Function.update_of_ne hv, Pi.add_apply]

/-- **The preparation of a cat state without fault** (Gottesman, Section 12.2.3): the result is
`|0…0⟩ + |1…1⟩` on the cat qubits, up to a factor and the states of the other ancillas. -/
theorem prepCat_ideal {t : ℕ} {x₀ : D} {l : ℕ} {r r' : ℕ → F2}
    {M : Matrix (V → F2) (V → F2) ℂ} (h : MRun p θ l (prepCat w t x₀ l) 0 r r' M)
    (z : V → F2) (T : Matrix (D → F2) J ℂ) :
    M * ket (dW w) z T ∈ Submodule.span ℂ {N | ∃ (z' : V → F2) (u : F2),
      N = ket (dW w) (conf w z' 0 u) T + ket (dW w) (conf w z' 1 u) T} := by
  have h := h.ideal_id
  have hr := prepCat_rough (spaced_id w) h (Nat.zero_le t) z T
  have hinv : flipAll w * (M * ket (dW w) z T) = M * ket (dW w) z T := by
    obtain ⟨s₁, s₂, r₁, M₁, M₂, h1, h2, hs, rfl⟩ := h.append_inv
    obtain rfl : s₁ = 0 := by omega
    obtain rfl : s₂ = 0 := by omega
    obtain ⟨s₃, s₄, r₂, M₃, M₄, h3, h4, hs', rfl⟩ := h2.append_inv
    obtain rfl : s₃ = 0 := by omega
    obtain rfl : s₄ = 0 := by omega
    have hS := (flips_ideal h4 T).mul (chks_sym h3 T)
    have h5 : flipAll w * (M₁ * ket (dW w) z T) = M₁ * ket (dW w) z T := by
      obtain ⟨s₅, s₆, r₃, M₅, M₆, h5, h6, hs'', rfl⟩ := h1.append_inv
      obtain rfl : s₅ = 0 := by omega
      obtain rfl : s₆ = 0 := by omega
      have h7 := prep0s_ideal h5 z T
      rw [Matrix.mul_assoc]
      generalize M₅ * ket (dW w) z T = v at h7 ⊢
      induction h7 using Submodule.span_induction with
      | mem g hg =>
        obtain ⟨z', hz', -, rfl⟩ := hg
        have h8 := (hads_ideal Fintype.nodup_univList h6 T).1 z' fun x _ => hz' x
            (Fintype.mem_univList x)
        have h9 : ∀ (S : Finset D),
            toMatrix (GenPauli.ofX (∑ x ∈ S, Pi.single (cW w x) 1) : Pauli V) *
              (M₆ * ket (dW w) z' T) = M₆ * ket (dW w) z' T := by
          intro S
          induction S using Finset.induction_on with
          | empty => rw [sum_empty, GenPauli.ofX_zero, map_one, Matrix.one_mul]
          | insert x S hx ih =>
            rw [sum_insert hx, GenPauli.ofX_add, map_mul, Matrix.mul_assoc, ih,
              h8 x (Fintype.mem_univList x)]
        exact h9 univ
      | zero => simp only [Matrix.mul_zero]
      | add a b _ _ ha hb => simp only [Matrix.mul_add, ha, hb]
      | smul c a _ ha => simp only [Matrix.mul_smul, ha]
    rw [Matrix.mul_assoc, (hS _ (anc_run (spaced_id w) h1 (fun k hk => plus_anc hk) z T)).2, h5]
  have key : ∀ v ∈ nearO id w T 0 0, (2 : ℂ)⁻¹ • (v + flipAll w * v) ∈
      Submodule.span ℂ {N | ∃ (z' : V → F2) (u : F2),
        N = ket (dW w) (conf w z' 0 u) T + ket (dW w) (conf w z' 1 u) T} := by
    intro v hv
    refine Submodule.smul_mem _ _ ?_
    induction hv using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨z', b, hz', rfl⟩ := hg
      have h1 : (fun x => z' (cW w x)) = fun _ => b := funext fun x => by
        by_contra hx
        have h2 := filter_eq_empty_iff.1
          (card_eq_zero.1 (Nat.le_zero.1 ((colCard_id _).symm.trans_le hz'))) (mem_univ x)
        exact h2 fun h => hx (by rw [h, Pi.zero_apply, zero_add])
      have h2 : ket (dW w) z' T = ket (dW w) (conf w z' (fun _ => b) (z' (qW w))) T := by
        rw [← h1, conf_self]
      rw [h2, flipAll_mul_ket]
      refine Submodule.subset_span ⟨z', z' (qW w), ?_⟩
      rcases F2.eq_zero_or_eq_one b with rfl | rfl
      · rw [show ((fun _ => 0 : D → F2) + 1) = 1 from zero_add _]
        rfl
      · rw [show ((fun _ => 1 : D → F2) + 1) = 0 from funext fun _ => CharTwo.add_self_eq_zero 1,
          add_comm]
        rfl
    | zero => simp
    | add a b _ _ ha hb =>
      rw [Matrix.mul_add, add_add_add_comm]
      exact add_mem ha hb
    | smul c a _ ha =>
      rw [Matrix.mul_smul, ← smul_add]
      exact Submodule.smul_mem _ _ ha
  have h1 := key _ hr
  rwa [hinv, ← two_smul ℂ, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul] at h1

end StabKit

end HilbertMB
