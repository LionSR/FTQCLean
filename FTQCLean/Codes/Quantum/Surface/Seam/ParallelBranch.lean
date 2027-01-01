/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.Surface.Seam.ParallelIncidence

/-!
# Opening bridges, physical records and the noisy final X split

A Z hook contributes a character of the input even though Z does not flip
any Z-target report. Propagating that character gives the surviving data
Pauli. This allows the noisy X bridge read, its reported feedback, and final
idles to be attached to the exact unnormalized branch.
-/

open Finset ManyBody QuantumCircuit Matrix
open LatticeSurgery.Seam.Noise (DataBits Rows ideal)
open LatticeSurgery.Seam.CircuitNoise (Frame SplitFaults splitOperator)

namespace LatticeSurgery.Seam.Parallel

variable {m : ℕ}

def Incoming (m : ℕ) : Site m → Type :=
  Sum.elim (fun _ => Unit) (Sum.elim (fun _ => F2) (fun _ => Unit))

instance (v : Site m) : Fintype (Incoming m v) := by
  rcases v with r|q|i <;> dsimp [Incoming] <;> infer_instance

instance (v : Site m) : DecidableEq (Incoming m v) := by
  rcases v with r|q|i <;> dsimp [Incoming] <;> infer_instance

def incomingLabel (x : Early.Word m) : Config (Incoming m)
  | .inl _ | .inr (.inr _) => ()
  | .inr (.inl q) => x q

private noncomputable def openSite : (v : Site m) → KrausFamily (Incoming m v) F2
  | .inl _ => .single fun a _ => if a = 0 then 1 else 0
  | .inr (.inl _) => .single (1 : Matrix F2 F2 ℂ)
  | .inr (.inr _) => .single fun _ _ => plusAmp

noncomputable def openLayer (m : ℕ) : Layer (grid m) KrausGate (Incoming m) (Register m) :=
  .ofOnsite openSite

/-- Every native first-layer branch prepares the bridges in plus at the
same tick as the fresh targets. Rereads use prepare instead. -/
theorem open_layer_eq (p : (openLayer m).Index) :
    ((openLayer m).kraus KrausGate.ev p).submatrix id incomingLabel =
      ((prepare m).kraus KrausGate.ev (ready m)).submatrix id label * attach m := by
  apply Matrix.ext
  intro (w : Bits m) (x : Early.Word m)
  rw [Matrix.mul_apply,Matrix.submatrix_apply]
  erw [Layer.kraus_ofOnsite (Γ := grid m) (G := KrausGate) KrausGate.ev openSite,
    piKronecker_apply,Fintype.prod_sum_type]
  conv_lhs => rhs; rw [Fintype.prod_sum_type]
  change (∏ j, if w (.inl j) = 0 then (1 : ℂ) else 0) *
    ((∏ q, (1 : Matrix F2 F2 ℂ) (w (.inr (.inl q))) (x q)) * ∏ _ : Fin m, plusAmp) = _
  simp only [Matrix.one_apply,Fintype.prod_boole,prod_const,card_univ,Fintype.card_fin,
    Matrix.submatrix_apply,prepare_apply,ite_mul,one_mul,zero_mul,Function.id_def]
  have eq (y : DataBits m) : w = Sum.elim (0 : Word m) y ↔
      (∀ j, w (.inl j) = 0) ∧ y = w ∘ Sum.inr := by
    rw [eq_comm,pack_eq]
    exact and_congr (forall_congr' fun _ => eq_comm) funext_iff.symm
  change _ = ∑ y : DataBits m, if w = Sum.elim (0 : Word m) y then attach m y x else 0
  by_cases zero : ∀ j, w (.inl j) = 0
  · have cond (y : DataBits m) : w = Sum.elim (0 : Word m) y ↔ y = w ∘ Sum.inr :=
      (eq y).trans (and_iff_right zero)
    simp only [ite_eq_left zero,cond,sum_ite_eq',mem_univ,ite_true]
    change (if ∀ q, w (.inr (.inl q)) = x q then plusAmp ^ m else 0) =
      if (w ∘ Sum.inr) ∘ Sum.inl = x then plusAmp ^ m else 0
    have same : (w ∘ Sum.inr) ∘ Sum.inl = x ↔ ∀ q, w (.inr (.inl q)) = x q := funext_iff
    simp only [same]
  · have no (y : DataBits m) : w ≠ Sum.elim (0 : Word m) y := fun h => zero ((eq y).mp h).1
    simp only [ite_eq_right zero,ite_eq_right (no _),sum_const_zero]

noncomputable def back (d : Tick) (z : Word m) : DataBits m :=
  ∑ b ∈ gates d, Pi.single (wire b) (z (row b))

private theorem back_dot (d : Tick) (z : Word m) (x : DataBits m) :
    back d z ⬝ᵥ x = z ⬝ᵥ increment d x := by
  simp [back,increment,sum_dotProduct,dotProduct_sum,single_dotProduct,dotProduct_single]

noncomputable def pull (ds : List Tick) (z : Word m) := (ds.map (fun d => back d z)).sum

theorem pull_dot (ds : List Tick) (z : Word m) (x : DataBits m) :
    pull ds z ⬝ᵥ x = z ⬝ᵥ delta ds x := by
  induction ds with
  | nil => simp [pull,delta]
  | cons d ds ih =>
    change (back d z + pull ds z) ⬝ᵥ x = z ⬝ᵥ (increment d x + delta ds x)
    rw [add_dotProduct,dotProduct_add,back_dot,ih]

noncomputable def residual (l : Slot m) (e : Label l) : Pauli (Data m) :=
  let P := inserted l e
  ⟨dataX l e,P.z ∘ Sum.inr + pull (ticks.take (cut l)) (P.z ∘ Sum.inl),P.phase⟩

private theorem phase_eq (l : Slot m) (e : Label l) (x : DataBits m) :
    (residual l e).z ⬝ᵥ x = (inserted l e).z ⬝ᵥ Sum.elim (delta (ticks.take (cut l)) x) x := by
  rw [residual,add_dotProduct,pull_dot]
  change _ = ∑ i, _
  rw [Fintype.sum_sum_type]
  exact add_comm _ _

theorem faulty_eq (l : Slot m) (e : Label l) (s : Word m) :
    faulty l e s = Pauli.toMatrix (residual l e) * Time.observe (s + current l e) := by
  ext y x
  rw [faulty_apply,serial_diag,mul_diagonal,Pauli.toMatrix_apply,phase_eq]
  change _ = (if y = x + dataX l e then amplitude l e x else 0) * _
  have eq : surfaceMergeHZ m *ᵥ x = s + current l e ↔ s = surfaceMergeHZ m *ᵥ x + current l e := by
    constructor <;> rintro h <;> rw [h,add_assoc,F2.vec_add_self,add_zero]
  simp only [eq]
  split_ifs <;> simp_all only [and_self,not_true_eq_false,mul_one,mul_zero]
  all_goals tauto

theorem transport (s : Word m) (P : Pauli (Data m)) :
    Time.observe s * Pauli.toMatrix P =
      Pauli.toMatrix P * Time.observe (s + surfaceMergeHZ m *ᵥ P.x) := by
  ext y x
  rw [serial_diag,serial_diag,diagonal_mul,mul_diagonal,Pauli.toMatrix_apply]
  by_cases h : y = x + P.x
  · subst y
    simp only [ite_true,mulVec_add]
    have eq := F2.vec_add_eq_iff (surfaceMergeHZ m *ᵥ x) (surfaceMergeHZ m *ᵥ P.x) s
    simp only [eq]
    ring
  · simp [h]

noncomputable def clean (s : Word m) : Matrix (DataBits m) (DataBits m) ℂ :=
  ((instrument m).kraus KrausGate.ev ((recordEquiv m).symm s)).submatrix label label

theorem clean_eq (s : Word m) : clean s = Time.observe s := by
  rw [clean,instrument_eq]
  exact congrArg _ ((recordEquiv m).apply_symm_apply s)

/-- Product of actual full readout branches in chronological order. -/
noncomputable def scans (rs : List (Word m)) := (rs.map clean).reverse.prod

private theorem scans_transport (rs : List (Word m)) (P : Pauli (Data m)) :
    scans rs * Pauli.toMatrix P =
      Pauli.toMatrix P * scans (rs.map (· + surfaceMergeHZ m *ᵥ P.x)) := by
  induction rs with
  | nil => simp [scans]
  | cons r rs ih =>
    have next (s : Word m) (xs : List (Word m)) : scans (s::xs) = scans xs * clean s := by
      simp [scans]
    rw [next,Matrix.mul_assoc,clean_eq,transport,← Matrix.mul_assoc,ih,List.map_cons,next,
      clean_eq,Matrix.mul_assoc]

/-- Exact reduction for any full tape with a single physical scan fault.
The unchanged prefix, current displacement and persistent suffix are the
three cases in raw. This is a matrix equality on all live data. -/
theorem taped (pre post : List (Word m)) (s : Word m) (l : Slot m) (e : Label l) :
    scans post * (faulty l e s * scans pre) =
      Pauli.toMatrix (residual l e) *
        (scans (post.map (· + later l e)) * (clean (s + current l e) * scans pre)) := by
  rw [faulty_eq,clean_eq,Matrix.mul_assoc (Pauli.toMatrix _),← Matrix.mul_assoc (scans post),
    scans_transport,Matrix.mul_assoc]
  rfl

theorem observe_gauge (s : Rows m) {ψ : Early.Word m → ℂ}
    (enc : ψ ∈ (incoming m).codeSpace) :
    Time.observe (Sum.elim 0 s) *ᵥ (ideal s *ᵥ ψ) = ideal s *ᵥ ψ := by
  rw [Time.observe,← Matrix.mulVec_mulVec,Matrix.mulVec_mulVec _ (Noise.reread _) (ideal s)]
  change Early.scanRows univ.toList 0 *ᵥ ((Noise.reread s * ideal s) *ᵥ ψ) = _
  rw [Noise.reread_ideal,ite_eq_left rfl]
  have h := Early.scanRows_error univ.toList 0 0 s enc
  simpa [Early.oldWord,Persistent.shift] using h

private theorem open_gauge (s : Rows m) {ψ : Early.Word m → ℂ}
    (enc : ψ ∈ (incoming m).codeSpace) :
    clean (Sum.elim 0 s) *ᵥ (attach m *ᵥ ψ) = ideal s *ᵥ ψ := by
  rw [clean_eq,Time.observe,Matrix.mulVec_mulVec,Matrix.mul_assoc,Time.reread_attach,
    ← Matrix.mulVec_mulVec]
  have h := Early.scanRows_error univ.toList 0 0 s enc
  simpa [Early.oldWord,Persistent.shift] using h

private theorem stable_gauge (s : Rows m) (n : ℕ) {ψ : Early.Word m → ℂ}
    (enc : ψ ∈ (incoming m).codeSpace) :
    scans (List.replicate n (Sum.elim 0 s)) *ᵥ (ideal s *ᵥ ψ) = ideal s *ᵥ ψ := by
  induction n with
  | zero => simp [scans]
  | succ n ih =>
    rw [List.replicate_succ,show scans (Sum.elim 0 s :: List.replicate n (Sum.elim 0 s)) =
      scans (List.replicate n (Sum.elim 0 s)) * clean (Sum.elim 0 s) by simp [scans],
      ← Matrix.mulVec_mulVec,clean_eq,observe_gauge _ enc,ih]

private theorem clean_gauge (n k : ℕ) (s : Rows m) {ψ : Early.Word m → ℂ}
    (enc : ψ ∈ (incoming m).codeSpace) :
    let z : Word m := Sum.elim 0 s
    (scans (List.replicate k z) * (clean z * scans (List.replicate n z))) *ᵥ (attach m *ᵥ ψ) =
      ideal s *ᵥ ψ := by
  dsimp only
  cases n with
  | zero =>
    rw [List.replicate_zero,show scans ([] : List (Word m)) = 1 by simp [scans],Matrix.mul_one,
      ← Matrix.mulVec_mulVec,open_gauge _ enc,stable_gauge _ _ enc]
  | succ n =>
    rw [List.replicate_succ,show scans (Sum.elim 0 s :: List.replicate n (Sum.elim 0 s)) =
      scans (List.replicate n (Sum.elim 0 s)) * clean (Sum.elim 0 s) by simp [scans]]
    simp only [← Matrix.mulVec_mulVec]
    rw [open_gauge _ enc,stable_gauge _ _ enc,clean_eq,observe_gauge _ enc,stable_gauge _ _ enc]

/-- In the branch displaced by the given fault, the actual noisy final
X bras, reported feedback, and final patch waits have their full coefficient
and residual Pauli. The incoming projector acts on the original patch state. -/
theorem split_gauge (pre post : ℕ) (s : Rows m) (l : Slot m) (e : Label l)
    (h : SplitFaults m) (t : Fin m → F2) {ψ : Early.Word m → ℂ}
    (enc : ψ ∈ (incoming m).codeSpace) :
    let z : Word m := Sum.elim 0 s
    let P := residual l e
    let F : Frame m := ⟨P,1⟩
    let A := scans (List.replicate post (z + later l e)) *
      (faulty l e (z + current l e) * scans (List.replicate pre z))
    splitOperator h t *ᵥ (A *ᵥ (attach m *ᵥ ψ)) =
      h.coeff s t F •
        (Pauli.toMatrix (h.output t F) *ᵥ (Split.parityProj m (Time.bit s) *ᵥ ψ)) := by
  dsimp only
  rw [taped,List.map_replicate,add_assoc,F2.vec_add_self,add_zero,
    add_assoc,F2.vec_add_self,add_zero,
    ← Matrix.mulVec_mulVec,clean_gauge _ _ _ enc,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec]
  rw [Matrix.mul_assoc,CircuitNoise.split_matrix (F := ⟨residual l e,1⟩),Matrix.smul_mulVec,
    ← Matrix.mulVec_mulVec]
  simp [CircuitNoise.SplitFaults.coeff]

end LatticeSurgery.Seam.Parallel
