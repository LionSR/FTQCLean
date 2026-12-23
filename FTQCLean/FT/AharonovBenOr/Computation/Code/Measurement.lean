/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Code.NoisyRead

/-!
# An exact measured instrument, including erroneous classical reports

The reported string can depend on every measured symbol. The bound
on corrupted positions holds separately for every raw word.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

variable {W : Target.SetUp Q}

namespace Definition20

variable (h : Definition20 G W S q 1)

open SupportedChannel

theorem physical_readout {D : Device Q one S} (hd : D.IsTP)
    (hs : ∀ i, D.op i ∈ sector h.code k) :
    let z := h.finishRows
    ∀ (F : Finset z.net.Live), k + F.card ≤ q →
    ∀ (d : z.Fault F) (report : Wire S Q → Wire S Q),
    (∀ x, ∃ t : Finset S, F.card + t.card ≤ q ∧ ∀ i ∉ t, x i = report x i) →
    let K := (z.operate (z.flags F) d).comp D
    let read := Reader.voteRow S W.blank ∘ report
    (∀ ρ, born read (K.map ρ) = born (oneBasis Q) ρ) ∧
    ∀ (R : Ports) ρ, cq read ((K.tensorRight R.Carrier).map ρ) = cq (oneBasis Q) ρ := by
  intro z F hk d report hr K read
  have hp : ∀ i a x, K.op i x a ≠ 0 → read x = oneBasis Q a := by
    intro i a x hx
    obtain ⟨t, ht, he⟩ := hr x
    exact h.finish_vote k F hk d i.1 (D.op i.2) (hs i.2) x a hx t ht (report x) he
  let L : SupportedChannel (fun a x => read x = oneBasis Q a) :=
    ⟨K, (z.operate_tp _ _).comp hd, hp⟩
  exact ⟨L.born_map _ _ (fun _ _ hy => hy), fun _ => L.cq_map _ _ (fun _ _ hy => hy)⟩

end Definition20

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
