import FTQCLean.FT.AharonovBenOr.Gadget.Native.CleanDecoder

/-! Regressions for coherent report amplitudes and the two physical report branches. -/

open scoped BigOperators
open FTQCLean.AharonovBenOr
open NativeCleanStack CleanRawSyndromeInstrument

private def copySign : (Unit → ℂ) →ₗ[ℂ] (Unit × Bool → ℂ) where
  toFun u x := if x.2 then u () else -u ()
  map_add' u v := by
    funext x
    rcases x with ⟨⟨⟩, k⟩
    cases k <;> simp [add_comm]
  map_smul' z u := by
    funext x
    rcases x with ⟨⟨⟩, k⟩
    cases k <;> simp

example (u : Unit → ℂ) : bindStack copySign copySign u ((), false, true) = -u () := rfl
example (u : Unit → ℂ) : bindStack copySign copySign u ((), false, false) = -(-u ()) := rfl
example (u : Unit → ℂ) : bindStack copySign copySign u ((), true, false) = -u () := rfl

private instance : Fact (Nat.Prime 5) := ⟨by decide⟩
private abbrev Word := Fin 2 → ZMod 5

example (check : Word →+ ZMod 5) (C : LinearCode (ZMod 5) (Fin 2))
    (raw : Fin 2 → Word) (u : Word × Bool → ℂ) (reserve : Word → ℂ)
    (x z : Word) (h : 0 < hammingNorm (correctionLeader C (raw 0))) :
    halfStack check C 0 1 0 reserve u ((x, true), raw, z) =
      (reserve x * rawMultiplier check 1 raw z) * u (z, true) :=
  halfStack_reject check C 0 1 0 reserve u (x, true) raw z h

example (check : Word →+ ZMod 5) (C : LinearCode (ZMod 5) (Fin 2))
    (raw : Fin 2 → Word) (u : Word × Bool → ℂ) (reserve : Word → ℂ)
    (x z : Word) (h : hammingNorm (correctionLeader C (raw 1)) ≤ 1) :
    halfStack check C 1 1 1 reserve u ((x, false), raw, z) =
      let w := x + correctionLeader C (raw 1)
      (reserve z * rawMultiplier check 1 raw w) * u (w, false) :=
  halfStack_accept check C 1 1 1 reserve u (x, false) raw z h
