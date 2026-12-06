import Mathlib.Algebra.Ring.Prod
import Mathlib.Tactic.Ring

/-!
# Stage-1 coin-prediction routing (Mirage)

The Stage-1 wire check is the affine MAC `γ * id + val - β`. If the prover may
choose the source value after the coins `(γ, β)` are public, a forged value
makes two wires with different ids pass the check. If both wires are locked
before the coins, two independent challenges with invertible difference force
the ids and the values to agree. The same two-coin subtraction extracts a
linear MAC error. On `ℤ × ℤ` a nonzero difference need not be invertible.
-/

namespace VerifiedMirage.MirageSoundnessExtractor

/-- Affine Stage-1 check on one wire. -/
def wireCheck {R : Type*} [CommRing R] (γ β id val : R) : R :=
  γ * id + val - β

def honestIdA : ℤ := 0
def honestValA : ℤ := 10
def targetIdB : ℤ := 1
def targetValB : ℤ := 4

/-- Value substituted after `(γ, β)` are known:
`(γ * 1 + val_B - β) - γ * 0 + β`. -/
def forgedValA (γ β : ℤ) : ℤ :=
  (γ * targetIdB + targetValB - β) - γ * honestIdA + β

/-- Coins revealed before the source value is locked let a prover retarget
`val_A` so the checks agree on wire ids `0 ≠ 1`. -/
theorem premature_coin_routing_forgery_counterexample (γ β : ℤ) :
    targetIdB ≠ honestIdA ∧ honestValA ≠ targetValB ∧
      forgedValA γ β = γ + targetValB ∧
      wireCheck γ β honestIdA (forgedValA γ β) =
        wireCheck γ β targetIdB targetValB := by
  unfold forgedValA wireCheck honestIdA honestValA targetIdB targetValB
  refine ⟨?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · ring
  · ring

/-- Two locked checks with invertible coin gap force equal ids and values. -/
theorem locked_stage1_catches_wire_id_mismatch
    {R : Type*} [CommRing R]
    (idA idB valA valB γ1 γ2 β inv : R)
    (h1 : wireCheck γ1 β idA valA = wireCheck γ1 β idB valB)
    (h2 : wireCheck γ2 β idA valA = wireCheck γ2 β idB valB)
    (hinv : (γ1 - γ2) * inv = 1) :
    idA = idB ∧ valA = valB := by
  unfold wireCheck at h1 h2
  have h1' : γ1 * idA + valA = γ1 * idB + valB := by
    have h := congrArg (fun t => t + β) h1
    simpa [sub_add_cancel] using h
  have h2' : γ2 * idA + valA = γ2 * idB + valB := by
    have h := congrArg (fun t => t + β) h2
    simpa [sub_add_cancel] using h
  have hgap : (γ1 - γ2) * (idA - idB) = 0 := by
    calc
      (γ1 - γ2) * (idA - idB)
          = (γ1 * idA + valA) - (γ1 * idB + valB)
            - ((γ2 * idA + valA) - (γ2 * idB + valB)) := by ring
      _ = 0 := by rw [h1', h2']; ring
  have hcomm : inv * (γ1 - γ2) = 1 := by
    simpa [mul_comm] using hinv
  have hid : idA = idB := by
    have hmul : inv * ((γ1 - γ2) * (idA - idB)) = 0 := by
      rw [hgap, mul_zero]
    have hassoc : (inv * (γ1 - γ2)) * (idA - idB) = 0 := by
      simpa [mul_assoc] using hmul
    rw [hcomm, one_mul] at hassoc
    exact sub_eq_zero.mp hassoc
  refine ⟨hid, ?_⟩
  have hval : γ1 * idA + valA = γ1 * idA + valB := by
    simpa [hid] using h1'
  exact add_left_cancel hval

/-- Two MAC openings `e0 + r * e1 = 0` with invertible challenge gap kill both errors. -/
theorem mirage_mac_two_coin_extract
    {R : Type*} [CommRing R] (e0 e1 r1 r2 inv : R)
    (h1 : e0 + r1 * e1 = 0) (h2 : e0 + r2 * e1 = 0)
    (hinv : (r1 - r2) * inv = 1) :
    e0 = 0 ∧ e1 = 0 := by
  have hgap : (r1 - r2) * e1 = 0 := by
    calc
      (r1 - r2) * e1 = (e0 + r1 * e1) - (e0 + r2 * e1) := by ring
      _ = 0 := by rw [h1, h2]; ring
  have hcomm : inv * (r1 - r2) = 1 := by
    simpa [mul_comm] using hinv
  have he1 : e1 = 0 := by
    have hmul : inv * ((r1 - r2) * e1) = 0 := by
      rw [hgap, mul_zero]
    have hassoc : (inv * (r1 - r2)) * e1 = 0 := by
      simpa [mul_assoc] using hmul
    rw [hcomm, one_mul] at hassoc
    exact hassoc
  refine ⟨?_, he1⟩
  simpa [he1] using h1

/-- On `ℤ × ℤ` a nonzero coin gap can be a zero divisor, so it has no inverse. -/
theorem mirage_nonunit_ring_obstruction :
    let gap : ℤ × ℤ := (2, 0)
    let witness : ℤ × ℤ := (0, 3)
    gap ≠ 0 ∧ witness ≠ 0 ∧ gap * witness = 0 ∧
      ∀ inv : ℤ × ℤ, gap * inv ≠ 1 := by
  intro gap witness
  refine ⟨?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · decide
  · intro inv h
    have hsnd := congrArg Prod.snd h
    simp [gap] at hsnd

end VerifiedMirage.MirageSoundnessExtractor
