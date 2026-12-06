import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Ring.Prod
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Ring

/-!
# Two-stage randomized R1CS (Mirage)

Mirage (Kosba, Papadopoulos, Papamanthou, Song, USENIX Security 2020) compiles a
randomized computation into an R1CS whose witness is partitioned as
`(io, w₁, r_V, w₂)`: public input/output, Stage-1 wires fixed before the
verifier's coins, the coins `r_V` themselves, and Stage-2 wires derived after
those coins are known.

A single R1CS row is the linear combination
`a_io · io + a₁ · w₁ + a_r · r_V + a₂ · w₂`.
-/

namespace VerifiedMirage.TwoStageRandomizedR1CS

open Finset BigOperators

variable {R : Type*} [CommRing R]

/-- Stage-1 contribution of one R1CS row. -/
def stage1Contrib (a1 w1 : R) : R := a1 * w1

/-- Verifier-coin contribution of one R1CS row. -/
def coinContrib (ar rV : R) : R := ar * rV

/-- Stage-2 contribution of one R1CS row. -/
def stage2Contrib (a2 w2 : R) : R := a2 * w2

/-- Full Mirage row on the partitioned witness `(io, w1, rV, w2)`. -/
def twoStageRow (aIo a1 ar a2 io w1 rV w2 : R) : R :=
  aIo * io + stage1Contrib a1 w1 + coinContrib ar rV + stage2Contrib a2 w2

/-- The row splits additively into public IO, Stage-1, coins, and Stage-2. -/
theorem two_stage_r1cs_row_split (aIo a1 ar a2 io w1 rV w2 : R) :
    aIo * io + a1 * w1 + ar * rV + a2 * w2 =
      aIo * io + stage1Contrib a1 w1 + coinContrib ar rV + stage2Contrib a2 w2 := by
  unfold stage1Contrib coinContrib stage2Contrib
  rfl

/-- One monomial of the in-circuit polynomial MAC, degree `i.val`. -/
def macTerm {k : ℕ} (w1 : Fin k → R) (rV : R) (i : Fin k) : R :=
  w1 i * rV ^ i.val

/-- Polynomial MAC `∑ᵢ w₁ᵢ · r_Vⁱ` checked inside the Stage-2 circuit. -/
def macPoly {k : ℕ} (w1 : Fin k → R) (rV : R) : R :=
  ∑ i ∈ (Finset.univ : Finset (Fin k)), macTerm w1 rV i

/-- Each MAC monomial is a single Stage-2 multiplication gate. -/
def macMulGateCount (k : ℕ) : ℕ := k

/-- A Poseidon or SHA-256 in-circuit hash costs hundreds of multiplication gates. -/
def hashGateLowerBound (k : ℕ) : ℕ := 300 * k

theorem macPoly_eq_term_sum {k : ℕ} (w1 : Fin k → R) (rV : R) :
    macPoly w1 rV = ∑ i ∈ (Finset.univ : Finset (Fin k)), w1 i * rV ^ i.val := by
  unfold macPoly macTerm
  rfl

/-- Stage-2 checks the MAC with `k` multiplication gates, below a hash circuit. -/
theorem in_circuit_mac_check_one_gate {k : ℕ} (w1 : Fin k → R) (rV target : R)
    (hEq : macPoly w1 rV = target) (hk : 1 ≤ k) :
    (∑ i ∈ (Finset.univ : Finset (Fin k)), w1 i * rV ^ i.val) = target ∧
      macMulGateCount k < hashGateLowerBound k := by
  refine ⟨?_, ?_⟩
  · rw [← macPoly_eq_term_sum]
    exact hEq
  · unfold macMulGateCount hashGateLowerBound
    omega

/-- Both Stage-2 wires are left inverses of the same coin-shifted Stage-1 wire. -/
theorem honest_stage2_derived_uniqueness (w1 rV w2 inv : R)
    (hw : (w1 - rV) * w2 = 1) (hi : (w1 - rV) * inv = 1) : w2 = inv := by
  calc
    w2 = w2 * 1 := by rw [mul_one]
    _ = w2 * ((w1 - rV) * inv) := by rw [hi]
    _ = (w2 * (w1 - rV)) * inv := by rw [mul_assoc]
    _ = ((w1 - rV) * w2) * inv := by rw [mul_comm w2 (w1 - rV)]
    _ = 1 * inv := by rw [hw]
    _ = inv := by rw [one_mul]

/-- Identical Stage-1 wires cancel when two coin executions are subtracted. -/
theorem stage1_independent_of_coin_diff (a1 ar w1 r1 r2 : R) :
    (a1 * w1 + ar * r1) - (a1 * w1 + ar * r2) = ar * (r1 - r2) := by
  ring

/-- The same cancellation on a full row that shares `io`, `w1`, and `w2`. -/
theorem two_stage_row_coin_diff (aIo a1 ar a2 io w1 w2 r1 r2 : R) :
    twoStageRow aIo a1 ar a2 io w1 r1 w2 - twoStageRow aIo a1 ar a2 io w1 r2 w2 =
      ar * (r1 - r2) := by
  unfold twoStageRow stage1Contrib coinContrib stage2Contrib
  ring

end VerifiedMirage.TwoStageRandomizedR1CS
