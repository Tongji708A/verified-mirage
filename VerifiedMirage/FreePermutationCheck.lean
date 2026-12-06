import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Ring.Prod
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Ring

/-!
# Free permutation check (Mirage)

Mirage routes universal-circuit wires with a grand product of affine checks
`γ · id + v − β`. Because the ambient ring is commutative, that product does not
depend on wire order, so an arbitrary permutation is checked in `O(N)`
multiplications. A Waksman network on `N = 2^s` wires still uses
`N · s − N + 1` switches.
-/

namespace VerifiedMirage.FreePermutationCheck

open Finset BigOperators

variable {R : Type*} [CommRing R]

/-- Affine check placed on one routed wire. -/
def wireCheck (γ β id v : R) : R := γ * id + v - β

/-- Product of the two checks on a swapped pair of wires. -/
def pairProduct (γ β id0 v0 id1 v1 : R) : R :=
  wireCheck γ β id0 v0 * wireCheck γ β id1 v1

/-- Swapping the two wires does not change the pair product. -/
theorem transposed_pair_product_equal (γ β id0 v0 id1 v1 : R) :
    pairProduct γ β id0 v0 id1 v1 = pairProduct γ β id1 v1 id0 v0 := by
  unfold pairProduct wireCheck
  ring

/-- Three-wire grand product, written in index order `0, 1, 2`. -/
theorem grandProduct_fin3 (f : Fin 3 → R) :
    ∏ i ∈ (Finset.univ : Finset (Fin 3)), f i = f 0 * f 1 * f 2 := by
  have huniv : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
  rw [huniv]
  rw [Finset.prod_insert (by decide : (0 : Fin 3) ∉ ({1, 2} : Finset (Fin 3)))]
  rw [Finset.prod_insert (by decide : (1 : Fin 3) ∉ ({2} : Finset (Fin 3)))]
  rw [Finset.prod_singleton]
  ring

/-- A 3-cycle `(0 → 1 → 2 → 0)` and a 4-wire rotation leave the product fixed. -/
theorem perm_bijection_grand_product (f : Fin 3 → R) (g : Fin 4 → R) :
    (∏ i ∈ (Finset.univ : Finset (Fin 3)), f i) = f 1 * f 2 * f 0 ∧
      g 0 * g 1 * g 2 * g 3 = g 1 * g 2 * g 3 * g 0 := by
  constructor
  · rw [grandProduct_fin3]
    ring
  · ring

/-- Switches in a Waksman network on `N = 2^s` wires: `N · s − N + 1`. -/
def waksmanSwitchCount (s : ℕ) : ℕ := 2 ^ s * s - 2 ^ s + 1

/-- Mirage pays two product gates per wire: the running product and its inverse. -/
def mirageProductGateCount (s : ℕ) : ℕ := 2 * 2 ^ s

/-- For `s ≥ 4` (`N ≥ 16`) the linear Mirage check is strictly smaller. -/
theorem waksman_vs_mirage_gate_saving (s : ℕ) (hs : 4 ≤ s) :
    mirageProductGateCount s < waksmanSwitchCount s := by
  unfold mirageProductGateCount waksmanSwitchCount
  set N := 2 ^ s
  have hNpos : 0 < N := Nat.pow_pos (by decide : 0 < 2)
  have hsub : N * s - N = N * (s - 1) := by
    calc
      N * s - N = N * s - N * 1 := by rw [Nat.mul_one]
      _ = N * (s - 1) := by rw [← Nat.mul_sub_left_distrib]
  have hlt : 2 * N < N * (s - 1) := by
    have hcoeff : 2 < s - 1 := by omega
    calc
      2 * N < (s - 1) * N := Nat.mul_lt_mul_of_pos_right hcoeff hNpos
      _ = N * (s - 1) := Nat.mul_comm _ _
  have hgoal : 2 * N < N * (s - 1) + 1 := Nat.lt_add_right 1 hlt
  simpa [hsub] using hgoal

/-- One step of the in-circuit running product. -/
def stepAcc (acc f : R) : R := acc * f

/-- Three successive steps rebuild the ordered product `f0 * f1 * f2`. -/
theorem running_product_step_soundness (f0 f1 f2 acc1 acc2 acc3 : R)
    (h1 : acc1 = stepAcc 1 f0) (h2 : acc2 = stepAcc acc1 f1) (h3 : acc3 = stepAcc acc2 f2) :
    acc3 = f0 * f1 * f2 := by
  rw [h3, h2, h1]
  unfold stepAcc
  ring

end VerifiedMirage.FreePermutationCheck
