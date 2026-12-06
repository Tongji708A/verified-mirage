import Mathlib.Tactic.Ring

/-!
# Subspace-separated QAP quotient (Mirage)

Stage-1 wires are committed under trapdoor `δ₁` and Stage-2 wires under an
independent trapdoor `δ₂`. A shared trapdoor lets a prover shift mass between
the stages after `r_V` without changing the combined commitment. Two distinct
evaluations of `(δ₁, δ₂)` pin both wire sums. Blinding by `Z_H` stays in the
QAP ideal.
-/

namespace VerifiedMirage.SeparatedQAPQuotient

variable {R : Type*} [CommRing R]

/-- Stage-1 commitment `C₁ = w₁ · δ₁`. -/
def stage1Commit (w1Sum δ1 : R) : R := w1Sum * δ1

/-- Stage-2 commitment `C₂ = w₂ · δ₂`. -/
def stage2Commit (w2Sum δ2 : R) : R := w2Sum * δ2

/-- Sum of the two subspace commitments. -/
def separatedCRS (w1Sum δ1 w2Sum δ2 : R) : R :=
  stage1Commit w1Sum δ1 + stage2Commit w2Sum δ2

/-- QAP wire `A = A_io + A₁ + A_r + A₂`. -/
def qapA (Aio A1 Ar A2 : R) : R := Aio + A1 + Ar + A2

/-- QAP divisibility `A · B − C = H · Z`. -/
def qapDiv (A B C H Z : R) : Prop := A * B - C = H * Z

theorem stage_commits_add (w1Sum δ1 w2Sum δ2 : R) :
    separatedCRS w1Sum δ1 w2Sum δ2 = w1Sum * δ1 + w2Sum * δ2 := by
  unfold separatedCRS stage1Commit stage2Commit
  rfl

/-- Assembled `A` satisfying the product equation passes QAP verification. -/
theorem separated_trapdoor_qap_verify
    (Aio A1 Ar A2 Bval Cval Hval Zval : R)
    (h : (Aio + A1 + Ar + A2) * Bval - Cval = Hval * Zval) :
    qapDiv (qapA Aio A1 Ar A2) Bval Cval Hval Zval := by
  unfold qapDiv qapA
  exact h

/-- Shared trapdoor: `w₁ + Δ` and `w₂ − Δ` leave `C₁ + C₂` unchanged. -/
theorem missing_trapdoor_separation_mix_attack (w1 w2 δ Δ : R) :
    let w1Forged := w1 + Δ
    let w2Forged := w2 - Δ
    w1Forged * δ + w2Forged * δ = w1 * δ + w2 * δ := by
  show (w1 + Δ) * δ + (w2 - Δ) * δ = w1 * δ + w2 * δ
  ring

theorem mix_attack_on_shared_crs (w1 w2 δ Δ : R) :
    separatedCRS (w1 + Δ) δ (w2 - Δ) δ = separatedCRS w1 δ w2 δ := by
  rw [stage_commits_add, stage_commits_add]
  ring

/-- Evaluations `(1, t₁)` and `(1, t₂)` with `(t₁ − t₂) · inv = 1` block the shift. -/
theorem distinct_trapdoor_blocks_shift
    (w1 w1' w2 w2' t1 t2 inv : R)
    (h1 : w1' * 1 + w2' * t1 = w1 * 1 + w2 * t1)
    (h2 : w1' * 1 + w2' * t2 = w1 * 1 + w2 * t2)
    (hinv : (t1 - t2) * inv = 1) :
    w2' = w2 ∧ w1' = w1 := by
  have hdiff :
      (w1' * 1 + w2' * t1) - (w1' * 1 + w2' * t2) =
        (w1 * 1 + w2 * t1) - (w1 * 1 + w2 * t2) := by
    rw [h1, h2]
  have hl :
      (w1' * 1 + w2' * t1) - (w1' * 1 + w2' * t2) = w2' * (t1 - t2) := by ring
  have hr :
      (w1 * 1 + w2 * t1) - (w1 * 1 + w2 * t2) = w2 * (t1 - t2) := by ring
  have hfac : w2' * (t1 - t2) = w2 * (t1 - t2) := by
    rw [← hl, ← hr, hdiff]
  have hz : (w2' - w2) * (t1 - t2) = 0 := by
    calc
      (w2' - w2) * (t1 - t2) = w2' * (t1 - t2) - w2 * (t1 - t2) := by ring
      _ = 0 := by rw [hfac, sub_self]
  have hkill : (w2' - w2) * ((t1 - t2) * inv) = 0 := by
    calc
      (w2' - w2) * ((t1 - t2) * inv) = ((w2' - w2) * (t1 - t2)) * inv := by ring
      _ = 0 := by rw [hz, zero_mul]
  have hw2 : w2' = w2 := by
    have h0 : (w2' - w2) * 1 = 0 := by rwa [hinv] at hkill
    exact sub_eq_zero.mp (by simpa [mul_one] using h0)
  refine ⟨hw2, ?_⟩
  have h1' : w1' * 1 + w2 * t1 = w1 * 1 + w2 * t1 := by simpa [hw2] using h1
  have hsub := congrArg (fun x => x - w2 * t1) h1'
  have hcancel : w1' * 1 = w1 * 1 := by simpa [add_sub_cancel_right] using hsub
  simpa [mul_one] using hcancel

/-- Adding `r_A · Z_H` and `r_B · Z_H` preserves divisibility by `Z_H`. -/
theorem blinding_zero_knowledge_qap (A B C rA rB ZH : R) :
    ((A + rA * ZH) * (B + rB * ZH) - C) - (A * B - C) =
      ZH * (rA * B + A * rB + rA * rB * ZH) := by
  ring

end VerifiedMirage.SeparatedQAPQuotient
