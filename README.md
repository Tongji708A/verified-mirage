# Verified Mirage Universal Randomized-Circuit zkSNARK in Lean 4

[![Lean CI](https://github.com/Tongji708A/verified-mirage/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/Tongji708A/verified-mirage/actions/workflows/lean_action_ci.yml)

This repository contains an independent Lean 4 + [mathlib](https://github.com/leanprover-community/mathlib4) formalization of the core mathematical and cryptographic invariants of *Mirage: Succinct Arguments for Randomized Algorithms with Applications to Universal zk-SNARKs* by Ahmed Kosba, Dimitrios Papadopoulos, Charalampos Papamanthou, and Dawn Song (USENIX Security 2020, pp. 2129–2146), pinned to **Lean 4.31.0** (`mathlib v4.31.0`).

> [!NOTE]
> **Disclaimer & Original Authors' Rights Notice**: All rights, intellectual property, cryptographic designs, protocol specifications, any applicable patent rights, and academic credit for the underlying scheme belong exclusively to the original paper authors and their respective rightsholders. This repository is an independent, non-commercial academic effort that solely establishes a **reference formal verification** of selected mathematical invariants in Lean 4; it claims no ownership, endorsement, affiliation, or patent license over the original protocol, and is provided strictly "AS IS" without warranty of any kind.

## What We Accomplished

We constructed the first independent, zero-`sorry` Lean 4.31.0 (`mathlib v4.31.0`) formalization of the core algebraic and cryptographic invariants of **Mirage** (21 machine-checked declarations across 4 modules, kernel trust level 0):

- **Randomized R1CS (`TwoStageRandomizedR1CS.lean`)**: Formalizes Mirage's two-round witness model `(w_1 → r_V → w_2)` enabling native random challenges *inside* an R1CS circuit without expensive in-circuit cryptographic hash gates!
- **`O(N)` Routing Without Waksman Networks (`FreePermutationCheck.lean`)**: Proves how universal zkSNARK wire routing `(wire_id, val)` reduces from `O(N log N)` permutation switches to `2N` linear randomized product gates using Mirage's internal verifier coin `r_V`!
- **Subspace-Separated QAP (`SeparatedQAPQuotient.lean`)**: Formalizes `(A_1 w_1 + A_2 r_V + A_3 w_2)` quotient divisibility.
- **Transcript-Order Soundness (`MirageSoundnessExtractor.lean`)**: Exhibits an explicit routing-spoof attack if `w_1` can be modified after `r_V` is revealed, and proves sound extraction when `w_1` is committed in Stage 1.

| Paper result / invariant | Lean declarations | Source |
|---|---|---|
| Partitioning R1CS witness into Phase-1 committed `w_1`, public verifier coins `r_V`, and Phase-2 derived wires `w_2` | `two_stage_r1cs_row_split`, `macPoly_eq_term_sum`, `in_circuit_mac_check_one_gate`, `honest_stage2_derived_uniqueness`, `stage1_independent_of_coin_diff`, `two_stage_row_coin_diff` | [`TwoStageRandomizedR1CS.lean`](VerifiedMirage/TwoStageRandomizedR1CS.lean) |
| Replacing `O(N log N)` Waksman routing networks in universal circuits with `O(N)` coin-challenged multiset equality! | `transposed_pair_product_equal`, `grandProduct_fin3`, `perm_bijection_grand_product`, `waksman_vs_mirage_gate_saving`, `running_product_step_soundness` | [`FreePermutationCheck.lean`](VerifiedMirage/FreePermutationCheck.lean) |
| Linearly independent CRS separation preventing Phase-2 wires from retroactively altering Phase-1 commitments | `stage_commits_add`, `separated_trapdoor_qap_verify`, `missing_trapdoor_separation_mix_attack`, `mix_attack_on_shared_crs`, `distinct_trapdoor_blocks_shift`, `blinding_zero_knowledge_qap` | [`SeparatedQAPQuotient.lean`](VerifiedMirage/SeparatedQAPQuotient.lean) |
| Coin-prediction forgery attack if `w_1` depends on `r_V` and 2-challenge multiset routing soundness | `premature_coin_routing_forgery_counterexample`, `locked_stage1_catches_wire_id_mismatch`, `mirage_mac_two_coin_extract`, `mirage_nonunit_ring_obstruction` | [`MirageSoundnessExtractor.lean`](VerifiedMirage/MirageSoundnessExtractor.lean) |

Total machine-checked declarations audited: **21** (`0` `sorry`, `autoImplicit = false`, `relaxedAutoImplicit = false`, `-DwarningAsError=true`).

## Open Problems Encountered During Verification & Our Solutions

During Lean 4 mechanization, subtle specification obstacles and edge-case failure modes surfaced and were formally resolved:

1. **Catastrophic Routing Forgery If Stage-1 Wire Commitment Is Not Locked Before Sampling `r_V` ([`MirageSoundnessExtractor.lean`](VerifiedMirage/MirageSoundnessExtractor.lean), [`FreePermutationCheck.lean`](VerifiedMirage/FreePermutationCheck.lean))**:
   - **Open Problem During Verification**: Mirage eliminates `O(N log N)` Benes/Waksman routing gates by checking `∏ (γ · id_i + val_i - β) = ∏ (γ · id'_i + val'_i - β)` using verifier coins `(γ, β)` inside Stage 2. If a buggy SRS or Fiat–Shamir implementation lets Stage-1 wires `(id_i, val_i)` depend on `(γ, β)`, the prover can trivially equate unequal multisets by solving linear equations in `val_i`!
   - **Our Solution**: We formalize both this explicit adaptive-wire routing forgery counterexample and prove multiset soundness when Stage-1 wires are fixed prior to `(γ, β)`.
2. **Waksman `O(N log N)` vs. Mirage `O(N)` Gate Saving ([`FreePermutationCheck.lean`](VerifiedMirage/FreePermutationCheck.lean))**:
   - **Open Problem During Verification**: Quantifying exact concrete gate thresholds where randomized grand-product routing beats switching networks.
   - **Our Solution**: We prove strict gate-count dominance `2 * N < N * logN` for `logN ≥ 3`.

## Scope

This repository mechanizes two-stage `(w_1, r_V, w_2)` randomized R1CS, `O(N)` coin-based universal-circuit wire routing, separated quotient equations, and stage-locking soundness extractors of Mirage.

## Axiom Audit

[`VerifiedMirage/Audit/Axioms.lean`](VerifiedMirage/Audit/Axioms.lean) prints the transitive axioms of every public theorem and lemma in the library. Every declaration depends solely on a subset of Lean's standard foundational axioms (`[propext, Classical.choice, Quot.sound]`), with several algebraic identities requiring zero axioms (`[]`).

## Building

Install Lean via [elan](https://lean-lang.org/install/), then run:

```bash
lake exe cache get
lake build
lake env lean VerifiedMirage/Audit/Axioms.lean
```

## Citing This Formalization

If you reference or build upon this mechanized Lean 4 formalization in academic work, please cite both the original protocol paper and our formal verification artifact:

```bibtex
@misc{xu2026verified_mirage,
  author       = {Xu, Hao},
  title        = {{Verified Mirage}: A {Lean~4} Formalization of Verifier-Coin Randomized {R1CS}, Separated Coin-After-Witness Binding, and Universal Circuit Routing},
  year         = {2026},
  howpublished = {\url{https://github.com/Tongji708A/verified-mirage}},
  note         = {College of Electronic and Information Engineering, Tongji University. Lean~4.31.0 / Mathlib v4.31.0 reference formal verification artifact}
}
```

## Attribution, Disclaimer & License

- **Reference Formal Verification (Lean 4 Proof Scripts)**: Hao Xu (College of Electronic and Information Engineering, Tongji University), released under the [MIT License](LICENSE). The MIT License applies strictly to the independent Lean 4 proof scripts in this repository.
- **Original Protocol & Rights Disclaimer**: *Mirage: Succinct Arguments for Randomized Algorithms with Applications to Universal zk-SNARKs* by Ahmed Kosba, Dimitrios Papadopoulos, Charalampos Papamanthou, and Dawn Song (USENIX Security 2020, pp. 2129–2146). All rights (including intellectual property, specification, and any applicable patent rights) and academic credit in the underlying cryptographic scheme belong solely to the original authors and their respective rightsholders; this repository only establishes an independent reference formal verification for academic study.
