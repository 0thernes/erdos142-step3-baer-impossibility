# Step-3 Baer Impossibility and UT_4(F_2) Exact Caps

**Author:** Alexander Stephen Donahue (`0_0@0thernes.art`) — Independent Researcher, Spokane, Washington, USA  
**ORCID:** [0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648) · **Repository:** [https://github.com/0thernes/erdos142-step3-baer-impossibility](https://github.com/0thernes/erdos142-step3-baer-impossibility)  
**Status:** Preprint (not peer reviewed). Erdős Problem #142 remains **OPEN**.  
**Toolchain:** Standalone, zero-Mathlib **Lean 4.35.0** (`leanprover/lean4:v4.35.0`).  
**Scope:** Anomalies #15 and #16 (High-Strangeness Frontier of Erdős Problem #142).

---

## 5-Second Axiom & Verification Audit

Run:
```bash
lake build && lake env lean -DwarningAsError=true Step3Baer/VerifyAxioms.lean && lake env lean -DwarningAsError=true lean/Solution.lean && lake env leanchecker --fresh Step3Baer
```

Verbatim `#print axioms` output (`Step3Baer/VerifyAxioms.lean`):
```text
'Step3Baer.mul_assoc' depends on axioms: [propext, Quot.sound]
'Step3Baer.nilpotency_class_le_3' depends on axioms: [propext, Quot.sound]
'Step3Baer.nilpotency_class_gt_2' depends on axioms: [propext, Quot.sound]
'Step3Baer.gpow_exp' depends on axioms: [propext, Quot.sound]
'Step3Baer.sqRoot_sq' depends on axioms: [propext, Quot.sound]
'Step3Baer.sq_inj' depends on axioms: [propext, Quot.sound]
'Step3Baer.isRight3AP_iff_mid' depends on axioms: [propext, Quot.sound]
'Step3Baer.exact_128_obstruction' depends on axioms: [propext, Quot.sound]
'Step3Baer.mid_not_left_self_distrib' depends on axioms: [propext, Quot.sound]
'Step3Baer.class2_mid_sq_law' does not depend on any axioms
'Step3Baer.class2_left_self_distrib' depends on axioms: [propext]
'Step3Baer.no_right3AP_bijection_to_class2' depends on axioms: [propext, Quot.sound]
'Step3Baer.no_right3AP_bijection_to_abelian' depends on axioms: [propext, Quot.sound]
'Step3Baer.step3_baer_sharp_boundary' depends on axioms: [propext, Quot.sound]
'Step3Baer.nonvacuity_p5' depends on axioms: [propext, Quot.sound]
'Step3Baer.nonvacuity_p7' depends on axioms: [propext, Quot.sound]
'Step3Baer.no_right3AP_bijection_Gm_to_Z4' depends on axioms: [propext, Quot.sound]
'Step3Baer.abelianZ4_left_self_distrib' depends on axioms: [propext, Quot.sound]
'Step3Baer.UT4F2.mul_assoc' depends on axioms: [propext, Quot.sound]
'Step3Baer.UT4F2.nilpotency_class_gt_2' depends on axioms: [propext]
'Step3Baer.UT4F2.nilpotency_class_le_3' does not depend on any axioms
'Step3Baer.UT4F2.ut4_order_spectrum' depends on axioms: [propext]
'Step3Baer.UT4F2.ut4_alpha3_ge_20' depends on axioms: [propext]
'Step3Baer.UT4F2.ut4_alpha4_ge_34' depends on axioms: [propext]
```

See `VERIFICATION_RECEIPT.txt` for verbatim multi-kernel (`lean`, `leanchecker --fresh`, `nanoda_bin` Rust kernel, and live negative tamper test) logs.

---

## Package Contents

- **Lean 4.35.0 Library:** `Step3Baer.lean` and `Step3Baer/*.lean` (zero `sorry`, zero `native_decide`, zero custom axioms)
- **Palomar v0.4 Targets:** `lean/Challenge.lean`, `lean/Solution.lean`, `formalization.yaml`, `comparator.json`, `STATEMENT_FIDELITY.md`
- **White Paper:** `paper/main.tex` · Frozen PDF: `dist/Donahue_2026_step3_baer_impossibility.pdf` · arXiv Tarball: `dist/arxiv_submission.tar.gz`
- **Build Standard v1.2.0 Metadata:** `CLAIMS.md`, `LIMITATIONS.md`, `REPLICATION.md`, `CITATION.cff`, `LICENSE` (Apache-2.0), `LICENSE-DOCS` (CC-BY-4.0), `VERSION`, `CHANGELOG.md`, `CHECKSUMS.sha256`

## Licensing
- Lean 4 code and scripts: **Apache-2.0** (`LICENSE`), Copyright 2026 Alexander Stephen Donahue.
- Papers and documentation: **CC-BY-4.0** (`LICENSE-DOCS`), Copyright 2026 Alexander Stephen Donahue.
