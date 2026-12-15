# Claims Ledger — `Step3Baer`

- **Author:** Alexander Stephen Donahue (`ORCID: 0009-0006-8168-9648`), Independent Researcher, Spokane, Washington, USA
- **Status:** Preprint (not peer reviewed). Erdős Problem #142 remains **OPEN**.
- **Scope:** Anomalies #15 and #16 (High-Strangeness Frontier of Erdős Problem #142)

| ID | Claim | Verification Source | Status |
|---|---|---|---|
| C1 | Exact group axioms, nilpotency class 3, and exponent m (gcd(m,6)=1) for G(m) | Lean 4.35.0 kernel (`Step3Baer.mul_assoc`, `nilpotency_class_gt_2`, `nilpotency_class_le_3`, `gpow_exp`) | Kernel-proved (zero Classical.choice) |
| C2 | Unique square roots and exact 128*(q.a - p.a) = 1 (mod m) for all odd m >= 3 | Lean 4.35.0 kernel (`Step3Baer.sqRoot_sq`, `sq_inj`, `exact_128_obstruction`) | Kernel-proved (zero Classical.choice) |
| C3 | Universal class-2 identity (q u^-1 q)^2 = q^2 u^-2 q^2 and impossibility of any right-3-AP bijection G(m) -> H (class <= 2) | Lean 4.35.0 kernel (`Step3Baer.class2_mid_sq_law`, `no_right3AP_bijection_to_class2`, `step3_baer_sharp_boundary`) | Kernel-proved (zero Classical.choice) |
| C4 | UT_4(F_2) group axioms, class 3, order spectrum {1:1, 2:27, 4:36}, alpha_3 >= 20, alpha_4 >= 34 | Lean 4.35.0 kernel (`Step3Baer.UT4F2.*`) | Kernel-proved (zero Classical.choice) |
| C5 | Exact upper bounds alpha_3(UT_4(F_2)) <= 20, alpha_4(UT_4(F_2)) <= 34, and G(5) 3-point closure = 125 | Independent Python + CaDiCaL SAT/UNSAT + drat-trim s VERIFIED pure-RUP oracle (`scripts/verify_ut4f2_oracle.py`) | Computationally certified (external to Lean kernel) |
