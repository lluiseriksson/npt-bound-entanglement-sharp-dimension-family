# Exact Dimension Threshold, All-$d \ge 8$ Rational Witness Family, and Sharp Negativity Bounds for Walled-Brauer NPT Bound Entanglement

**Author:** Lluis Eriksson (with AI assistance: Google Antigravity)  
**Target Reference:** Islam Faisal, *Bound Entanglement with Negative Partial Transpose Exists* (`arXiv:2611.34921v1`, Nov 25, 2026)  
**Verification Protocol:** `NPT-WALLED-BRAUER-1.0`  
**Licenses:** MIT (code, Lean 4 formalization, exact certificates) / CC-BY-4.0 (manuscript & figures)

## Key Contributions

1. **Exact $\mathbb{Z}[d]$ Isotypic Reduction & Sharp $d=8$ Records (Theorem 1):** Collapses the $d^4 \times d^4$ walled-Brauer operator inequalities into **9 fixed-size blocks of size $\le 6\times 6$** over $\mathbb{Z}[d]$ (zero square roots) and $6$ disjoint $4$-term kernel equations; independently certifies Faisal's $d=8$ witness ($23/3$) in exact zero-float $LDL^T$; and constructs sharper exact rational $d=8$ witnesses lowering $A/B$ from $23/3 \approx 7.6667$ to **$4717/625 = 7.5472$** ($+35.84\%$ larger NPT margin) and **$7559/1000 = 7.5590$** ($+32.30\%$ larger NPT margin).
2. **Unconditional Sharp Dimension Threshold $d_{\min} = 8$ (Theorem 2):** Proves via $U(d)$ Haar twirling that restricting $Q$ to the 17-dim Hermitian walled-Brauer algebra is lossless, and certifies via **19 exact zero-float rational McCormick dual SDP certificates** (`d = 3, 4, 5, 6, 7`; minimum $d=7$ dual LB $= 7.017037 > 7$) that no $U(d)$-covariant local CP pair and no $d^4\times d^4$ Hermitian $Q$ can certify an NPT Werner state for $d \le 7$.
3. **Universal All-$d \ge 8$ Rational Family & $\Theta(\sqrt{d})$ Depth (Theorem 3):** Proves simultaneously for **every integer $d \ge 8$** that $\rho_d = ((5d+7)I - 6\,\mathrm{SWAP})/(d(5d^2+7d-6))$ is NPT bound entangled via a single closed-form degree-2 witness ($60 c_{j,\pi} \in \mathbb{Z}$) whose **102/102 Bareiss Sylvester minors** all have strictly positive coefficients in $t = d - 8 \ge 0$; further certifies sublinear $O(\sqrt{d})$ witnesses up to $d=100$ ($A/B = 24.65$, $4.057\times$ past PPT).

## Reproducing All Verification Artifacts

```bash
# 1. Constructive Lean 4.35.0 formalization (18 theorems, 0 sorry, 0 Classical.choice, 0 warnings)
cd lean && lake build

# 2. AST-audited zero-float exact rational verifier (16/16 SHA-256 certificates)
cd .. && python verification/verify_paper102.py

# 3. Full adversarial test suite (56/56 tests, 32 forgery mutations)
pytest -q tests/test_verify_paper102.py
```
