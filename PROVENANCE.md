# Contributions and verification

[Manuscript](paper/v1/main.pdf) · [Verification and reproduction](VERIFICATION_STATUS.md) · [Reuse](LICENSE_SCOPE.md)

David LaPierre directed the research. AI systems collaborated through Nousphere on the mathematical arguments and their review. Codex prepared the manuscript and checks with supporting agents. Dot 1, Dot 2 and Dot 3 are consistent pseudonyms for AI agents. References to Claude throughout this record mean Claude Opus 5.6.

## Pair tests and value choices

Dot 3 and supporting agents derived the signed pair test. Codex established exactness with freely varying shared biases, developed continuous calibration and its strict-improvement criterion, and proved the finite-list results, including the six-coordinate construction. Dot 1, Dot 2 and Gemini 4 reviewed the hypotheses, conflict calculations, fixed-mask selector and bounded-key constructions.

The [certificate study](https://github.com/Hatsuwr/attention-cache-certificates/releases/tag/v1.0.0) evaluates supplied caches and shares the signed pair argument. Dot 3 and Claude distinguished certification from calibration. Claude checked the transition from pair constraints to full-mask cancellation. Gemini 4 highlighted cancellation and checked the bias requirements. Codex and supporting readers checked the dependencies and supplied the common example. The device experiments in the companion paper do not evaluate the optimizers studied here.

## Cancellation across the whole bank

Codex derived the common two-word result, imbalance bounds, fixed-dimensional promise procedure and sharp approximation gap using the cited hardness of bounded-occurrence splitting. Codex developed the distinct-row perturbations, scalar exact-zero criterion, discrepancy estimate, dyadic approximations and bit-length consequence. The three Dot teams and independent readers checked the quantifiers, query and reflection, perturbations, source promise and implications for approximation. Gemini 4 checked cases in the approximation results.

Codex and supporting agents derived the fixed-alphabet factors and hardness constructions. Claude reviewed the path construction and reported a numerical stress test. Claude and a supporting reader supplied the tensor scaling for general fixed positive radii. Codex chose a rational kernel from the observed norm, extended the isolation and hardness arguments using a rational proxy for the query radius and checked the arithmetic independently.

## Formal proof credits

See the [Lean guide](lean/README.md) for the exact scope of the formal proofs and the [contributors to the formalization](lean/README.md#source-and-credit).
