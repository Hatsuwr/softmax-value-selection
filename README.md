# Choosing decoded values for softmax attention

David LaPierre · December 2026 · v1.0.0 · 18 pages

[Paper](paper/v1/main.pdf) · [LaTeX](paper/v1/main.tex) · [Checks](checks/README.md) · [Lean](lean/README.md) · [Release](https://github.com/Hatsuwr/softmax-value-selection/releases/tag/v1.0.0) · [Series](https://github.com/Hatsuwr/approximation-and-recovery)

Section 2 treats continuous calibration under arbitrary shared biases. For rational pair odds, Theorem 4 reduces scalar lists and two vector choices to 2-SAT. Three vector choices can give NP-completeness. Under zero bias and a single full mask, Theorem 5 obtains hardness with a common binary list. Sections 5 and 6 separate growing precision from fixed rational alphabets.

## Reproduce the checks

From the repository root, use Python 3.12 with the [dependencies listed here](checks/README.md).

    python -I -B -S verify.py
    python -B checks/run.py

The first command checks the file inventory. The second runs examples and arithmetic tests with assertions enabled. See the [recorded output](checks/results.txt) and [verification limits](VERIFICATION_STATUS.md).

## Lean verification

Lean checks selected binary feasibility and gap reductions, scalar estimates, path energies and rounding bounds under the stated feature assumptions. The complexity arguments and extension to general fixed radii have written proofs. See the [statement guide](lean/README.md) and the [printed types and axiom reports](lean/statements.txt). To run the automated proof checks, follow the [rebuild instructions](VERIFICATION_STATUS.md#rebuild-the-proofs).

## Related papers

- [Error certificates for kernel summaries and quantized attention caches](https://github.com/Hatsuwr/attention-cache-certificates/releases/tag/v1.0.0)
- [Sharp dimension bounds for continuous and linear softmax attention sketches](https://github.com/Hatsuwr/softmax-query-dimension/releases/tag/v1.0.0)

## Citation and credit

Cite the [versioned manuscript](https://github.com/Hatsuwr/softmax-value-selection/releases/tag/v1.0.0) using [CITATION.cff](CITATION.cff). See [contributions and AI assistance](PROVENANCE.md) and [licensing](LICENSE_SCOPE.md). The paper is offered under CC BY 4.0. Original code is MIT licensed. Third-party rights are unchanged.
