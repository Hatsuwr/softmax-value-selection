# Binary feasibility and scalar approximation

## Theorem 5 · Exact binary feasibility

Import `P15X.Certificate` and `P15X.Partition`. Their common dependency `P15X.Softmax` defines the full-mask softmax on the individual rows. The same key matrix is used for the original and decoded values. Each row has a choice between (1,0) and (0,1), including repeated rows. The original output has equal coordinates.

Let I index items and D index key coordinates. Both types are finite and D is nonempty. The matrix X has real, nonnegative entries. Every row sum and every column sum is at most one half. The query set is the Euclidean ball centered at zero with any positive radius R. A single assignment of decoded vectors must achieve absolute error at most 7/20 on both coordinates throughout this ball.

| Declaration | What Lean checks |
| --- | --- |
| `P15X.row_count` and `P15X.key_squared` | For n items and d key coordinates, the bank has 20d + 2n rows and every squared key norm is at most 1/4. |
| `P15X.row_feasible_iff` | Such an assignment exists exactly when some signs on the item rows have zero weighted sum in every column of X. |
| `P15X.rational_iff` | For rational X the equivalent condition uses one Boolean per item and only finite sums and equality over the rationals. |
| `P15X.scalarKeys_rat`, `P15X.scalarKeys_bounded` and `P15X.partition_iff` | Dividing each integer in a nonempty finite family of positive natural numbers by twice their sum gives valid rational scalar keys. Full-mask feasibility is equivalent to the existence of a subset whose sum equals that of its complement. |

The proof computes the denominator, the original numerator and the signed sum from the individual rows. `P15X.fits_iff` reduces both absolute error tests to one inequality. `P15X.balance_of_axis` uses the local derivative at zero on each coordinate axis to force the balance of the item signs. `P15X.witness_fits` proves sufficiency for every real query by Jensen’s inequality, assigning any leftover weight to zero.

The one-coordinate reduction concerns exact feasibility. Its proof alone gives no inverse-polynomial hardness gap at fixed dimension. The separate estimate below relates the gap to the numerical imbalance. The running time, input encoding and complexity of the source problem are outside this proof.

## Separation with a common binary list

Import `P15G.Reduction`. Its final statements use the individual rows and softmax outputs in `P15X.Softmax`. There is one full mask, zero bias, a common key matrix for original and decoded outputs, and a choice between (1,0) and (0,1) on each row.

For finite types of variables and clauses, let d be their combined cardinality. Require d positive and three distinct variables per clause. A literal specifies the Boolean value of its variable that makes the literal true. Put α = 1/(12d) and let N be the number of tokens.

| Declaration | What Lean checks |
| --- | --- |
| `P15G.Clauses.sat_iff_sol` | A satisfying Boolean assignment exists exactly when the signed incidence equations have a solution. Each clause gets two private signs and all clauses share one reference sign. |
| `P15G.incidence_bounded` | Scaling the incidence matrix by α gives nonnegative entries with both row and column sums at most one half, using the six-term bound per equation. |
| `P15G.Clauses.length_eq`, `keys_bounded`, `key_denominator`, `value_denominator` | N = 24d + 2. Each row has squared key norm at most 1/4. Key coordinates and original values have common denominators 12d and 20 respectively. |
| `P15G.Clauses.yes` | If the clauses are satisfiable, one choice of words achieves absolute error at most 7/20 in both coordinates for every real query. |
| `P15G.Clauses.no` | If they are unsatisfiable, for every choice of words there is a query of squared Euclidean norm at most one with at least one absolute coordinate error strictly greater than 7/20 + α²/(256N). |

The proof first establishes `P15G.axis_witness` for a column whose signed imbalance is at least α. The two candidate queries are zero and the positive coordinate vector scaled by α/32. The bound `P15G.score_rem` applies the real exponential remainder estimate to the finite signed sum. The integrality arguments in `P15G.Integral` and the separation inequality in `P15G.Bounds` yield `P15G.full_mask_gap` for every infeasible balance problem with entries in {0, α} satisfying the stated sum bounds and 0 < α ≤ 1/2.

The formal statements cover the mathematical reduction and its gap. The complexity classification in the paper also uses the source problem's hardness, a model of binary encoding and polynomial-time bounds on construction and certificate verification. Those complexity-theoretic steps remain written arguments.

## Imperfect balance at positive radius

The bounds in Section 4.1 concern the common-list bank from Theorem 5. For nonempty item and coordinate sets the input X has nonnegative entries and row and column sums at most 1/2. Take a positive query radius Q. Write Δ for the smallest Euclidean norm of a signed sum of the rows and N for the number of tokens.

[Extrema](P15Q/Extrema.lean) proves attainment of the signing minimum, the inner maximum over the closed ball and the outer minimum over the allowed row assignments. [Quantitative](P15Q/Quantitative.lean) proves `P15Q.quantitative`. The optimum error above 7/20 is at least Δ min(Δ,Q)/(128N) and at most min(QΔ,5Δ²/2)/N.

- [Lower bound](P15L/Lower.lean) chooses a query after seeing an arbitrary assignment. [Direction](P15L/Direction.lean), [Energy](P15L/Energy.lean), [Remainder](P15L/Remainder.lean) and [Witness](P15L/Witness.lean) justify the signed gradient choice and the exponential estimates.
- [Upper bound](P15U/Upper.lean) chooses one assignment before the query. [Error](P15U/Error.lean) and [Estimates](P15U/Estimates.lean) give the coordinate error formula and its linear and quadratic bounds.

## Rounded sum test

[Rounding](P15U/Rounding.lean) proves that every minimizing signing for the rounded sum passes the original-matrix test when exact balance exists. Every passing signing yields an assignment with error at most 7/20 + η/2 on the whole ball. [Promise](P15Q/Promise.lean) proves existence of a minimizer and `P15Q.promise_test`. For η > 0, if the optimum is at most 7/20 or at least 7/20 + η, testing any rounded minimizer on X decides which case holds. There is no decision guarantee in between. The enumeration of reachable sums, its implementation and the bit and time bounds are written arguments.

## From four-set splitting to the sharp gap scale

In the full-mask binary family of Theorem 5, let d be the positive number of four-element sets and Q the positive real query radius. The source promise distinguishes a simultaneous two-two split from systems in which every split leaves at least a fraction ε of sets unsplit. See Manurangsi and Suksompong, Lemma 5.5, as cited in the paper. Occurrence bound B is at least four.

- [Incidence](P15H/Incidence.lean) restricts items to the union of the sets, divides the incidence entries by 2B and proves both sum bounds and the bank-size estimate N ≤ 28d.
- [Splitting](P15H/Splitting.lean) translates between signs and subsets of the ambient type. Each unsplit set contributes at least 1/B² to squared discrepancy. The argument applies to the attaining signs and gives the lower bound εd/B² for the minimum squared imbalance.
- [Transfer](P15H/Transfer.lean) proves exact error 7/20 in the yes case and excess at least ε min(1, Q/√d)/(3584 B²) in the no case. It proves the general upper bound min(Q/(40√d), 1/32) for the excess error in this bank family. The declarations are `P15H.yes_error`, `P15H.no_error` and `P15H.upper_scale`.

The external hardness theorem, the rational encoding and the complexity interpretation are part of the written argument. The guarantee concerns the constructed bank and makes no assertion about the measured workloads.

## A single binary coordinate

The scalar construction uses unchanged keys, original values 1/2 and choices 0 and 1 on every row. The key dimension d is positive. Entries of X are nonnegative with row and column sums at most 1/2. The scale λ lies in (0,1/2].

[First](P15S/First.lean) proves `P15S.first_order` for Proposition 6. Fix the item signs before minimizing over completions. The optimum over the radius R ball differs from λ times the signed discrepancy functional by at most (5/16) λ² min(1,R/√d). This includes zero radius. The lower bound applies to every completion, and the upper bound constructs one completion for all queries.

[Splitting](P15S/Splitting.lean) applies the estimates to four-element sets. The declarations `P15S.splitting_yes`, `P15S.splitting_no` and `P15S.assignment_test` cover the unperturbed bank and an assignment witness before halving and perturbing keys. The zero-error criterion, the strict margins for distinct rows, dyadic perturbations, input length and complexity conclusions in Theorem 7 rely on the written proof and the cited external hardness result.

## Theorem 8 · Fixed input alphabets

- [Greedy](P15F/Greedy.lean) defines the decisions by comparing squared increments. Integral groups round down. In a real inner product space, `P15F.greedy_variance` controls the accumulated squared norm by the sum of rounding variances. `P15F.greedy_energy` gives b/3 for key features of squared norm at most 4/3. `P15F.greedy_query` gives 2√(eb/3)/N for a query feature of squared norm at most e and denominator at least N/2.
- [Charge](P15F/Charge.lean) charges each missed set to the incident private squared errors and one quarter of its squared set residual. [Four](P15F/Four.lean) proves the zero test, gradient identity, completeness and energy bound for original 3/4. The decoder uses the first bit even on invalid blocks.
- [Scores](P15F/Scores.lean), [Taylor](P15F/Taylor.lean) and [Witness](P15F/Witness.lean) control the exponential sums, remainder and reinforcing query. In [Gap](P15F/Gap.lean), `P15F.yes_bound`, `P15F.assignment_bound` and `P15F.no_bound` prove the bounds on the unit ball and existence of unit witnesses. With c² ≤ ε/B, 0 < c ≤ 1 and 0 < 192Bh < c, `P15F.small_scale` gives the scale conditions, `P15F.separation` compares the thresholds at factor √N, and `P15F.decode` converts a good assignment to a signing missing fewer than εd sets. Here ε denotes the manuscript's δ.
- [Paths](P15F/Paths.lean) proves the zero and conditional energy bounds for the path residuals at each common rational original. For the paper's a/k, use parameters a−1 and k−a−1. Identification with the path matrix, its operator norm and the exponential transfer for these larger blocks use written arguments.

The extension to arbitrary fixed radii, tensor realization, rational cost, coefficient isolation, distinct keys, input precision, external promise hardness and complexity consequences are outside these proofs. The pair tests, continuous calibration and finite-list results in Sections 2 and 3 use written proofs.

## Reproduction

The project contains 55 Lean files including the entry file and supporting modules. [The entry file](Paper15Check.lean) prints the types and axiom reports for 264 named declarations. These include intermediate lemmas. Several declarations can contribute to one manuscript theorem.

The [toolchain](lean-toolchain) pins Lean 4.37.1 (`6be762c4573d467cf3159beda61a8e74cc269a36`). The [manifest](lake-manifest.json) pins Mathlib at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` and records all other dependency revisions. Run the commands from this directory with Lean and Lake available.

    lake exe cache get Paper15Check.lean
    lake build
    lake env lean -s65536 Paper15Check.lean

Compare the final output with [statements.txt](statements.txt), which lists the types followed by their axiom reports. [AXIOMS.txt](AXIOMS.txt) gives a shorter, dependency-only view. The listed declarations depend only on `propext`, `Classical.choice` and `Quot.sound`, or a subset. [SHA256SUMS.txt](SHA256SUMS.txt) lists the distributed files in this directory except the inventory itself.

For a separate kernel replay after the build, use the following command. The prefixes cover the project libraries and the entry module.

    lake env leanchecker -v P15F P15G P15H P15L P15Q P15S P15U P15X Paper15Check

## Source and credit

Codex and supporting Codex agents formalized balance and the two reductions, the error estimates for arbitrary imbalance, the extrema and the promise test. Gemini 4 checked the reductions and gap. Dot 1 and readers checked the uniform upper bound and rounding. Dot 2 and readers checked attainment, the quantifier order and the promise theorem. Dot 3 and a separate reader checked the lower estimate, including zero and tie cases. A supporting Codex agent formalized the four-set transfer and matching upper bound. Dot 3 and a reader checked that transfer. Gemini 4 and a reader checked the imbalance bounds and promise decision. Codex formalized the scalar bounds. Dots 1, 2 and 3 with independent readers reviewed the scalar estimates and perturbation arguments.

A supporting Codex agent formalized the fixed-alphabet arguments listed above. Dot 1 and independent readers reviewed the discrete statements and reduction.

Original Lean code and configuration use the [MIT license](LICENSE-MIT). Dependencies retain their respective licenses.
