# Checks for Choosing decoded values for softmax attention

Run in this folder with Python 3.12 and NumPy 2.2.6. Use an environment in which the packages are visible to isolated Python. Each script can also be run separately. Keep assertions enabled.

    python -B run.py
    python -I -B fixed-keys.py

The first command runs the full local suite in a temporary copy and prints the results. The second runs the focused check described next. [Recorded output](results.txt) gives a reference run. Floating-point diagnostics, numerical search counts and formatting can vary by platform.

The fixed-key check tests 28,742 rational distances and the sign and clause conditions. It verifies the selector gaps and the arithmetic margins on the stated families. The repeated-row test bounds both logarithm remainders and checks the odd and even splits through mask size 128. These checks illustrate the reductions. The paper proves the reductions for general input sizes.

For Theorem 4 the scalar staircase sweep is compared with all 7,840 signed grid cells. Exact calculations check 20 shift cases, all five coefficient rows and the 72 possible pairs of shifted coordinates and incidence bits. The code checks constants and local constraints. The proof supplies the reduction and the simultaneous Euclidean realization.

The strict-improvement check tests 1,925 banks by exact arithmetic. For every improving bank it verifies a concrete common perturbation on the entire mass interval. Conflicts are checked at the two critical masses. The three-row example has separate error 1/5 and joint error 1/4.

The calibration program tests the two cone inequalities and rational tangent construction for rational odds, including zero tilt. These scripts use the standard library.

A passing run checks the stated examples. The general results rely on the arguments in the paper.

## Binary feasibility

Theorem 5 has a separate check for the restricted common two-word model. It enumerates signed sums and tests the Boolean reduction on every subfamily of the eight signed clauses on three variables. Rational comparisons check the separation constants. The individual softmax query evaluations are numerical illustrations. The one-dimensional proof concerns exact tolerance.

    python -I -B bounded-binary.py

## Additional checks

[imbalance.py](imbalance.py)

Tests both quantitative estimates, the adverse query and the rounded sum table on small matrices. This script uses synthetic data and runs entirely on the CPU.

[splitting-gap.py](splitting-gap.py)

Checks four-element constraints and exact discrepancy scaling on small examples. Lean proves the transfer for all admissible instances. The source of NP-hardness is the prior theorem cited in the paper.

## [scalar-rounding.py](scalar-rounding.py)

The first tests perturb the two-coordinate construction at several radii. For Proposition 6 the script evaluates the softmax row by row at trial queries and their reflections. The upper witness uses matched signs. The lower witness permits arbitrary completions. These floating-point tests use specific assignments. The last test uses exact fractions for the distinct dyadic keys, scalar values and separation margins of Theorem 7. No complexity conclusion follows from enumerating these examples.

## [fixed-alphabets.py](fixed-alphabets.py)

Enumerate the four-row choices and two small incidence examples, test the private path constraints for rational originals, and compare the rounding increments with exact rational kernel computations. These finite checks do not decide the external splitting promise.

## Rounding and visibility

[tensor.py](tensor.py) checks rational rounding on 2,501 inputs and the rescaled hardness thresholds in 81 cases. [visibility.py](visibility.py) compares the full, prefix and all-subset error formulas with every binary assignment on 780 small banks.
