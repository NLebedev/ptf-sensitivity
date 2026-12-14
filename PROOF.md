# Proof of the coefficient \(5/\sqrt{2\pi}\)

All traces and counts below are divided by \(N=2^n\). In particular \(\|A\|_2^2=\operatorname{tr}(A^*A)/N\). The Lean proof keeps unnormalized sums until the last step.

## 1. The grading data

Write \(h(x)=\prod_i x_i\operatorname{sign}(p(x))\), let \(H\) be diagonal multiplication by \(h\), and let \(Z_i\) multiply by \(x_i\). An edge is sensitive for the threshold exactly when \(h\) agrees at the two ends.

Reduce the polynomial to its multilinear representative on signs. Add a sufficiently small positive constant to remove zeros while preserving the threshold. This uses the finite cube and the convention at zero. Filter the space of functions on the cube by \(\sqrt{|p|}\) times the multilinear polynomials of degree at most \(j\). Let \(P_j\) project onto the orthogonal difference between successive filtered spaces and put \(W=\sum jP_j\).

There are three facts about this grading, supplied by the established weighted-grading construction.

* \(\operatorname{rank}P_j=\binom nj\), as multiplication by the now positive weight is invertible.
* \(P_sZ_iP_t=0\) if \(|s-t|>1\), by the degree increase under multiplication by one variable and self-adjointness.
* \(P_sHP_t=0\) if \(s+t<n-d\). The weighted inner product becomes the complete parity coefficient of a polynomial of degree at most \(s+t+d<n\).

The imported lemmas are named weightedProjectionMatrix_trace_re, weightedProjectionMatrix_tridiagonal and weightedProjectionMatrix_block_eq_zero_of_polynomial_degree. The application is in GradingGap.polynomial_nonzero. Subsequent steps need just these data and \(Z_i H=H Z_i\).

## 2. Two integer cutoffs

Put \(l=\lfloor (n-d)_+/2\rfloor\), \(r=\lceil (n-d)_+/2\rceil\),
\[
 T_k=(k-W)_+,\qquad Y=\tfrac12(T_l+T_r)=((n-d)/2-W)_+,\qquad K=Y-HYH.
\]
The equality follows because the grades are integers. It remains true when \(d>n\). Then both cutoffs vanish. The forbidden blocks give \(YHY=0\). Consequently \(K\) vanishes on pairs of equal \(h\) and
\[
 \|K\|_2^2=2\|Y\|_2^2.
\]
These are same_sign_zero, negative_zero and skew_energy.

Fix a coordinate \(Z=Z_i\) and let \(X_k=T_k-ZT_kZ\). With \(Q_k=\sum_{j\le k}P_j\), tridiagonality gives
\[
 [T_k,Z]=-Q_k[W,Z]Q_k.
\]
The grading identity \([W,Z]^*[W,Z]=I-(\sum P_j Z P_j)^2\) makes this a contraction. Hence \(X_k=[T_k,Z]Z\) is a Hermitian contraction. The relevant lemmas are grade_bracket_square, stair_bracket and stair_contract.

The crucial orthogonality is
\[
 T_lHT_r=T_lHZT_r=0,\qquad X_l H X_r=0.
\]
Indeed the highest possible sum of the two supported grades, including the one shift by \(Z\), is \((l-1)+(r-1)+1<n-d\) whenever both supports are nonempty. Expand \(X_l H X_r\) and commute \(Z\) past \(H\). The same argument works with the cutoffs interchanged.

The difference \(D_i=K-ZKZ\) is the average of \(X_l-HX_rH\) and \(X_r-HX_lH\). In each of these two terms the Hermitian contractions have orthogonal ranges. Thus \(D_i\) is contractive, and convexity gives
\[
 \|D_i\|_2^2\le \|X_l\|_2^2+\|X_r\|_2^2.
\]
Lean proves exactly the needed column estimate \(\|D_i e_x\|\le1\) in difference_col and the trace estimate in difference_energy. The mixed-cutoff argument covers both parities of \(n-d\).

## 3. Alternating projection and distance mass

Set \(b_k(j)=(k-j)_+\bmod 2\). The commutator \([T_k,Z]\) can have nonzero blocks only between opposite colors. A skew-Hermitian contraction between the two colors has squared Hilbert–Schmidt norm at most twice the dimension of the color-one space before normalization. For \(B\sim\operatorname{Bin}(n,1/2)\) this yields
\[
 \|X_k\|_2^2\le 2\mathbb E b_k(B).
\]

For the scalar function \(t_j=(k-j)_+\), one has
\(t_j-b_k(j)=t_{j+1}+b_k(j+1)\).
Multiply by \((n-j)\binom nj=(j+1)\binom n{j+1}\) and sum. This gives
\[
 n\mathbb E b_k(B)=\mathbb E[(n-2B)(k-B)_+].
\]
See stripe_budget, stair_energy and stripe_identity. Put \(U=n/2-B\) and \(y=(U-d/2)_+\). The distance-weighted mass is
\[
 J=\frac1N\sum_{x,z}\rho(x,z)|K_{xz}|^2
   =\tfrac14\sum_i\|D_i\|_2^2\le 2\mathbb E[Uy].
\]
Here \(\rho\) is Hamming distance. This is travel_budget.

## 4. The edge comparison

A column estimate gives
\(\sum_{z:z_i\ne x_i}|K_{xz}|^2\le1/4\).
Sum this only over slots \((x,i)\) for which \(h(x)\ne h(x^i)\). Their normalized count is \(n-\operatorname{AS}\).

For a pair \(x,z\) of opposite signs at distance \(s\), across its two orientations the total number of contributing slots is at least \(3-s\). At distance one both orientations contribute. At distance two each of the two paths of length two has at least one crossing, which is Giraudin's square argument. At larger distance nonnegativity suffices. Using \(|K_{xz}|=|K_{zx}|\) and the equal-sign vanishing gives
\[
 n-\operatorname{AS}\ge 6\|K\|_2^2-2J.
\]
See two_crossings, crossing_bound and spatial_bound.

## 5. The finite bound

Since \(8\mathbb E U_+^2=n\), the result so far is
\[
 \operatorname{AS}
 \le n-12\mathbb E y^2+4\mathbb E[Uy]
 =4\mathbb E[(U_+-y)(2U_++3y)].
\]
On \(U>0\) one has \(0\le U-y\le d/2\), and \(2U+3y\le5U\). In odd dimension, \(U-y\ge1/2\) there and the last upper bound improves to \(5U-3/2\). By symmetry,
\[
 \operatorname{AS}\le d\left(5\mathbb E|U|-\tfrac32\,\mathbf1_{n\text{ odd}}\right).
\]
See scalar_charge, averaged_charge and polynomial_finite. Wallis's estimate bounds \(\mathbb E|U|\) by \(\sqrt n/\sqrt{2\pi}\) in even dimension and by \((\sqrt n+1/2)/\sqrt{2\pi}\) in odd dimension. The odd-dimensional saving absorbs this correction. The final lemmas are wallis_refund and polynomial_five.


## 6. Encoding the coefficient

The declaration `GradingGap.pi_for_five` proves the strict lower bound $25D^2/(2N^2)<\pi$ using the certificate generated by [rounding.py](rounding.py). Positivity and squaring give `GradingGap.rational_bound`, hence the exact `Race.bound` in [Submission.lean](Submission.lean). The [paper](paper/threshold.pdf) gives a separate comparison with the central symmetric example. The code checks the uniform result and uses its own binomial evaluation.
