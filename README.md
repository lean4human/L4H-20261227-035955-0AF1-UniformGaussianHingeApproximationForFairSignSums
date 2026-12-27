# Uniform Gaussian approximation for hinges of fair sign sums

## Original statement

For \(n\ge1\), let \(W=n^{-1/2}\sum_{j=1}^n\xi_j\), where the \(\xi_j\) are independent signs taking \(-1\) and \(1\) with equal probabilities. Let \(g\) be standard normal and \(x_+=\max(x,0)\). There exists an absolute constant \(C>0\) such that for every \(n\ge1\) and every \(b\in\mathbb R\), \(\lvert\mathbb E (W-b)_+-\mathbb E (g-b)_+\rvert\le C/n\).

## Source or original work

A. M. Silva states and proves the uniform hinge estimate in Appendix A, Lemma 1. The proof uses the standard normal Stein equation, with the Stein solution credited in the source to Chen, Goldstein and Shao.

## Definitions and assumptions

The signs within the sum are independent and fair. The normal law has mean zero and variance one. The sample size is a positive integer and the threshold is an arbitrary real number.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Appendix A. Rate for independent spin banks

https://arxiv.org/pdf/2612.41042v1

Paper 6b306a561b01c77386ce034d / 9 / appendix-a-rate

SHA-256: 0c7164f58e350175246b81c53e827ea33c42235d04c1dac3e133b43ec326a20c

Appendix A, p. 10, Lemma 1, uniform hinge estimate

Lemma 1. Let \(W=n^{-1/2}\sum_{j=1}^n\xi_j\), where the \(\xi_j\) are independent fair signs, and let \(g\) be standard normal. There is an absolute constant \(C\) such that \[ \sup_{b\in\mathbb R}\left|\mathbb E(W-b)_+-\mathbb E(g-b)_+\right|\le C/n , \qquad x_+=\max(x,0). \]
