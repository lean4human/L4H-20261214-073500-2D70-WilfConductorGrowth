# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Wilf’s question on counting numerical semigroups by conductor

## Original statement

    For each $n\in\mathbb{N}$, let $f(n)$ be the number of numerical semigroups of conductor exactly $n$. Wilf asked for the order of magnitude of $f(n)$ as $n\to\infty$.
    
    Backelin’s answer is $f(n)=\Theta(2^{n/2})$. There exist positive real constants $A,B$ and a natural number $N$ such that every $n\ge N$ satisfies
    $$
    A\,2^{n/2}\le f(n)\le B\,2^{n/2}.
    $$

## Source or original work

    Herbert S. Wilf posed question (b) on p. 565 of his 1978 paper. Jörgen Backelin answered it in Mathematica Scandinavica 66 (1990), Theorem (i) and equation (1), p. 198.

## Definitions and assumptions

    Here $\mathbb{N}=\{0,1,2,\ldots\}$. A numerical semigroup is an additive submonoid $S\subseteq\mathbb{N}$ with finite complement. Its conductor is the least $c\in\mathbb{N}$ such that every $m\ge c$ lies in $S$.

## Source attribution

Authors: Jörgen Backelin

Location: On the Number of Semigroups of Natural Numbers, Part I, p. 198, §I.1, Theorem (i) and equation (1).

Registration kind: `written-result`

Herbert S. Wilf asked for the order of growth by conductor in 1978. Jörgen Backelin proved matching upper and lower bounds in 1990. The conductor is one more than the Frobenius number.

Previous manuscript commit: `c80cfa79828dd7e465c591864cda8a4ac61c4492`

## 中文题名

Wilf 关于按导子计数数值半群的问题

## 中文题面

对每个 $n\in\mathbb{N}$，记 $f(n)$ 为导子恰为 $n$ 的数值半群个数。Wilf 问当 $n\to\infty$ 时，$f(n)$ 的增长阶是什么。

Backelin 的答案是 $f(n)=\Theta(2^{n/2})$。存在正实数 $A,B$ 和自然数 $N$，使每个 $n\ge N$ 都满足
$$
A\,2^{n/2}\le f(n)\le B\,2^{n/2}.
$$

## 中文假设

这里 $\mathbb{N}=\{0,1,2,\ldots\}$。数值半群是 $\mathbb{N}$ 中补集有限的加法子幺半群 $S$。它的导子是使每个 $m\ge c$ 都属于 $S$ 的最小自然数 $c$。

## 中文来源说明

Herbert S. Wilf 于 1978 年在论文第 565 页提出问题 (b)。Jörgen Backelin 在 Mathematica Scandinavica 第 66 卷（1990 年）第 198 页的定理 (i) 和式 (1) 中给出答案。
