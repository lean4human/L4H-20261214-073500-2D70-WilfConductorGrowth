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
