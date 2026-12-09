# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Zero products of transient differences in $R[S_U]$, and $d(S_U,R)=1$

## Original statement

    With $S_U$ as in the capped-union monoid (union of supports, levels added and capped at 2) and $R$ a nonzero commutative ring with identity, in the semigroup algebra $R[S_U]$ one has $(X^{(A,1)}-X^{(A,2)})(X^{(B,1)}-X^{(B,2)})=0$ for all finite $A,B\subseteq U$. Moreover $d(S_U,R)=1$, where $d(S,R)$ is the supremum of lengths $\ell$ of sequences $(s_1,\dots,s_\ell)$ in $S$ such that $\prod_i(X^{s_i}-c_iX^{e(s_i)})\ne0$ for all nonzero $c_1,\dots,c_\ell\in R$, and $e(s)$ is the unique idempotent of $\langle s\rangle=\{ns:n\ge1\}$.

## Source or original work

    Mathesis: wang-conjecture326, version 2.
    Original manuscript: https://github.com/mathesis-papers/10.5281-zenodo.23884900-counterexamples-to-wang-s-conjectures-3-26-and-5-3-on-semigroup-algebras/blob/ad739af054f59b51654d5f6d7515bbb6066bf56c/versions/v2/manuscript/note.tex
    Statement location: quote_1: bytes 5119..5220 sha256 577c4feafe7551cdd1662e373d8484c8fa5418f7bafeafb2b41fd3d6d2902971
    Mathesis target: mathesis-papers/10.5281-zenodo.23884900-counterexamples-to-wang-s-conjectures-3-26-and-5-3-on-semigroup-algebras/direct-1e38acef6351e2a299f85cd0
    Source SHA-256: 3e1e575a0199a7c221e7e2f5820623da99a9e7acc7fcdf343590c7ca17979edc
    Target SHA-256: 0c7db789078430b278812461c75d663889dca52b2b7c11592ffc3ea75669064e
    Public package SHA-256: 3e8085d2e5753ade404f205e7cb4e08dd263682042a0e6be077fbe30001e727b

## Definitions and assumptions

    definitions: $S_U$, the ordinary semigroup algebra $R[S_U]$ with basis $X^s$ and $X^sX^t=X^{s+t}$, and $d(S,R)$ exactly as in c1 (Wang's Definition 2.1 as recalled in the note).
    
    domains: $U$ any set; $R$ a nonzero commutative unitary ring; $A,B$ finite subsets of $U$.
    
    quantifiers: For all $U$, all nonzero commutative unitary $R$: (for all $A,B$, the product identity holds) and $d(S_U,R)=1$.
    
    assumptions: $R$ nonzero commutative ring with identity (the standing assumption of the section).
    
    boundaries: $A=B$ and $A=\varnothing$ or $B=\varnothing$ are included. The value $d=1$ is attained by the length-one sequence $((\varnothing,1))$.
    
    nonvacuity: Any set $U$ and $R=\mathbb Q$; the factors $X^{(A,1)}-X^{(A,2)}$ are nonzero since the labels differ.
    
    prerequisites: Computation in $S_U$: $(A,1)+(B,1)=(A,1)+(B,2)=(A,2)+(B,2)=(A\cup B,2)$; $e((A,1))=(A,2)$, levels 0 and 2 idempotent.
