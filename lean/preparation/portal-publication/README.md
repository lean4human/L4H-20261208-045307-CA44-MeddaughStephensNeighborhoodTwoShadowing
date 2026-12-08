# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Meddaugh–Stephens Question 5.3 on Neighborhood 2-Shadowing Without Quasi-Finite Type

## Original statement

    Does there exist a subshift over a finite alphabet that has neighborhood 2-shadowing and fails to be of quasi-finite type, in the sense of Definitions 2.1 and 3.5?
    
    Let $X$ be a nonempty closed shift-invariant subset of $\mathcal A^{\mathbb Z}$ for a finite discrete alphabet $\mathcal A$, with left shift $\sigma(x)_j=x_{j+1}$ and a metric $d$ compatible with the product topology.
    
    Neighborhood 2-shadowing means that for every $\varepsilon>0$ there is $\delta>0$ such that every sequence $(x_i)_{i\ge 0}$ in $X$ satisfying $d(\sigma(x_i),x_{i+1})<\delta$ for all $i\ge 0$ admits a fixed nonempty set $S\subseteq X$ with $|S|\le 2$ and $\operatorname{diam}(S)<\varepsilon$. At each $i\ge 0$ one must have $d(x_i,\sigma^i(S))<\varepsilon$, where $d(x,B)=\inf_{b\in B}d(x,b)$.
    
    Write $\mathcal B(X)$ for the language of nonempty finite words occurring in $X$. Quasi-finite type means that there is a uniform positive integer $M$ such that whenever $n\ge M$ and $u,v,w\in\mathcal B(X)$ satisfy $|w|=n$ and $uw,wv\in\mathcal B(X)$, there is $z\in\mathcal B(X)$ with $|z|=n$ and $uzv\in\mathcal B(X)$.
    

## Source or original work

    Jonathan Meddaugh and Elyssa Stephens, Shadowing with small diameter sets of bounded cardinality, arXiv:2509.04312v1 [math.DS], 4 September 2025. Section 5, Question 5.3. Definitions 2.1 and 3.5.

## Definitions and assumptions

    Use two-sided configurations over a finite discrete alphabet and natural-time pseudo-orbits, including time zero. The diameter bound is on the initial tracing set. Word lengths and the quasi-finite-type threshold are positive. Use a genuine compatible product metric. The window-distance formula printed in Section 2 has infimum zero for distinct configurations.
    
