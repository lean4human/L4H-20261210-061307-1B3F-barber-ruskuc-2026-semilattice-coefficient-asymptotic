# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Asymptotic decay of the DSC coefficient of finite semilattices (Barber–Ruškuc)

## Original statement

    Let $Y$ be a nonempty finite meet-semilattice. A binary relation $R$ on $Y$ is a diagonal subsemigroup if it is reflexive and compatible with meet. Compatibility means that
    $$
    \forall x,y,u,v\in Y,\quad (R(x,y)\land R(u,v))\implies R(x\wedge u,y\wedge v).
    $$
    A semigroup congruence on $Y$ is an equivalence relation compatible with meet. Write $\operatorname{Diag}(Y)$ for the set of diagonal subsemigroups and $\operatorname{Cong}(Y)$ for the set of semigroup congruences. Define the DSC coefficient by
    $$
    \chi(Y)=\frac{|\operatorname{Cong}(Y)|}{|\operatorname{Diag}(Y)|}.
    $$
    
    Does $\chi(Y)$ tend to zero uniformly as $|Y|$ grows? Equivalently, for every rational $\varepsilon>0$, does there exist a natural number $N$ such that every nonempty finite meet-semilattice $Y$ with $|Y|\ge N$ satisfies $\chi(Y)<\varepsilon$?

## Source or original work

    Callum Barber and Nik Ruškuc, “Comparing Numbers of Diagonal Subsemigroups and Congruences for Semigroups,” arXiv:2602.17286v2 (7 October 2026). DOI 10.48550/arXiv.2602.17286. §4 (Conclusion and Further Questions), printed p. 15 and PDF p. 15, paragraph comparing Theorems 4.2 and 3.4, the clause beginning “examples seem to suggest that it converges to”.

## Definitions and assumptions

    Regard $Y$ as a semigroup with meet $\wedge$ as its sole basic operation. The cutoff may depend on $\varepsilon$.
