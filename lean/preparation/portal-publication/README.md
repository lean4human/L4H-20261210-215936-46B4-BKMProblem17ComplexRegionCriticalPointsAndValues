# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Critical points and values in the complex-eigenvalue region of the rational Benenti system (Problem 17)

## Original statement

    Determine all critical points of the real momentum map $\Phi=(h,f)$ lying over $w^2-4z<0$ and find the critical value of each point. A point is critical when $\operatorname{rank}_{\mathbb R} \mathrm{d}\Phi<2$.
    
    For a pair of real levels $(H,F)$, set
    $$P_{H,F}(\lambda)=\lambda^2H-\lambda F-c(\lambda).$$
    Can the critical values on this region be characterized by the multiple nonreal roots of $P_{H,F}$? Determine whether a pair is a critical value of this restriction exactly when $P_{H,F}$ has a multiple nonreal root.

## Source or original work

    Alexey V. Bolsinov, Andrey Yu. Konyaev and Vladimir S. Matveev. Research problems on relations of Integrable Systems, Liouville Foliations, and Nijenhuis Geometry. arXiv:2611.39065v1 (2026). Section 4.3, Complex case, Problem 17, PDF page 32. Setup on pages 27–28 and 31.

## Definitions and assumptions

    Let $c\in\mathbb R[\lambda]$ be a monic quintic with five distinct real roots and $c(0)>0$. Take $N=2$, $n=1$, $d=1$, and $m(\lambda)=\lambda$. The real phase coordinates are $(w,z,p_1,p_2)$ on $T^*\mathbb R^2$, where $p_1,p_2$ are dual to $w,z$. Restrict to $U=\{(w,z)\in\mathbb R^2:w^2-4z<0\}$ and allow all real momenta over $U$.
    
    The companion matrix and rational potential are
    $$M=\begin{pmatrix}-w&1\\-z&0\end{pmatrix},\qquad c(M)M^{-1}=g_1M+g_2 I.$$
    Here $z>0$ on $U$, so the potential is defined throughout $U$. The two eigenvalues of $M$ are distinct and conjugate on $U$. The Hamiltonian and its commuting first integral are
    $$\begin{aligned}
    h&=\tfrac12(2p_1p_2+wp_2^2)+g_1,\\
    f&=\tfrac12(-p_1^2-2wp_1p_2+(z-w^2)p_2^2)-g_2.
    \end{aligned}$$
