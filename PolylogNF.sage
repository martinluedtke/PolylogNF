"""
This file contains code to compute various Chabauty—Kim loci over imaginary and real 
quadratic fields and over ℚ(ζ₈). The associated papers are:

* [LL26]: X. Li and M. Lüdtke,
  "Polylogarithmic Chabauty—Kim loci over number fields",
  https://arxiv.org/abs/2608.20615

* [KLL26]: M. Kim, X. Li, M. Lüdtke, 
  "Nonabelian Chabauty for the Thrice-punctured Line over Cyclotomic Fields",
  https://arxiv.org/abs/2609.01128

AUTHORS:
    Xiang Li
    Martin Lüdtke

"""


# from https://github.com/martinluedtke/RefinedCK
load("RefinedCK.sage")
load("Zproots.sage")

# requires "Solve_p-adic_systems.sage" from https://github.com/steffenmueller/LinQC
load("Solve_p-adic_systems_enhanced.sage")

from collections import defaultdict


############# K imaginary quadratic, S Galois-stable of size 1 #################

# Equations for the Chabauty—Kim loci X(O_K ⊗ ℤₚ)_{S,PL,n} for 1 ≤ n ≤ 4 are derived
# in Theorem 8.2 of [LL26].

def imagquad_stable_depth1_locus_offdiag(p,prec):
    """
    Compute the off-diagonal part of the Chabauty—Kim locus X(O_K ⊗ ℤₚ)_{S,1}
    for K imaginary quadratic and S Galois-stable of size 1.

    Equations:
          log(z₁) = log(z₂)
        log(1-z₁) = log(1-z₂)

    The off-diagonal solutions are ((1-η)/(ζ-η), ζ * (1-η)/(ζ-η)) where ζ,η
    are roots of unity with ζ,η ≠ 1 and ζ ≠ η, see Lemma 8.4 of [LL26].

    INPUT:
        - ``p`` -- a prime
        - ``prec`` -- p-adic precision
    
    OUTPUT: the list of pairs (z1,z2) in X(ℤₚ) × X(ℤₚ) satisfying the equations

    """

    Kp = Qp(p,prec)
    ζ0 = Kp.primitive_root_of_unity(p-1)
    roots_of_unity_ne_1 = [ζ0^i for i in range(1,p-1)]
    offdiag_pairs = []
    for ζ in roots_of_unity_ne_1:
        for η in roots_of_unity_ne_1:
            if ζ != η:
                z1 = (1-η)/(ζ-η)
                z2 = ζ*z1
                offdiag_pairs.append((z1,z2))
    return offdiag_pairs



def imagquad_stable_depth2_locus_offdiag(p, prec):
    """
    Compute the off-diagonal part of the Chabauty—Kim locus X(O_K ⊗ ℤₚ)_{S,2}
    for K imaginary quadratic and S Galois-stable of size 1.

    Equations:
            log(z₁) - log(z₂) = 0
        log(1-z₁) - log(1-z₂) = 0
              L2(z₁) + L2(z₂) = 0
    
    INPUT:
        - ``p`` -- a prime
        - ``prec`` -- p-adic precision
    
    OUTPUT: the list of pairs (z1,z2) in X(ℤₚ) × X(ℤₚ) with z1 ≠ z2 
        satisfying the equations

    """

    # precompute power series for L2 on each residue disc
    L2_series = precompute_Ln_series(2,p,prec)[2]
    
    # generate all off-diagonal solutions in depth 1 via pairs of roots of unity
    Kp = Qp(p,prec)
    ζ0 = Kp.primitive_root_of_unity(p-1)
    roots_of_unity_ne_1 = [ζ0^i for i in range(1,p-1)]
    offdiag_pairs = []
    for ζ in roots_of_unity_ne_1:
        for η in roots_of_unity_ne_1:
            if ζ != η:
                z1 = (1-η)/(ζ-η)
                z2 = ζ*z1
                # check whether L2(z1) + L2(z2) = 0 is satisfied
                L2_vals = []
                for z in [z1,z2]:
                    residue = lift(z)%p
                    ζ_z = Kp.teichmuller(z)
                    L2_vals.append((eval_poly(L2_series[residue], (z-ζ_z)/p)).add_bigoh(prec))
                if L2_vals[0] + L2_vals[1] == 0:
                    offdiag_pairs.append((z1,z2))
    return offdiag_pairs


def imagquad_stable_depth2_locus_diag(p,prec):
    """
    Compute the diagonal part of the Chabauty—Kim locus X(O_K ⊗ ℤₚ)_{S,2}
    for K imaginary quadratic and S Galois-stable of size 1.
    This is the set of pairs (z,z) with L₂(z) = 0.
    
    INPUT:
        - ``p`` -- a prime
        - ``prec`` -- p-adic precision
    
    OUTPUT: the list of points z in X(ℤₚ) satisfying L₂(z) = 0

    """

    return L2_roots(p,prec)


def imagquad_stable_depth2_locus(p, prec):
    """
    Compute the Chabauty—Kim locus X(O_K ⊗ ℤₚ)_{S,2}
    for K imaginary quadratic and S Galois-stable of size 1.

    Equations:
            log(z₁) - log(z₂) = 0
        log(1-z₁) - log(1-z₂) = 0
              L2(z₁) + L2(z₂) = 0

    INPUT:

    - ``p`` -- the prime p
    - ``prec`` -- p-adic precision

    OUTPUT: the list of pairs (z1,z2) in X(ℤₚ) × X(ℤₚ) satisfying the equations

    """

    diag_pairs = [(z,z) for z in imagquad_stable_depth2_locus_diag(p,prec)]
    offdiag_pairs = imagquad_stable_depth2_locus_offdiag(p,prec)
    return diag_pairs + offdiag_pairs



def imagquad_stable_depth3_locus_offdiag(p,prec,c3):
    """
    Compute the off-diagonal part of the Chabauty—Kim locus X(O_K ⊗ ℤₚ)_{S,PL,3}
    for K imaginary quadratic and S Galois-stable of size 1.

    Equations:
                log(z₁) = log(z₂)
              log(1-z₁) = log(1-z₂)
                 L₂(z₁) = -L₂(z₂)
        L₃(z₁) - L₃(z₂) = c₃*log(z₁)*L₂(z₁)
    
    The depth-3 equation involves a p-adic coefficient c₃. 
    In the cases K = ℚ(ζ₃), S = {(1-ζ₃)} and K = ℚ(i), S={(1-i)}
    it can be computed using ``Qzeta3_coeffs`` and ``Qi_coeffs``.
    
    INPUT:
        - ``p`` -- a prime
        - ``prec`` -- p-adic precision
        - ``c3`` -- the p-adic coefficient in the depth-3 equation
    
    OUTPUT: the list of pairs (z1,z2) in X(ℤₚ) × X(ℤₚ) with z1 ≠ z2 
        satisfying the equations

    """

    # precompute power series for L2, L3 on each residue disc
    Ln_series = precompute_Ln_series(3,p,prec)
    L2_series = Ln_series[2]
    L3_series = Ln_series[3]

    # generate all off-diagonal solutions in depth 1 via pairs of roots of unity
    Kp = Qp(p,prec)
    ζ0 = Kp.primitive_root_of_unity(p-1)
    roots_of_unity_ne_1 = [ζ0^i for i in range(1,p-1)]
    offdiag_pairs = []
    for ζ in roots_of_unity_ne_1:
        for η in roots_of_unity_ne_1:
            if ζ != η:
                z1 = (1-η)/(ζ-η)
                z2 = ζ*z1
                
                # z_i mod p and root of unity in the residue disc of z_i (i=1,2)
                zs = [z1,z2]
                residues = [lift(z)%p for z in zs]
                ζs = [Kp.teichmuller(z) for z in zs]

                # check whether equations in depth 2 and 3 are satisfied
                L2_vals = [eval_poly(L2_series[residues[i]], (zs[i]-ζs[i])/p).add_bigoh(prec) for i in range(2)]
                depth2_holds = (L2_vals[0] + L2_vals[1] == 0)
                if not depth2_holds:
                    continue

                L3_vals = [eval_poly(L3_series[residues[i]], (zs[i]-ζs[i])/p).add_bigoh(prec) for i in range(2)]
                depth3_holds = (L3_vals[0] - L3_vals[1] == c3*log(z1)*L2_vals[0])
                if not depth3_holds:
                    continue
                
                # all equations satisfied
                offdiag_pairs.append((z1,z2))

    return offdiag_pairs

# diagonal solutions are the same in depth 2 and 3
imagquad_stable_depth3_locus_diag = imagquad_stable_depth2_locus_diag


def imagquad_stable_depth3_locus(p,prec,c3):
    """
    Compute the Chabauty—Kim locus X(O_K ⊗ ℤₚ)_{S,PL,3}
    for K imaginary quadratic and S Galois-stable of size 1.

    Equations:
                log(z₁) = log(z₂)
              log(1-z₁) = log(1-z₂)
                 L₂(z₁) = -L₂(z₂)
        L₃(z₁) - L₃(z₂) = c₃*log(z₁)*L₂(z₁)
    
    The depth-3 equation involves a p-adic coefficient c₃. 
    In the cases K = ℚ(ζ₃), S = {(1-ζ₃)} and K = ℚ(i), S={(1-i)}
    it can be computed using ``Qzeta3_coeffs`` and ``Qi_coeffs``.
    
    INPUT:
        - ``p`` -- a prime
        - ``prec`` -- p-adic precision
        - ``c3`` -- the p-adic coefficient in the depth-3 equation
    
    OUTPUT: the list of pairs (z1,z2) in X(ℤₚ) × X(ℤₚ) satisfying the equations
    
    """

    diag_pairs = [(z,z) for z in imagquad_stable_depth3_locus_diag(p,prec)]
    offdiag_pairs = imagquad_stable_depth3_locus_offdiag(p,prec,c3)
    return diag_pairs + offdiag_pairs



def imagquad_stable_depth4_locus_offdiag(p,prec,c3,c4):
    """
    Compute the off-diagonal part of the Chabauty—Kim locus X(O_K ⊗ ℤₚ)_{S,PL,4}
    for K imaginary quadratic and S Galois-stable of size 1.

    Equations:
                log(z₁) = log(z₂)
              log(1-z₁) = log(1-z₂)
                 L₂(z₁) = -L₂(z₂)
        L₃(z₁) - L₃(z₂) = c₃*log(z₁)*L₂(z₁)
        L₄(z₁) + L₄(z₂) = c₄*log(z₁)*(L₃(z₁) + L₃(z₂))
    
    The equations in depth 3 and 4 involve a p-adic coefficients c3 and c4. 
    In the cases K = ℚ(ζ₃), S = {(1-ζ₃)} and K = ℚ(i), S={(1-i)} they
    can be computed using ``Qzeta3_coeffs`` and ``Qi_coeffs``.
    
    INPUT:
        - ``p`` -- a prime
        - ``prec`` -- p-adic precision
        - ``c3`` -- the p-adic coefficient in the depth-3 equation
        - ``c4`` -- the p-adic coefficient in the depth-4 equation

    
    OUTPUT: the list of pairs (z1,z2) in X(ℤₚ) × X(ℤₚ) with z1 ≠ z2 
        satisfying the equations
           
    """
    # precompute power series for L2, L3, L4 on each residue disc
    Ln_series = precompute_Ln_series(4,p,prec)

    # generate all off-diagonal solutions in depth 1 via pairs of roots of unity
    Kp = Qp(p,prec)
    ζ0 = Kp.primitive_root_of_unity(p-1)
    roots_of_unity_ne_1 = [ζ0^i for i in range(1,p-1)]
    offdiag_pairs = []
    for ζ in roots_of_unity_ne_1:
        for η in roots_of_unity_ne_1:
            if ζ != η:
                z1 = (1-η)/(ζ-η)
                z2 = ζ*z1

                # z_i mod p and root of unity in the residue disc of z_i (i=1,2)
                zs = [z1,z2]
                residues = [lift(z)%p for z in [z1,z2]]
                ζs = [Kp.teichmuller(z) for z in [z1,z2]]

                # check whether equations in depth 2,3,4 are satisfied
                L2_vals = [eval_poly(Ln_series[2][residues[i]], (zs[i]-ζs[i])/p).add_bigoh(prec) for i in range(2)]
                depth2_holds = (L2_vals[0] + L2_vals[1] == 0)
                if not depth2_holds:
                    continue

                L3_vals = [eval_poly(Ln_series[3][residues[i]], (zs[i]-ζs[i])/p).add_bigoh(prec) for i in range(2)]
                depth3_holds = (L3_vals[0] - L3_vals[1] == c3*log(z1)*L2_vals[0])
                if not depth3_holds:
                    continue

                L4_vals = [eval_poly(Ln_series[4][residues[i]], (zs[i]-ζs[i])/p).add_bigoh(prec) for i in range(2)]
                depth4_holds = (L4_vals[0] + L4_vals[1] == c4*log(z1)*(L3_vals[0] + L3_vals[1]))
                if not depth4_holds:
                    continue
                
                # all equations satisfied
                offdiag_pairs.append((z1,z2))
                    
    return offdiag_pairs


def imagquad_stable_depth4_locus_diag(p,prec,c4):
    """
    Compute the diagonal part of the Chabauty—Kim locus X(O_K ⊗ ℤₚ)_{S,PL,4}
    for K imaginary quadratic and S Galois-stable of size 1.
    This is the set of pairs (z,z) with L₂(z) = 0 and L₄(z) = c₄*L₃(z)*log(z).

    The second equation involves a p-adic coefficient c4. 
    In the cases K = ℚ(ζ₃), S = {(1-ζ₃)} and K = ℚ(i), S={(1-i)} it
    can be computed using ``Qzeta3_coeffs`` and ``Qi_coeffs``.
    
    INPUT:
        - ``p`` -- a prime
        - ``prec`` -- p-adic precision
        - ``c4`` -- the p-adic coefficient in the depth 4 equation
    
    OUTPUT: the list of points z in X(ℤₚ) satisfying 
        L₂(z) = 0 and L₄(z) = c₄*L₃(z)*log(z)

    """

    _,L2,L3,L4 = Ln_functions(4,p,prec)
    solutions = []
    for z in imagquad_stable_depth2_locus_diag(p,prec):
        depth4_holds = (L4(z) == c4*L3(z)*log(z))
        if depth4_holds:
            solutions.append(z)
    return solutions


def imagquad_stable_depth4_locus(p,prec,c3,c4):
    """
    Compute the Chabauty—Kim locus X(O_K ⊗ ℤₚ)_{S,PL,4} for 
    K imaginary quadratic and S Galois-stable of size 1.

    Equations:
                log(z₁) = log(z₂)
              log(1-z₁) = log(1-z₂)
                 L₂(z₁) = -L₂(z₂)
        L₃(z₁) - L₃(z₂) = c₃*log(z₁)*L₂(z₁)
        L₄(z₁) + L₄(z₂) = c₄*log(z₁)*(L₃(z₁) + L₃(z₂))
    
    The equations in depth 3 and 4 involve a p-adic coefficients c₃ and c₄. 
    In the cases K = ℚ(ζ₃), S = {(1-ζ₃)} and K = ℚ(i), S={(1-i)} they
    can be computed using ``Qzeta3_coeffs`` and ``Qi_coeffs``.
    
    INPUT:
        - ``p`` -- a prime
        - ``prec`` -- p-adic precision
        - ``c3`` -- the p-adic coefficient in the depth-3 equation
        - ``c4`` -- the p-adic coefficient in the depth-4 equation

    
    OUTPUT: the list of pairs (z1,z2) in X(ℤₚ) × X(ℤₚ) satisfying the equations

    """

    diag_pairs = [(z,z) for z in imagquad_stable_depth4_locus_diag(p,prec,c4)]
    offdiag_pairs = imagquad_stable_depth4_locus_offdiag(p,prec,c3,c4)
    return diag_pairs + offdiag_pairs



#------------ refined CK loci -----------------

# Refined equations for X(O_K ⊗ ℤₚ)_{S,PL,n}^{(1)} for any n ≥ 1 are derived
# in Theorem 8.24 of [LL26].

def imagquad_stable_depth1_locus_refined_1(p,prec):
    """
    Compute the depth-1 refined Chabauty—Kim locus X(O_K ⊗ ℤₚ)_{S,1}^{(1)}
    for K imaginary quadratic and S Galois-stable of size 1.

    Equations:
        log(z₁) = 0, log(z₂) = 0
        log(1-z₁) = log(1-z₂)
    
    The solutions are the pairs (ζ,ζ) and (ζ,ζ^(-1)) for ζ ≠ 1 a root of unity.

    INPUT:
        - ``p`` --  a prime
        - ``prec`` -- p-adic precision
    
    OUTPUT: the list of pairs (z1,z2) in X(ℤₚ) × X(ℤₚ) satisfying the equations

    """

    Kp = Qp(p,prec)
    pairs = []
    # diagonal
    for i in range(2,p):
        ζ = Kp.teichmuller(i)
        pairs.append((ζ,ζ))
    # off-diagonal
    for i in range(2,p-1):
        ζ = Kp.teichmuller(i)
        pairs.append((ζ,ζ^(-1)))
    return pairs


def imagquad_stable_depth1_locus_refined_0(p,prec):
    """
    Compute the depth-1 refined Chabauty—Kim locus X(O_K ⊗ ℤₚ)_{S,1}^{(0)}
    for K imaginary quadratic and S Galois-stable of size 1.

    Equations:
        log(1-z₁) = 0, log(1-z₂) = 0
        log(z₁) = log(z₂)
    
    The solutions are the pairs (1-ζ,1-ζ) and (1-ζ,1-ζ^(-1)) for 
    ζ ≠ 1 a root of unity.

    INPUT:
        - ``p`` --  a prime
        - ``prec`` -- p-adic precision
    
    OUTPUT: the list of pairs (z1,z2) in X(ℤₚ) × X(ℤₚ) satisfying the equations
    
    """

    # locus is obtained from the (1)-refined locus via z ↦ 1-z
    return [(1-z1,1-z2) for (z1,z2) in imagquad_stable_depth1_locus_refined_1(p,prec)]


def imagquad_stable_depth1_locus_refined_infty(p,prec):
    """
    Compute the depth-1 refined Chabauty—Kim locus X(O_K ⊗ ℤₚ)_{S,1}^{(∞)}
    for K imaginary quadratic and S Galois-stable of size 1.

    Equations:
        log(z₁) = log(1-z₁), log(z₂) = log(1-z₂)
        log(z₁) = log(z₂)
    
    The solutions are the pairs (1/(1-ζ),1/(1-ζ)) and (1/(1-ζ),1/(1-ζ^(-1)))
    for ζ ≠ 1 a root of unity.

    INPUT:
        - ``p`` --  a prime
        - ``prec`` -- p-adic precision
    
    OUTPUT: the list of pairs (z1,z2) in X(ℤₚ) × X(ℤₚ) in the locus
    
    """

    # locus is obtained from the (1)-refined locus via z ↦ 1/(1-z)
    return [(1/(1-z1),1/(1-z2)) for (z1,z2) in imagquad_stable_depth1_locus_refined_1(p,prec)]


def imagquad_stable_depth1_locus_refined(p,prec):
    """
    Compute the depth-1 refined Chabauty—Kim locus X(O_K ⊗ ℤₚ)_{S,1}^{min}
    for K imaginary quadratic and S Galois-stable of size 1.
    
    It is the union of the refined loci for the refinement conditions (0),(1),(∞).

    INPUT:
        - ``p`` --  a prime
        - ``prec`` -- p-adic precision
    
    OUTPUT: the list of pairs (z1,z2) in X(ℤₚ) × X(ℤₚ) in the locus
    
    """

    locus_0 = imagquad_stable_depth1_locus_refined_0(p,prec)
    locus_1 = imagquad_stable_depth1_locus_refined_1(p,prec)
    locus_infty = imagquad_stable_depth1_locus_refined_infty(p,prec)
    pairs = locus_0
    for (z1,z2) in locus_1 + locus_infty:
        if not (z1^6 == 1 and z1^3 != 1 and z1^2 != 1):
            # ζ6-solutions are in all three loci, don't add them repeatedly
            pairs.append((z1,z2))
    return pairs



def imagquad_stable_depth2_locus_refined_1(p,prec):
    """
    Compute the depth-2 refined Chabauty—Kim locus X(O_K ⊗ ℤₚ)_{S,2}^{(1)}
    for K imaginary quadratic and S Galois-stable of size 1.

    Equations:
        log(z₁) = 0, log(z₂) = 0
        Li₁(z₁) - Li₁(z₂) = 0
        Li₂(z₁) + Li₂(z₂) = 0

    INPUT:
        - ``p`` --  a prime
        - ``prec`` -- p-adic precision
    
    OUTPUT: the list of pairs (z1,z2) in X(ℤₚ) × X(ℤₚ) satisfying the equations

    """

    Kp = Qp(p,prec)
    g,k0 = polylog_data(2,p,prec)
    pairs = []

    # all pairs (ζ,ζ^(-1)) are in the locus
    for i in range(2,p):
        ζ = Kp.teichmuller(i)
        pairs.append((ζ,ζ^(-1)))
    
    # (ζ,ζ) is in the locus iff Li₂(ζ) = 0
    for i in range(2,p-1):
        ζ = Kp.teichmuller(i)
        Li2_ζ = (p^2/(p^2-1) * Kp(g[2](lift(1/(1-ζ))))).add_bigoh(prec)
        if Li2_ζ == 0:
            pairs.append((ζ,ζ))
    return pairs


def imagquad_stable_depth2_locus_refined_0(p,prec):
    """
    Compute the depth-2 refined Chabauty—Kim locus X(O_K ⊗ ℤₚ)_{S,2}^{(0)}
    for K imaginary quadratic and S Galois-stable of size 1.

    This is related to the (1)-refined locus via z ↦ 1-z.

    INPUT:
        - ``p`` --  a prime
        - ``prec`` -- p-adic precision
    
    OUTPUT: the list of pairs (z1,z2) in X(ℤₚ) × X(ℤₚ) in the locus

    """

    # locus is obtained from the (1)-refined locus via z ↦ 1-z
    return [(1-z1,1-z2) for (z1,z2) in imagquad_stable_depth2_locus_refined_1(p,prec)]



def imagquad_stable_depth2_locus_refined_infty(p,prec):
    """
    Compute the depth-2 refined Chabauty—Kim locus X(O_K ⊗ ℤₚ)_{S,2}^{(∞)}
    for K imaginary quadratic and S Galois-stable of size 1.

    Equations:
        log(z₁) = log(1-z₁), log(z₂) = log(1-z₂)
        log(z₁) = log(z₂)
        Li₂(z₁) + Li₂(z₂) = 0

    The solutions are obtained from the (1)-refined locus by applying z ↦ 1/(1-z).

    INPUT:
        - ``p`` --  a prime
        - ``prec`` -- p-adic precision
    
    OUTPUT: the list of pairs (z1,z2) in X(ℤₚ) × X(ℤₚ) in the locus

    """
    
    # locus is obtained from the (1)-refined locus via z ↦ 1/(1-z)
    return [(1/(1-z1),1/(1-z2)) for (z1,z2) in imagquad_stable_depth2_locus_refined_1(p,prec)]



def imagquad_stable_depth2_locus_refined(p,prec):
    """
    Compute the depth-2 refined Chabauty—Kim locus X(O_K ⊗ ℤₚ)_{S,2}^{min}
    for K imaginary quadratic and S Galois-stable of size 1.

    It is the union of the refined loci for the refinement conditions (0),(1),(∞).

    INPUT:
        - ``p`` --  a prime
        - ``prec`` -- p-adic precision
    
    OUTPUT: the list of pairs (z1,z2) in X(ℤₚ) × X(ℤₚ) in the locus

    """

    locus_0 = imagquad_stable_depth2_locus_refined_0(p,prec)
    locus_1 = imagquad_stable_depth2_locus_refined_1(p,prec)
    locus_infty = imagquad_stable_depth2_locus_refined_infty(p,prec)
    pairs = locus_0
    for (z1,z2) in locus_1 + locus_infty:
        if not (z1^6 == 1 and z1^3 != 1 and z1^2 != 1):
            # ζ6-solutions are in all three loci, don't add them repeatedly
            pairs.append((z1,z2))
    return pairs



def imagquad_stable_depth3_locus_refined_1(p,prec):
    """
    Compute the depth-3 refined Chabauty—Kim locus X(O_K ⊗ ℤₚ)_{S,PL,3}^{(1)}
    for K imaginary quadratic and S Galois-stable of size 1.

    Equations:
        log(z₁) = 0, log(z₂) = 0
        Li₁(z₁) - Li₁(z₂) = 0
        Li₂(z₁) + Li₂(z₂) = 0
        Li₃(z₁) - Li₃(z₂) = 0.

    INPUT:
        - ``p`` --  a prime
        - ``prec`` -- p-adic precision
    
    OUTPUT: the list of pairs (z1,z2) in X(ℤₚ) × X(ℤₚ) satisfying the equations

    """

    Kp = Qp(p,prec)
    g,k0 = polylog_data(3,p,prec)
    pairs = []

    # all pairs (ζ,ζ^(-1)) are in the locus
    for i in range(2,p-1):
        ζ = Kp.teichmuller(i)
        pairs.append((ζ,ζ^(-1)))
    
    # (ζ,ζ) is in the locus iff Li₂(ζ) = 0 and Li₃(ζ) = 0
    for i in range(2,p):
        ζ = Kp.teichmuller(i)
        ζ_survives = True
        for m in [2,3]:
            Lim_ζ = (p^m/(p^m-1) * Kp(g[m](lift(1/(1-ζ))))).add_bigoh(prec)
            if Lim_ζ != 0:
                ζ_survives = False
                break
        if ζ_survives:
            pairs.append((ζ,ζ))
    return pairs


def imagquad_stable_depth3_locus_refined_0(p,prec,c3):
    """
    Compute the depth-3 refined Chabauty—Kim locus X(O_K ⊗ ℤₚ)_{S,PL,3}^{(0)}
    for K imaginary quadratic and S Galois-stable of size 1.

    The depth-3 equation involves a p-adic coefficient c₃. 
    In the cases K = ℚ(ζ₃), S = {(1-ζ₃)} and K = ℚ(i), S={(1-i)}
    it can be computed using ``Qzeta3_coeffs`` and ``Qi_coeffs``.

    Equations:
        log(1-z₁) = 0, log(1-z₂) = 0
        log(z₁) - log(z₂) = 0
        L₂(z₁) + L₂(z₂) = 0
        L₃(z₁) - L₃(z₂) = c₃*log(z₁)*L₂(z₁)

    INPUT:
        - ``p`` --  a prime
        - ``prec`` -- p-adic precision
        - ``c3`` -- the p-adic coefficient in the depth-3 equation
    
    OUTPUT: the list of pairs (z1,z2) in X(ℤₚ) × X(ℤₚ) satisfying the equations

    """
    
    Kp = Qp(p,prec)
    Ln_series = precompute_Ln_series(3,p,prec)
    pairs = []
    for (z1,z2) in imagquad_stable_depth2_locus_refined_0(p,prec):
        # z_i mod p and root of unity in the residue disc of z_i (i=1,2)
        zs = [z1,z2]
        residues = [lift(z)%p for z in zs]
        ζs = [Kp.teichmuller(z) for z in zs]

        # check whether depth 3 equation is satisfied
        L2_vals = [eval_poly(Ln_series[2][residues[i]], (zs[i]-ζs[i])/p).add_bigoh(prec) for i in range(2)]
        L3_vals = [eval_poly(Ln_series[3][residues[i]], (zs[i]-ζs[i])/p).add_bigoh(prec) for i in range(2)]
        depth3_holds = (L3_vals[0] - L3_vals[1] == c3*log(z1)*L2_vals[0])
        if depth3_holds:
            pairs.append((z1,z2))

    return pairs


def imagquad_stable_depth3_locus_refined_infty(p,prec,c3):
    """
    Compute the depth-3 refined Chabauty—Kim locus X(O_K ⊗ ℤₚ)_{S,PL,3}^{(∞)}
    for K imaginary quadratic and S Galois-stable of size 1.

    The depth-3 equation involves a p-adic coefficient c₃. 
    In the cases K = ℚ(ζ₃), S = {(1-ζ₃)} and K = ℚ(i), S={(1-i)}
    it can be computed using ``Qzeta3_coeffs`` and ``Qi_coeffs``.

    Equations:
        log(z₁) = log(1-z₁), log(z₂) = log(1-z₂)
        log(z₁) = log(z₂)
        L₂(z₁) + L₂(z₂) = 0
        L₃(z₁) - L₃(z₂) = c₃*log(z₁)*L₂(z₁)

    The solutions are obtained from the (0)-refined locus by applying z ↦ 1/(1-z).

    INPUT:
        - ``p`` --  a prime
        - ``prec`` -- p-adic precision
        - ``c3`` -- the p-adic coefficient in the depth-3 equation
    
    OUTPUT: the list of pairs (z1,z2) in X(ℤₚ) × X(ℤₚ) in the locus
        
    """
    
    # locus is obtained from the (0)-refined locus via z ↦ 1/z
    return [(1/z1,1/z2) for (z1,z2) in imagquad_stable_depth3_locus_refined_0(p,prec,c3)]


def imagquad_stable_depth3_locus_refined(p,prec,c3):
    """
    Compute the depth-3 refined Chabauty—Kim locus X(O_K ⊗ ℤₚ)_{S,PL,3}^{min}
    for K imaginary quadratic and S Galois-stable of size 1.

    It is the union of the refined loci for the refinement conditions (0),(1),(∞).

    The depth-3 equations involves a p-adic coefficient c₃. 
    In the cases K = ℚ(ζ₃), S = {(1-ζ₃)} and K = ℚ(i), S={(1-i)}
    it can be computed using ``Qzeta3_coeffs`` and ``Qi_coeffs``.

    INPUT:
        - ``p`` --  a prime
        - ``prec`` -- p-adic precision
        - ``c3`` -- the p-adic coefficient in the depth-3 equations
    
    OUTPUT: the list of pairs (z1,z2) in X(ℤₚ) × X(ℤₚ) in the locus

    """

    locus_0 = imagquad_stable_depth3_locus_refined_0(p,prec,c3)
    locus_1 = imagquad_stable_depth3_locus_refined_1(p,prec)
    locus_infty = imagquad_stable_depth3_locus_refined_infty(p,prec,c3)
    pairs = locus_0
    for (z1,z2) in locus_1 + locus_infty:
        if not (z1^6 == 1 and z1^3 != 1 and z1^2 != 1):
            # ζ6-solutions are in all three loci, don't add them repeatedly
            pairs.append((z1,z2))
    return pairs



def imagquad_stable_depth4_locus_refined_1(p,prec):
    """
    Compute the depth-4 refined Chabauty—Kim locus X(O_K ⊗ ℤₚ)_{S,PL,4}^{(1)}
    for K imaginary quadratic and S Galois-stable of size 1.

    Equations:
        log(z₁) = 0, log(z₂) = 0
        Li₁(z₁) - Li₁(z₂) = 0
        Li₂(z₁) + Li₂(z₂) = 0
        Li₃(z₁) - Li₃(z₂) = 0
        Li₄(z1) + Li₄(z2) = 0.

    INPUT:
        - ``p`` --  a prime
        - ``prec`` -- p-adic precision
    
    OUTPUT: the list of pairs (z1,z2) in X(ℤₚ) × X(ℤₚ) satisfying the equations

    """

    Kp = Qp(p,prec)
    g,k0 = polylog_data(4,p,prec)
    pairs = []

    # all pairs (ζ,ζ^(-1)) are in the locus
    for i in range(2,p-1):
        ζ = Kp.teichmuller(i)
        pairs.append((ζ,ζ^(-1)))
    
    # (ζ,ζ) is in the locus iff Li2(ζ) = 0 and Li3(ζ) = 0 and Li4(ζ) = 0
    for i in range(2,p):
        ζ = Kp.teichmuller(i)
        ζ_survives = True
        for m in [2,3,4]:
            Lim_ζ = (p^m/(p^m-1) * Kp(g[m](lift(1/(1-ζ))))).add_bigoh(prec)
            if Lim_ζ != 0:
                ζ_survives = False
                break
        if ζ_survives:
            pairs.append((ζ,ζ))
    return pairs


def imagquad_stable_depth4_locus_refined_0(p,prec,c3,c4):
    """
    Compute the depth-3 refined Chabauty—Kim locus X(O_K ⊗ ℤₚ)_{S,PL,3}^{(0)}
    for K imaginary quadratic and S Galois-stable of size 1.

    The equations in depth 3 and 4 involves p-adic coefficients c₃ and c₄. 
    In the cases K = ℚ(ζ₃), S = {(1-ζ₃)} and K = ℚ(i), S={(1-i)}
    they can be computed using ``Qzeta3_coeffs`` and ``Qi_coeffs``.

    Equations:
        log(1-z₁) = 0, log(1-z₂) = 0
        log(z₁) - log(z₂) = 0
        L₂(z₁) + L₂(z₂) = 0
        L₃(z₁) - L₃(z₂) = c₃*log(z₁)*L₂(z₁)
        L₄(z₁) + L₄(z₂) = c₄*log(z₁)*(L₃(z₁) + L₃(z₂))

    INPUT:
        - ``p`` --  a prime
        - ``prec`` -- p-adic precision
        - ``c3`` -- the p-adic coefficient in the depth-3 equation
        - ``c4`` -- the p-adic coefficient in the depth-4 equation
    
    OUTPUT: the list of pairs (z1,z2) in X(ℤₚ) × X(ℤₚ) satisfying the equations

    """

    Kp = Qp(p,prec)
    Ln_series = precompute_Ln_series(4,p,prec)

    pairs = []
    for (z1,z2) in imagquad_stable_depth2_locus_refined_0(p,prec):
        # z_i mod p and root of unity in the residue disc of z_i (i=1,2)
        zs = [z1,z2]
        residues = [lift(z)%p for z in zs]
        ζs = [Kp.teichmuller(z) for z in zs]

        # check whether depth 3 and 4 equations are satisfied
        L2_vals = [eval_poly(Ln_series[2][residues[i]], (zs[i]-ζs[i])/p).add_bigoh(prec) for i in range(2)]
        L3_vals = [eval_poly(Ln_series[3][residues[i]], (zs[i]-ζs[i])/p).add_bigoh(prec) for i in range(2)]
        depth3_holds = (L3_vals[0] - L3_vals[1] == c3*log(z1)*L2_vals[0])
        if not depth3_holds:
            continue

        L4_vals = [eval_poly(Ln_series[4][residues[i]], (zs[i]-ζs[i])/p).add_bigoh(prec) for i in range(2)]
        depth4_holds = (L4_vals[0] + L4_vals[1] == c4*log(z1)*(L3_vals[0] + L3_vals[1]))
        if not depth4_holds:
            continue
        
        # all equations satisfied
        pairs.append((z1,z2))

    return pairs


def imagquad_stable_depth4_locus_refined_infty(p,prec,c3,c4):
    """
    Compute the depth-4 refined Chabauty—Kim locus X(O_K ⊗ ℤₚ)_{S,PL,4}^{(∞)}
    for K imaginary quadratic and S Galois-stable of size 1.

    The equations in depth 3 and 4 involves p-adic coefficients c₃ and c₄. 
    In the cases K = ℚ(ζ₃), S = {(1-ζ₃)} and K = ℚ(i), S={(1-i)}
    they can be computed using ``Qzeta3_coeffs`` and ``Qi_coeffs``.

    Equations:
        log(z₁) = log(1-z₁), log(z₂) = log(1-z₂)
        log(z₁) = log(z₂)
        L₂(z₁) + L₂(z₂) = 0
        L₃(z₁) - L₃(z₂) = c₃*log(z₁)*L₂(z₁)
        L₄(z₁) + L₄(z₂) = c₄*log(z₁)*(L₃(z₁) + L₃(z₂))
    
    The solutions are obtained from the (0)-refined locus by applying z ↦ 1/(1-z).

    INPUT:
        - ``p`` --  a prime
        - ``prec`` -- p-adic precision
        - ``c3`` -- the p-adic coefficient in the depth-3 equation
        - ``c4`` -- the p-adic coefficient in the depth-4 equation
    
    OUTPUT: the list of pairs (z1,z2) in X(ℤₚ) × X(ℤₚ) satisfying the equations

    """

    # locus is obtained from the (0)-refined locus via z ↦ 1/z
    return [(1/z1,1/z2) for (z1,z2) in imagquad_stable_depth4_locus_refined_0(p,prec,c3,c4)]


def imagquad_stable_depth4_locus_refined(p,prec,c3,c4):
    """
    Compute the depth-4 refined Chabauty—Kim locus X(O_K ⊗ ℤₚ)_{S,PL,4}^{min}
    for K imaginary quadratic and S Galois-stable of size 1.

    It is the union of the refined loci for the refinement conditions (0),(1),(∞).

    The equations in depth 3 and 4 involves p-adic coefficients c₃ and c₄. 
    In the cases K = ℚ(ζ₃), S = {(1-ζ₃)} and K = ℚ(i), S={(1-i)}
    they can be computed using ``Qzeta3_coeffs`` and ``Qi_coeffs``.

    INPUT:
        - ``p`` --  a prime
        - ``prec`` -- p-adic precision
        - ``c3`` -- the p-adic coefficient in the depth-3 equations
        - ``c4`` -- the p-adic coefficient in the depth-4 equation
    
    OUTPUT: the list of pairs (z1,z2) in X(ℤₚ) × X(ℤₚ) in the locus

    """

    locus_0 = imagquad_stable_depth4_locus_refined_0(p,prec,c3,c4)
    locus_1 = imagquad_stable_depth4_locus_refined_1(p,prec)
    locus_infty = imagquad_stable_depth4_locus_refined_infty(p,prec,c3,c4)
    pairs = locus_0
    for (z1,z2) in locus_1 + locus_infty:
        if not (z1^6 == 1 and z1^3 != 1 and z1^2 != 1):
            # ζ6-solutions are in all three loci, don't add them repeatedly
            pairs.append((z1,z2))
    return pairs



#------------ computing coefficients -----------------


def imagquad_stable_coeffs_from_known_sol(z1,z2):
    """
    Compute the coefficients c₃ and c₄ in the depth 3 and 4 equations
    for the Chabauty—Kim loci X(O_K ⊗ ℤₚ)_{S,PL,4} where K is imaginary
    quadratic and S is Galois-stable of size 1.

    The equations are
        L₃(z₁) - L₃(z₂) = c₃*log(z₁)*L₂(z₁)
        L₄(z₁) + L₄(z₂) = c₄*log(z₁)*(L₃(z₁) + L₃(z₂))
    
    If one knows a solution (z₁,z₂) with log(z₁), L₂(z₁), L₃(z₁) + L₃(z₂) ≠ 0,
    we can solve for the coefficients c₃ and c₄, see Lemma 8.13 of [LL26].

    INPUT:
        - ``z1,z2`` - p-adic numbers such that (z₁,z₂) satisfies the equations
    
    OUTPUT: the pair ``(c3,c4)`` of p-adic coefficients

    """

    p = parent(z1).prime()
    prec = z1.precision_absolute()
    _,L2,L3,L4 = Ln_functions(4,p,prec)
    c3 = (L3(z1)-L3(z2))/(log(z1)*L2(z1))
    c4 = (L4(z1)+L4(z2))/((L3(z1)+L3(z2))*log(z1))
    return c3,c4


def Qzeta3_coeffs(p, prec):
    """
    The p-adic coefficients c₃,c₄ appearing in the depth 3 and 4 equations
    for the Chabauty—Kim locus X(O_K ⊗ ℤₚ)_{S,PL,4}, where K = ℚ(ζ₃), S = {(1-ζ₃)}.
    The prime p must be 1 mod 3.

    The coefficients are computed via ``imagquad_stable_coeffs_from_known_sol``
    using the known solution (1-ζ3,1-ζ₃⁻¹).

    INPUT:
        - ``p`` --  a prime congruent to 1 mod 3
        - ``prec`` -- p-adic precision
    
    OUTPUT: the pair ``(c3,c4)`` of p-adic coefficients

    """

    if p%3 != 1:
        raise ValueError("p must be 1 mod 3")
    Kp = Qp(p,prec)
    ζ3 = Kp.primitive_root_of_unity(3)
    return imagquad_stable_coeffs_from_known_sol(1-ζ3, 1-1/ζ3)


def Qi_coeffs(p,prec):
    """
    The p-adic coefficients c₃,c₄ appearing in the depth 3 and 4 equations
    for the Chabauty—Kim locus X(O_K ⊗ ℤₚ)_{S,PL,4}, where K = ℚ(i), S = {(1-i)}.
    The prime p must be 1 mod 4.

    The coefficients are computed via ``imagquad_stable_coeffs_from_known_sol``
    using the known solution (1-i,1+i).

    INPUT:
        - ``p`` --  a prime congruent to 1 mod 4
        - ``prec`` -- p-adic precision
    
    OUTPUT: the pair ``(c3,c4)`` of p-adic coefficients

    """

    if p%4 != 1:
        raise ValueError("p must be 1 mod 4")
    Kp = Qp(p,prec)
    ζ4 = Kp.primitive_root_of_unity(4)
    return imagquad_stable_coeffs_from_known_sol(1-ζ4, 1-1/ζ4)




############# K real quadratic, S empty #################

# Equations for the Chabauty—Kim loci X(O_K ⊗ ℤₚ)_{∅,PL,n} for 1 ≤ n ≤ 4 are derived
# in Theorem 9.1 of [LL26].

def realquad_integral_depth1_locus(p,prec):
    """
    Compute the depth-1 Chabauty—Kim locus X(O_K ⊗ ℤₚ)_{∅,1}
    for K real quadratic and S = ∅.

    Equations:
        log(z₁) + log(z₂) = 0
        Li₁(z₁) + Li₂(z₂) = 0
    
    The solutions are
        ( (1+ζ-η ± √((1+ζ-η)^2-4ζ))/2, (1+ζ-η ∓ √((1+ζ-η)^2-4ζ))/2 )
    with ζ, η roots of unity in ℤₚ for which the square root exists in ℤₚ.

    INPUT:
        - ``p`` --  a prime
        - ``prec`` -- p-adic precision
    
    OUTPUT: the list of pairs (z1,z2) in X(ℤₚ) × X(ℤₚ) in the locus

    """

    Kp = Qp(p,prec)
    ζ0 = Kp.primitive_root_of_unity(p-1)
    locus = []
    for i in range(p-1):
        ζ = ζ0^i
        for j in range(p-1):
            η = ζ0^j
            D = (1+ζ-η)^2 - 4*ζ
            if D == 0:
                locus.append(((1+ζ-η)/2,(1+ζ-η)/2))
            elif D.is_square():
                sqrtD = sqrt(D)
                z1 = (1 + ζ - η + sqrtD)/2
                z2 = (1 + ζ - η - sqrtD)/2
                locus += [(z1,z2), (z2,z1)]
    return locus



def realquad_integral_depth2_locus(p,prec):
    """
    Compute the depth-2 Chabauty—Kim locus X(O_K ⊗ ℤₚ)_{∅,2}
    for K real quadratic and S = ∅.

    Equations:
        log(z₁) + log(z₂) = 0
        Li₁(z₁) + Li₂(z₂) = 0
        L₂(z₁) = 0,  L₂(z₂) = 0

    INPUT:
        - ``p`` --  a prime
        - ``prec`` -- p-adic precision
    
    OUTPUT: the list of pairs (z1,z2) in X(ℤₚ) × X(ℤₚ) in the locus

    """

    Kp = Qp(p,prec)
    L2_series = precompute_Ln_series(2,p,prec)[2]
    locus = []
    for (z1,z2) in realquad_integral_depth1_locus(p,prec):
        L2_vals = []
        for z in [z1,z2]:
            residue = lift(z)%p
            ζ_z = Kp.teichmuller(z)
            L2_vals.append(eval_poly(L2_series[residue], (z-ζ_z)/p).add_bigoh(prec))
        if L2_vals[0] == 0 and L2_vals[1] == 0:
            locus.append((z1,z2))
    return locus


# locus in depth 3 is the same as in depth 2
realquad_integral_depth3_locus = realquad_integral_depth2_locus



def realquad_integral_depth4_locus(p,prec,c41,c42):
    """
    Compute the depth-4 Chabauty—Kim locus X(O_K ⊗ ℤₚ)_{∅,PL,4}
    for K real quadratic and S = ∅.

    The equations in depth 4 involve p-adic coefficients c_{4,1} and c_{4,2}.
    They can be computed from known solutions using 
    ``realquad_integral_depth4_coeffs_from_known_sol``.
    They only case where there are actual integral points is K = ℚ(√5).
    The coefficients in this case can be computed via ``Qsqrt5_integral_coeffs``.
    For K = ℚ(√2) the coefficients can be computed via ``Qsqrt2_integral_coeffs``.

    Equations:
        log(z₁) + log(z₂) = 0
        Li₁(z₁) + Li₂(z₂) = 0
        L₂(z₁) = 0,  L₂(z₂) = 0
        L₄(z₁) + L₄(z₂) = c_{4,1} log(z₁)(L₃(z₁) - L₃(z₂))
        L₄(z₁) - L₄(z₂) = c_{4,2} log(z₁)(L₃(z₁) + L₃(z₂))

    INPUT:
        - ``p`` --  a prime
        - ``prec`` -- p-adic precision
        - ``c41`` -- the p-adic coefficient in the first depth-4 equation
        - ``c42`` -- the p-adic coefficient in the second depth-4 equation
    
    OUTPUT: the list of pairs (z1,z2) in X(ℤₚ) × X(ℤₚ) in the locus

    """

    # original (slow, uses Ln_functions which recomputes polylog each time):
    # _,_,L3,L4 = Ln_functions(4,p,prec)
    # locus = []
    # for (z1,z2) in realquad_integral_depth2_locus(p,prec):
    #     if L4(z1)+L4(z2) == c41*log(z1)*(L3(z1)-L3(z2)) and L4(z1)-L4(z2) == c42*log(z1)*(L3(z1)+L3(z2)):
    #         locus.append((z1,z2))
    # return locus

    # optimized: precompute L3, L4 power series per residue disc
    Kp = Qp(p,prec)
    Ln_series = precompute_Ln_series(4,p,prec)
    L3_series = Ln_series[3]
    L4_series = Ln_series[4]
    locus = []
    for (z1,z2) in realquad_integral_depth2_locus(p,prec):
        zs = [z1,z2]
        residues = [lift(z)%p for z in zs]
        ζs = [Kp.teichmuller(z) for z in zs]
        L3_vals = [eval_poly(L3_series[residues[i]], (zs[i]-ζs[i])/p).add_bigoh(prec) for i in range(2)]
        L4_vals = [eval_poly(L4_series[residues[i]], (zs[i]-ζs[i])/p).add_bigoh(prec) for i in range(2)]
        if L4_vals[0]+L4_vals[1] == c41*log(z1)*(L3_vals[0]-L3_vals[1]) and L4_vals[0]-L4_vals[1] == c42*log(z1)*(L3_vals[0]+L3_vals[1]):
            locus.append((z1,z2))
    return locus



#------------ computing coefficients -----------------

def realquad_integral_depth4_coeffs_from_known_sol(z1,z2):
    """
    Computes the coefficients c_{4,1} and c_{4,2} in the depth 4 equations
    for X(O_K ⊗ ℤₚ)_{S,PL,4} for K real quadratic, S=∅. 
    The coefficients are used as input for ``realquad_integral_depth4_locus``.
    This requires a known solution, which is only available in the case K = ℚ(√5),
    see Lemma 9.7 of [LL26].

    The equations are:
        L₄(z₁) + L₄(z₂) = c_{4,1} log(z₁)(L₃(z₁) - L₃(z₂))
        L₄(z₁) - L₄(z₂) = c_{4,2} log(z₁)(L₃(z₁) + L₃(z₂))

    INPUT:
        - ``z1,z2`` - p-adic numbers such that (z₁,z₂) satisfies the equations
    
    OUTPUT: the pair ``(c_{4,1},c_{4,2})`` of p-adic coefficients

    """

    p = parent(z1).prime()
    prec = z1.precision_absolute()
    _,L2,L3,L4 = Ln_functions(4,p,prec)
    c41 = (L4(z1) + L4(z2))/(log(z1)*(L3(z1) - L3(z2)))
    c42 = (L4(z1) - L4(z2))/(log(z1)*(L3(z1) + L3(z2)))
    return c41, c42


def Qsqrt5_integral_coeffs(p,prec):
    """
    Compute the coefficients c_{4,1},c_{4,2} in the depth-4 equations
    for X(O_K ⊗ ℤₚ)_{S,PL,4} for K = ℚ(√5), S=∅. 
    These are needed as input for ``realquad_integral_depth4_locus``.

    The coefficients are computed using ``realquad_integral_depth4_coeffs_from_known_sol``
    with the known solution ((-1+√5)/2, (-1-√5)/2)).

    INPUT:
        - ``p`` --  a prime
        - ``prec`` -- p-adic precision
    
    OUTPUT: the pair of p-adic coefficients (c_{4,1},c_{4,2})
    
    """

    if p%5 != 1 and p%5 != 4:
        raise ValueError("p must be ±1 mod 5")
    Kp = Qp(p,prec)
    sqrt5 = sqrt(Kp(5))
    z1,z2 = (-1+sqrt5)/2, (-1-sqrt5)/2
    return realquad_integral_depth4_coeffs_from_known_sol(z1,z2)


def check_Qsqrt5_period_conjecture(p,prec=10):
    """
    Confirm that c_{σ₃}, c_{χ₃} ≠ 0 in ℚₚ by checking that L₃(z) + L₃(σz) and
    L₃(z) - L₃(σz) are nonzero on the integral point (-1+√5)/2. 
    This uses Lemma 9.7 of [LL26].

    INPUT:
        - ``p`` - a prime which is ±1 mod 5
        - ``prec`` - p-adic precision (default: 10)
    
    OUTPUT: True or False

    """

    if p%5 != 1 and p%5 != 4:
        raise ValueError("p must be ±1 mod 5")
    Kp = Qp(p,prec)
    sqrt5 = sqrt(Kp(5))
    _,_,L3 = Ln_functions(3,p,prec)
    z1,z2 = (-1+sqrt5)/2, (-1-sqrt5)/2
    L3z1 = L3(z1)
    L3z2 = L3(z2)
    return (L3z1 + L3z2 != 0 and L3z1 - L3z2 != 0)


def Qsqrt2_integral_coeffs(p,prec):
    """
    Compute the coefficients c_{4,1},c_{4,2} in the depth-4 equations
    for X(O_K ⊗ ℤₚ)_{S,PL,4} for K = ℚ(√2), S=∅. 
    These are needed as input for ``realquad_integral_depth4_locus``.

    The coefficients appear also in the equations for the (1)-refined depth-4 locus
    for the larger set S' = {(√2)} and can be computed via ``Qsqrt2_depth4_refined_1_coeffs``.

    INPUT:
        - ``p`` --  a prime
        - ``prec`` -- p-adic precision
    
    OUTPUT: the list of p-adic coefficients [c_{4,1},c_{4,2}]
    
    """

    c42,c48,c44,c49 = Qsqrt2_depth4_refined_1_coeffs(p,prec)
    return c42,c44



############# K real quadratic, S Galois-stable of size 1 #################

# Equations for the Chabauty—Kim loci X(O_K ⊗ ℤₚ)_{S,PL,n} for 1 ≤ n ≤ 4 are derived
# in Theorem 9.9 of [LL26].

def realquad_stable_depth2_locus(p, prec, c2, Parallel=False):
    """
    Compute the depth-2 Chabauty—Kim locus X(O_K ⊗ ℤₚ)_{S,2}
    for K real quadratic, S Galois-stable of size 1.

    One of the equations in depth 2 involves a p-adic coefficient c₂.
    It can be computed from a known solution using
    ``realquad_stable_depth2_coeff_from_known_sol``.
    In the case K = ℚ(√2), S = {(√2)} one can use ``Qsqrt2_depth2_coeff``.

    Equations:
        L₂(z₁) + L₂(z₂) = 0
        2L₂(z₁) + c₂(log(z₁) Li₁(z₂) - log(z₂) Li₁(z₁)) = 0

    INPUT:
        - ``p`` --  a prime
        - ``prec`` -- p-adic precision
        - ``c2`` -- the p-adic coefficient in the depth-2 equations
        - ``Parallel`` -- (default: ``False``) if ``True``, distribute the
          inner double loop over all available CPUs using sage's
          ``@parallel`` decorator. When parallel, ``Zp2roots`` is called
          with ``prec1=6`` (instead of the default 4) to compensate for
          independent lifting precision.

    OUTPUT: the list of pairs (z1,z2) in X(ℤₚ) × X(ℤₚ) in the locus

    """

    log_series, L1_series, L2_series = precompute_Ln_series(2, p, prec)
    _,L2 = Ln_functions(2,p,prec)
    Kp = Qp(p,prec)
    R = PolynomialRing(Kp,'t1,t2')
    t1,t2 = R.gens()
    k0 = _find_k0(p,2,prec)
    coeff_prec = min(prec, prec + c2.valuation())
    if not Parallel:
        pairs = []
        for r1 in range(2,p):
            ζ1 = Kp.teichmuller(r1)
            for r2 in range(2,p):
                ζ2 = Kp.teichmuller(r2)
                f_series = L2_series[r1](t1) + L2_series[r2](t2)
                g_series = 2*L2_series[r1](t1) + c2*(log_series[r1](t1)*L1_series[r2](t2) - log_series[r2](t2)*L1_series[r1](t1))
                coeff_prec = min(prec,prec+c2.valuation())
                L,double_roots = Zp2roots(f_series,g_series,coeff_prec)
                if double_roots:
                    raise PrecisionError("Hensel lifting failed: functions have a double root or precision is too low")    
                pairs += [(ζ1+p*s1,ζ2+p*s2) for (s1,s2) in L]
        return pairs

    # —— parallel path: distribute inner loop over all CPUs, prec1=6 ——
    import os
    @parallel(ncpus=os.cpu_count())
    def _solve_pair(r1, r2):
        ζ1 = Kp.teichmuller(r1)
        ζ2 = Kp.teichmuller(r2)
        f_series = L2_series[r1](t1) + L2_series[r2](t2)
        g_series = 2*L2_series[r1](t1) + c2*(log_series[r1](t1)*L1_series[r2](t2) - log_series[r2](t2)*L1_series[r1](t1))
        L, double_roots = Zp2roots(f_series, g_series, coeff_prec, prec1=6)
        return (ζ1, ζ2, L, double_roots)

    pairs = []
    tasks = [(r1, r2) for r1 in range(2, p) for r2 in range(2, p)]
    for _, (ζ1, ζ2, L, double_roots) in _solve_pair(tasks):
        if double_roots:
            raise PrecisionError("Hensel lifting failed: functions have a double root or precision is too low")
        pairs += [(ζ1+p*s1, ζ2+p*s2) for (s1, s2) in L]
    return pairs


def realquad_stable_depth4_locus(p, prec, c2, c4, depth2_locus=None, Parallel=False):
    """
    Compute the depth-4 Chabauty—Kim locus X(O_K ⊗ ℤₚ)_{S,PL,4}
    for K real quadratic and S Galois-stable of size 1.

    Equations:
        L₂(z₁) + L₂(z₂) = 0
        2L₂(z₁) + c₂(log(z₁) Li₁(z₂) - log(z₂) Li₁(z₁)) = 0
        2L₄(z₁) + 2L₄(z₂) = c₄₁ (log(z₁)+log(z₂)) (L₃(z₁)+L₃(z₂))
                          + c₄₂ (log(z₁)-log(z₂)) (L₃(z₁)-L₃(z₂))
                          + c₄₃ (log(z₁)²-log(z₂)²) L₂(z₁)
        2L₄(z₁) - 2L₄(z₂) = c₄₄ (log(z₁)-log(z₂)) (L₃(z₁)+L₃(z₂))
                          + c₄₅ (log(z₁)+log(z₂)) (L₃(z₁)-L₃(z₂))
                          + c₄₆ (log(z₁)-log(z₂))² L₂(z₁)
                          + c₄₇ (log(z₁)+log(z₂))² L₂(z₁)

    The equations involve coefficients c₂ and c_{4,1},...,c_{4,7}.
    They can be computed from suitable known solutions using
    ``realquad_stable_depth2_coeff_from_known_sol`` (for c₂),
    ``realquad_stable_depth4_coeffs_from_known_sols_1`` (for c_{4,1},c_{4,2},c_{4,3}),
    ``realquad_stable_depth4_coeffs_from_known_sols_2`` (for c_{4,4},...,c_{4,7}).

    In the case K = ℚ(√2), S = {(√2)} one can directly use
    ``Qsqrt2_depth2_coeff`` and ``Qsqrt2_depth4_coeffs``.

    INPUT:
        - ``p`` --  a prime
        - ``prec`` -- p-adic precision
        - ``c2`` -- the p-adic coefficient in the depth-2 equation
        - ``c4`` -- the list of p-adic coefficients c_{4,1},...,c_{4,7}
                    in the depth-4 equations
        - ``depth2_locus`` -- (default: ``None``) if provided, this list of
                    pairs ``(z1, z2)`` is used directly as the starting locus
                    for the depth-4 check, skipping the (expensive) internal
                    call to ``realquad_stable_depth2_locus(p, prec, c2)``.
                    Useful when the same ``c2`` is reused for both
                    ``realquad_stable_depth2_locus`` and
                    ``realquad_stable_depth4_locus``.
        - ``Parallel`` -- (default: ``False``) has two effects:
                    (1) when ``depth2_locus`` is ``None``, it is forwarded to
                    the internal fallback ``realquad_stable_depth2_locus(p, prec, c2, Parallel=Parallel)``;
                    (2) it distributes the per-pair depth-4 check loop over
                    all available CPUs using sage's ``@parallel`` decorator.
                    Effect (1) is ignored if ``depth2_locus`` is provided.

    OUTPUT: the list of pairs (z1,z2) in X(ℤₚ) × X(ℤₚ) satisfying the equations

    """

    if depth2_locus is None:
        depth2_locus = realquad_stable_depth2_locus(p, prec, c2, Parallel=Parallel)
    L1,L2,L3,L4 = Ln_functions(4,p,prec)

    def _check(z1, z2):
        logz1 = log(z1); logz2 = log(z2)
        L2z1 = L2(z1)
        L3z1 = L3(z1); L3z2 = L3(z2)
        L4z1 = L4(z1); L4z2 = L4(z2)
        eq1_holds = 2*L4z1+2*L4z2 == \
              c4[0]*(logz1+logz2)*(L3z1+L3z2) \
            + c4[1]*(logz1-logz2)*(L3z1-L3z2) \
            + c4[2]*(logz1^2-logz2^2)*L2z1
        if not eq1_holds:
            return None
        eq2_holds = 2*L4z1-2*L4z2 == \
              c4[3]*(logz1-logz2)*(L3z1+L3z2) \
            + c4[4]*(logz1+logz2)*(L3z1-L3z2) \
            + c4[5]*(logz1-logz2)^2*L2z1 \
            + c4[6]*(logz1+logz2)^2*L2z1
        return (z1, z2) if eq2_holds else None

    if not Parallel:
        return [r for r in (_check(z1, z2) for (z1, z2) in depth2_locus) if r is not None]

    import os
    @parallel(ncpus=os.cpu_count())
    def _check_par(z1, z2):
        return _check(z1, z2)
    return [r for _, r in _check_par([(z1, z2) for (z1, z2) in depth2_locus]) if r is not None]



#------------ refined CK loci -----------------

# Equations for the refined Chabauty—Kim loci X(O_K ⊗ ℤₚ)_{S,PL,n}^{(1)} for 1 ≤ n ≤ 4 are derived
# in Theorem 9.12 of [LL26].

def realquad_stable_depth2_locus_refined_1(p, prec, c2, Parallel=False):
    """
    Compute the depth-2 refined Chabauty—Kim locus X(O_K ⊗ ℤₚ)_{S,2}^{(1)}
    for K real quadratic, S Galois-stable of size 1.

    Equations:
        log(z₁) + log(z₂) = 0
        L₂(z₁) + L₂(z₂) = 0
        2L₂(z₁) + c₂(log(z₁) Li₁(z₂) - log(z₂) Li₁(z₁)) = 0

    The p-adic coefficient c₂ can be computed from a known solution using
    ``realquad_stable_depth2_coeff_from_known_sol``.
    In the case K = ℚ(√2), S = {(√2)} one can use ``Qsqrt2_depth2_coeff``.

    INPUT:
        - ``p`` --  a prime
        - ``prec`` -- p-adic precision
        - ``c2`` -- the p-adic coefficient in the depth-2 equation
        - ``Parallel`` -- (default: ``False``) if ``True``, distribute the
            inner double loop over all available CPUs using sage's
            ``@parallel`` decorator.

    OUTPUT: the list of pairs (z1,z2) in X(ℤₚ) × X(ℤₚ) in the locus

    """

    log_series, L1_series, L2_series = precompute_Ln_series(2, p, prec)
    _,L2 = Ln_functions(2,p,prec)
    Kp = Qp(p,prec)
    t = PolynomialRing(Kp,'t').gen()
    k0 = _find_k0(p,2,prec)

    def _check(r, ζmodp):
        ζr = Kp.teichmuller(r)
        ζ = Kp.teichmuller(ζmodp)
        log_z_minus_zeta_series = log(ζr - ζ) + log_series[1](t/(ζr - ζ))
        F_series = 2*L2_series[r] + c2*(log_series[r]*(log_series[r] - log_z_minus_zeta_series + L1_series[r])).truncate(k0)
        series_prec = min(prec, prec + c2.valuation())
        roots = Zproots(F_series, series_prec)
        return [(ζr + p*t0, ζ/(ζr + p*t0)) for t0 in roots if L2(ζr + p*t0) + L2(ζ/(ζr + p*t0)) == 0]

    pairs = []
    if not Parallel:
        for r in range(2, p):
            for ζmodp in range(1, p):
                if ζmodp == r:
                    continue
                pairs += _check(r, ζmodp)
        return pairs

    import os
    @parallel(ncpus=os.cpu_count())
    def _check_par(r, ζmodp):
        return _check(r, ζmodp)
    for _, result in _check_par([(r, ζmodp) for r in range(2, p) for ζmodp in range(1, p) if ζmodp != r]):
        pairs += result
    return pairs


def realquad_stable_depth2_locus_refined_0(p, prec, c2, Parallel=False):
    """
    Compute the depth-2 refined Chabauty—Kim locus X(O_K ⊗ ℤₚ)_{S,2}^{(0)}
    for K real quadratic, S Galois-stable of size 1.

    This is obtained from ``realquad_stable_depth2_locus_refined_1`` by
    applying z ↦ 1-z.

    INPUT:
        - ``p`` --  a prime
        - ``prec`` -- p-adic precision
        - ``c2`` -- the p-adic coefficient in the depth-2 equation
        - ``Parallel`` -- (default: ``False``) forwarded to the internal
            call to ``realquad_stable_depth2_locus_refined_1``.

    """

    locus1 = realquad_stable_depth2_locus_refined_1(p, prec, c2, Parallel=Parallel)
    return [(1-z1,1-z2) for (z1,z2) in locus1]


def realquad_stable_depth2_locus_refined_infty(p, prec, c2, Parallel=False):
    """
    Compute the depth-2 refined Chabauty—Kim locus X(O_K ⊗ ℤₚ)_{S,2}^{(∞)}
    for K real quadratic, S Galois-stable of size 1.

    This is obtained from ``realquad_stable_depth2_locus_refined_1`` by
    applying z ↦ 1/(1-z).

    INPUT:
        - ``p`` --  a prime
        - ``prec`` -- p-adic precision
        - ``c2`` -- the p-adic coefficient in the depth-2 equation
        - ``Parallel`` -- (default: ``False``) forwarded to the internal
            call to ``realquad_stable_depth2_locus_refined_1``.

    """

    locus1 = realquad_stable_depth2_locus_refined_1(p, prec, c2, Parallel=Parallel)
    return [(1/(1-z1),1/(1-z2)) for (z1,z2) in locus1]


def realquad_stable_depth2_locus_refined(p, prec, c2, Parallel=False):
    """
    Compute the depth-2 refined Chabauty—Kim locus X(O_K ⊗ ℤₚ)_{S,2}^{min}
    for K real quadratic, S Galois-stable of size 1.

    It is the union of the refined loci for the refinement conditions (0),(1),(∞).
    It is computed from the (1)-refined locus by taking the closure under the operations
    z ↦ 1-z and z ↦ 1/(1-z).

    The equations in depth 2 involve a p-adic coefficient c₂.
    In the case K = ℚ(√2), S = {(√2)} it can be computed using ``Qsqrt2_depth2_coeff``.

    INPUT:
        - ``p`` --  a prime
        - ``prec`` -- p-adic precision
        - ``c2`` -- the p-adic coefficient in the depth-2 equations
        - ``Parallel`` -- (default: ``False``) forwarded to the internal
            call to ``realquad_stable_depth2_locus_refined_1``.

    OUTPUT: the list of pairs (z1,z2) in X(ℤₚ) × X(ℤₚ) in the locus

    """

    locus_1 = realquad_stable_depth2_locus_refined_1(p, prec, c2, Parallel=Parallel)
    pairs = []
    for (z1,z2) in locus_1:
        for (w1,w2) in [(z1,z2), (1-z1,1-z2), (1/(1-z1),1/(1-z2))]:
            if (w1,w2) not in pairs:
                pairs.append((w1,w2))
    return pairs



def realquad_stable_depth4_locus_refined_1(p,prec,c2,c4):
    """
    Compute the depth-4 polylogarithmic refined Chabauty—Kim locus 
    X(O_K ⊗ ℤₚ)_{S,PL,4}^{(1)} for K real quadratic and S Galois-stable 
    of size 1.

    Equations:
        log(z₁) + log(z₂) = 0
        L₂(z₁) + L₂(z₂) = 0
        2L₂(z₁) + c₂(log(z₁) Li₁(z₂) - log(z₂) Li₁(z₁)) = 0
        L₄(z₁) + L₄(z₂) = c₄₂ log(z₁) (L₃(z₁) - L₃(z₂)) + c₄₈ log(z₁)^2 L₂(z₁)
        L₄(z₁) - L₄(z₂) = c₄₄ log(z₁) (L₃(z₁) + L₃(z₂)) + c₄₉ log(z₁)^2 L₂(z₁)

    The p-adic coefficients c₂, c₄₂, c₄₈, c₄₄, c₄₉ can be computed from known 
    solutions using ``realquad_stable_depth2_coeffs_from_known_sol``,
    ``realquad_stable_depth4_refined_1_coeffs_from_known_sols_1`` and
    ``realquad_stable_depth4_refined_1_coeffs_from_known_sols_2``.

    In the case K = ℚ(√2), S = {(√2)} one can use ``Qsqrt2_depth2_coeff`` and
    ``Qsqrt2_stable_depth4_refined_coeffs``.
    
    INPUT:
        - ``p`` --  a prime
        - ``prec`` -- p-adic precision
        - ``c2`` -- the p-adic coefficient in the depth-2 equation
        - ``c4`` -- the list [c42,c48,c44,c49] of coefficients in the 
            depth-4 equations
    
    OUTPUT: the list of pairs (z1,z2) in X(ℤₚ) × X(ℤₚ) satisfying the equations
        
    """

    _,L2,L3,L4 = Ln_functions(4,p,prec)
    locus = []
    for (z1,z2) in realquad_stable_depth2_locus_refined_1(p,prec,c2):
        eq1_holds = (L4(z1)+L4(z2) == c4[0]*log(z1)*(L3(z1)-L3(z2)) + c4[1]*log(z1)^2*L2(z1))
        if not eq1_holds:
            continue
        eq2_holds = (L4(z1)-L4(z2) == c4[2]*log(z1)*(L3(z1)+L3(z2)) + c4[3]*log(z1)^2*L2(z1))
        if eq2_holds:
            locus.append((z1,z2))
    return locus



#------------ computing coefficients -----------------


def realquad_stable_depth2_coeff_from_known_sol(z1,z2):
    """
    Compute the coefficient c₂ in the depth-2 equation 
        2L₂(z₁) + c₂(log(z₁) Li₁(z₂) - log(z₂) Li₁(z₁)) = 0.
    for X(O_K ⊗ ℤₚ)_{S,2} for K real quadratic and S Galois-stable of size 1.
    The coefficient is needed as input for the functions 
    ``realquad_stable_depth2_locus`` and ``realquad_stable_depth4_locus``.

    If one knows a solution (z₁,z₂) with (log(z₁) Li₁(z₂) - log(z₂) Li₁(z₁)) ≠ 0,
    one can solve for c₂, see Lemma 9.10(a) of [LL26].

    INPUT:
        - ``z1,z2`` - p-adic numbers such that (z₁,z₂) satisfies the equations
    
    OUTPUT: the p-adic coefficient ``c2``
      
    """

    p = parent(z1).prime()
    prec = z1.precision_absolute()
    L1,L2 = Ln_functions(2,p,prec)
    return -2*L2(z1)/(log(z1)*L1(z2) - log(z2)*L1(z1))


def Qsqrt2_depth2_coeff(p,prec):
    """
    The p-adic coefficient c₂ appearing in the depth 2 equation for the Chabauty—Kim 
    locus X(O_K ⊗ ℤₚ)_{S,2}, where K = ℚ(√2), S = {(√2)}.
    The prime p must be ±1 mod 8.

    The coefficients are computed via ``realquad_stable_depth2_coeff_from_known_sol``
    using the known solution (√2,-√2).

    INPUT:
        - ``p`` --  a prime congruent to ±1 mod 8
        - ``prec`` -- p-adic precision
    
    OUTPUT: the coefficient ``c2`` for the depth 2 equation

    """

    if p%8 != 1 and p%8 != 7:
        raise ValueError("p must be ±1 mod 8")
    Kp = Qp(p,prec)
    sqrt2 = sqrt(Kp(2))
    return realquad_stable_depth2_coeff_from_known_sol(sqrt2, -sqrt2)


def realquad_stable_depth4_coeffs_from_known_sols_1(sols):
    """
    Compute the coefficients c_{4,1}, c_{4,2}, c_{4,3} in the first depth-4 function
    for K real quadratic and S Galois-stable of size 1.
    The coefficients form part of the input of ``realquad_stable_depth4_locus``.

    Each known solution (z₁,z₂) gives a linear equation for the coefficients.
    We need three known solutions for which the 3x3 matrix describing the
    linear system of equations is invertible, see Lemma 9.10(b) in [LL26].

    INPUT:
        - ``sols`` - a list of three pairs (z1,z2) of p-adic numbers
    
    OUTPUT: the tuple of p-adic coefficients (c_{4,1}, c_{4,2}, c_{4,3})

    """

    p = parent(sols[0][0]).prime()
    prec = sols[0][0].precision_absolute()
    L1,L2,L3,L4 = Ln_functions(4,p,prec)
    M = matrix([
        (log(z1)+log(z2))*(L3(z1)+L3(z2)), 
        (log(z1)-log(z2))*(L3(z1)-L3(z2)), 
        (log(z1)^2-log(z2)^2)*L2(z1)]
        for (z1,z2) in sols)
    rhs_vector = vector([2*L4(z1) + 2*L4(z2) for (z1,z2) in sols])
    if M.determinant() == 0:
        raise ValueError("Cannot determine coefficients: matrix not invertible")
    coeffs = M.solve_right(rhs_vector)
    return tuple(coeffs)


def realquad_stable_depth4_coeffs_from_known_sols_2(sols):
    """
    Compute the coefficients c_{4,4},...,c_{4,7} in the second depth-4 function
    for K real quadratic and S Galois-stable of size 1.
    The coefficients form part of the input of ``realquad_stable_depth4_locus``.

    Each known solution (z₁,z₂) gives a linear equation for the coefficients.
    We need four known solutions for which the 4x4 matrix describing the
    linear system of equations is invertible, see Lemma 9.10(c) in [LL26].

    INPUT:
        - ``sols`` - a list of four pairs (z1,z2) of p-adic numbers
    
    OUTPUT: the tuple of p-adic coefficients (c_{4,4},...,c_{4,7})

    """

    p = parent(sols[0][0]).prime()
    prec = sols[0][0].precision_absolute()
    L1,L2,L3,L4 = Ln_functions(4,p,prec)
    M = matrix([
        (log(z1)-log(z2))*(L3(z1)+L3(z2)), 
        (log(z1)+log(z2))*(L3(z1)-L3(z2)), 
        (log(z1)-log(z2))^2*L2(z1), 
        (log(z1)+log(z2))^2*L2(z1)]
        for (z1,z2) in sols)
    rhs_vector = vector([2*L4(z1) - 2*L4(z2) for (z1,z2) in sols])
    if M.determinant() == 0:
        raise ValueError("Cannot determine coefficients: matrix not invertible")
    coeffs = M.solve_right(rhs_vector)
    return tuple(coeffs)


def Qsqrt2_depth4_coeffs(p,prec):
    """
    Compute the coefficients c_{4,1},...,c_{4,7} in the depth-4 equations
    for X(O_K ⊗ ℤₚ)_{S,PL,4} for K = ℚ(√2), S={(√2)}. 
    These are needed as input for ``realquad_stable_depth4_locus``.

    The coefficients are computed using ``realquad_stable_depth4_coeffs_from_known_sols_1``
    and ``realquad_stable_depth4_coeffs_from_known_sols_2`` with the known solutions
    {2, -1+√2, 2-√2} and {1-√2, 2+√2, -2+2√2, √2/2}.

    INPUT:
        - ``p`` --  a prime
        - ``prec`` -- p-adic precision
    
    OUTPUT: the tuple of p-adic coefficients (c_{4,1},...,c_{4,7})
    
    """

    if p%8 != 1 and p%8 != 7:
        raise ValueError("p must be ±1 mod 8")
    Kp = Qp(p,prec)
    sqrt2 = sqrt(Kp(2))
    sols1 = [(Kp(2),Kp(2)), (-1+sqrt2,-1-sqrt2), (2-sqrt2,2+sqrt2)]
    sols2 = [(1-sqrt2,1+sqrt2), (2+sqrt2,2-sqrt2), (-2+2*sqrt2,-2-2*sqrt2), (sqrt2/2,-sqrt2/2)]
    coeffs1 = realquad_stable_depth4_coeffs_from_known_sols_1(sols1)
    coeffs2 = realquad_stable_depth4_coeffs_from_known_sols_2(sols2)
    return coeffs1 + coeffs2


def realquad_stable_depth4_refined_1_coeffs_from_known_sols_1(sols):
    """
    Compute the coefficients c_{4,2}, c_{4,8} in the first depth-4 function
    for X(O_K ⊗ ℤₚ)_{S,PL,4}^{(1)} for K real quadratic and S Galois-stable of size 1.
    The coefficients form part of the input of ``realquad_stable_depth4_locus_refined_1``.

    The equation is
        L₄(z₁) + L₄(z₂) = c₄₂ log(z₁) (L₃(z₁) - L₃(z₂)) + c₄₈ log(z₁)^2 L₂(z₁).

    Each known solution (z₁,z₂) gives a linear equation for the coefficients.
    We need two known solutions for which the 2x2 matrix describing the
    linear system of equations is invertible.

    INPUT:
        - ``sols`` - a list of two pairs (z1,z2) of p-adic numbers
    
    OUTPUT: the pair of p-adic coefficients (c_{4,2}, c_{4,8})

    """

    p = parent(sols[0][0]).prime()
    prec = sols[0][0].precision_absolute()
    L1,L2,L3,L4 = Ln_functions(4,p,prec)
    M = matrix([log(z1)*(L3(z1)-L3(z2)), log(z1)^2*L2(z1)] for (z1,z2) in sols)
    rhs_vector = vector([L4(z1) + L4(z2) for (z1,z2) in sols])
    if M.determinant() == 0:
        raise ValueError("Cannot determine coefficients: matrix not invertible")
    coeffs = M.solve_right(rhs_vector)
    return tuple(coeffs)


def realquad_stable_depth4_refined_1_coeffs_from_known_sols_2(sols):
    """
    Compute the coefficients c_{4,4}, c_{4,9} in the second depth-4 function
    for X(O_K ⊗ ℤₚ)_{S,PL,4}^{(1)} for K real quadratic and S Galois-stable of size 1.
    The coefficients form part of the input of ``realquad_stable_depth4_locus_refined_1``.

    The equation is
        L₄(z₁) - L₄(z₂) = c₄₄ log(z₁) (L₃(z₁) + L₃(z₂)) + c₄₉ log(z₁)^2 L₂(z₁).

    Each known solution (z₁,z₂) gives a linear equation for the coefficients.
    We need two known solutions for which the 2x2 matrix describing the
    linear system of equations is invertible.

    INPUT:
        - ``sols`` - a list of two pairs (z1,z2) of p-adic numbers
    
    OUTPUT: the pair of p-adic coefficients (c_{4,4}, c_{4,9})

    """

    p = parent(sols[0][0]).prime()
    prec = sols[0][0].precision_absolute()
    L1,L2,L3,L4 = Ln_functions(4,p,prec)
    M = matrix([log(z1)*(L3(z1)+L3(z2)), log(z1)^2*L2(z1)] for (z1,z2) in sols)
    rhs_vector = vector([L4(z1) - L4(z2) for (z1,z2) in sols])
    if M.determinant() == 0:
        raise ValueError("Cannot determine coefficients: matrix not invertible")
    coeffs = M.solve_right(rhs_vector)
    return tuple(coeffs)


def Qsqrt2_depth4_refined_1_coeffs(p,prec):
    """
    Compute the coefficients c_{4,2},c_{4,8},c_{4,4},c_{4,9} in the depth-4 equations
    for X(O_K ⊗ ℤₚ)_{S,PL,4}^{(1)} for K = ℚ(√2), S={(√2)}. 
    These are needed as input for ``realquad_stable_depth4_locus_refined_1``.

    The coefficients are computed using 
    ``realquad_stable_depth4_refined_1_coeffs_from_known_sols_1`` and
    ``realquad_stable_depth4_refined_1_coeffs_from_known_sols_2`` with 
    the known solutions {1+√2, 1-√2} and {1+√2, -3+2√2}.

    INPUT:
        - ``p`` --  a prime
        - ``prec`` -- p-adic precision
    
    OUTPUT: the tuple of p-adic coefficients (c42, c48, c44, c49)
    
    """

    if p%8 != 1 and p%8 != 7:
        raise ValueError("p must be ±1 mod 8")
    Kp = Qp(p,prec)
    sqrt2 = sqrt(Kp(2))
    sols1 = [(1+sqrt2,1-sqrt2), (1-sqrt2,1+sqrt2)]
    sols2 = [(1+sqrt2,1-sqrt2), (-3+2*sqrt2,-3-2*sqrt2)]
    coeffs1 = realquad_stable_depth4_refined_1_coeffs_from_known_sols_1(sols1)
    coeffs2 = realquad_stable_depth4_refined_1_coeffs_from_known_sols_2(sols2)
    return coeffs1 + coeffs2





############# K = ℚ(ζ₈), S empty #################

def Qzeta8_integral_depth1_locus(p,prec):
    """
    Compute the depth-1 Chabauty—Kim locus X(O_K ⊗ ℤₚ)_{S,1} for
    K = ℚ(ζ₈), S = ∅.

    Equations:
        log(z₁) = log(z₂) = -log(z₃) = -log(z₄)
        Li₁(z₁) = Li₁(z₂) = -Li₁(z₃) = -Li₁(z₄)
    
    Solutions are ((1-η)/(ζ-η), ζ (1-η)/(ζ-η), (1-ω)/(θ-ω), θ (1-ω)/(θ-ω))
    where ζ,η,θ,ω ≠ 1 are roots of unity with ζ ≠ η and θ ≠ ω such that
        z₁z₃ = ((1-η)(1-ω))/((ζ-η)(θ-ω)) and 
        (1-z₁)(1-z₃) = ((1-ζ)(1-θ))/((ζ-η)(θ-ω))
    are also roots of unity.

    """

    if p%8 != 1:
        raise ValueError("p must be 1 mod 8 to split completely in ℚ(ζ₈)")

    Kp = Qp(p,prec)
    ζ0 = Kp.primitive_root_of_unity(p-1)
    roots_of_unity = [ζ0^i for i in range(p-1)]
    locus = []
    for i in range(1,p-1):
        ζ = roots_of_unity[i]
        for j in range(1,p-1):
            if i==j:
                continue
            η = roots_of_unity[j]
            z1 = (1-η)/(ζ-η)
            z2 = ζ*z1
            for k in range(1,p-1):
                θ = roots_of_unity[k]
                for l in range(1,p-1):
                    if k==l:
                        continue
                    ω = roots_of_unity[l]
                    z3 = (1-ω)/(θ-ω)
                    z4 = θ*z3
                    if (z1*z3)^(p-1) == 1 and ((1-z1)*(1-z3))^(p-1) == 1:
                        locus.append((z1,z2,z3,z4))
    return locus


def Qzeta8_integral_depth2_locus(p,prec):
    """
    Compute the depth-2 Chabauty—Kim locus X(O_K ⊗ ℤₚ)_{S,2} for
    K = ℚ(ζ₈), S = ∅.

    Equations:
        log(z₁) = log(z₂) = -log(z₃) = -log(z₄)
        Li₁(z₁) = Li₁(z₂) = -Li₁(z₃) = -Li₁(z₄)
        L₂(z₁) + L₂(z₂) = 0
        L₂(z₃) + L₂(z₄) = 0

    """

    if p%8 != 1:
        raise ValueError("p must be 1 mod 8 to split completely in ℚ(ζ₈)")

    _,L2 = Ln_functions(2,p,prec)
    Kp = Qp(p,prec)
    ζ0 = Kp.primitive_root_of_unity(p-1)
    roots_of_unity = [ζ0^i for i in range(p-1)]
    locus = []
    for i in range(1,p-1):
        ζ = roots_of_unity[i]
        for j in range(1,p-1):
            if i==j:
                continue
            η = roots_of_unity[j]
            z1 = (1-η)/(ζ-η)
            z2 = ζ*z1
            if L2(z1) + L2(z2) != 0:
                continue
            for k in range(1,p-1):
                θ = roots_of_unity[k]
                for l in range(1,p-1):
                    if k==l:
                        continue
                    ω = roots_of_unity[l]
                    z3 = (1-ω)/(θ-ω)
                    z4 = θ*z3
                    if (z1*z3)^(p-1) == 1 and ((1-z1)*(1-z3))^(p-1) == 1 and L2(z3) + L2(z4) != 0:
                        locus.append((z1,z2,z3,z4))
    return locus



############# K = ℚ(ζ₈), S = {(1-ζ₈)} #################

# Equations for the Chabauty—Kim loci X(O_K ⊗ ℤₚ)_{S,\PL,n} for 1 ≤ n ≤ 4
# are derived in Theorem 1.1 of [KLL26].

def Qzeta8_depth1_locus_off_off(p, prec, offdiag_pairs=None):
    """
    Compute the "off-off" part of the depth-1 Chabauty—Kim locus
    X(O_K ⊗ ℤₚ)_{S,1} for K = ℚ(ζ₈), S = {(1-ζ₈)}.

    This is the finite set of quadruples (z₁,z₂,z₃,z₄) where both
    (z₁,z₂) and (z₃,z₄) are off-diagonal depth-1 pairs for the imaginary
    quadratic subfield ℚ(i).

    INPUT:
        - ``p`` -- a prime
        - ``prec`` -- p-adic precision
        - ``offdiag_pairs`` -- (default: None) precomputed list from
            ``imagquad_stable_depth1_locus_offdiag``

    OUTPUT: the list of quadruples of p-adic numbers

    """

    if offdiag_pairs is None:
        offdiag_pairs = imagquad_stable_depth1_locus_offdiag(p, prec)
    return [(z1, z2, z3, z4) for (z1, z2) in offdiag_pairs for (z3, z4) in offdiag_pairs]


def _Qzeta8_precompute_series(p, prec):
    """
    Precompute per-residue power series and hash maps for the depth-2
    Chabauty—Kim locus computation for K = ℚ(ζ₈), S = {(1-ζ₈)}.

    This is shared by ``Qzeta8_depth2_locus_off_on`` and avoids redundant
    calls to ``compute_polylog_series``.

    INPUT:
        - ``p`` -- a prime
        - ``prec`` -- p-adic precision

    OUTPUT: a dict with keys ``k0``, ``zeta_list``, ``logseries_list``,
        ``L2_series_list``, ``Li1_series_list``, and (for two-variable
        solver compatibility) ``L2_series_list_T``, ``logseries_list_T``,
        ``Li1_series_list_T``, ``L2_series_list_S``, ``logseries_list_S``,
        ``Li1_series_list_S``

    """

    g, k0 = polylog_data(2, p, prec)

    # extra precision for series coefficients (matches notebook cell 7)
    δ = 1
    while p^(δ+1) < k0:
        δ += 1
    coeff_prec = prec + 2*δ
    L_series = Qp(p, coeff_prec)
    R = PolynomialRing(L_series, names='t')

    zeta_list = [0, 1]
    # use L_series for logseries (same as notebook: K = Qp(p, prec))
    K = Qp(p, prec)
    logseries_list = [R([0]), R([0] + [K((-(-p)^k/k)).add_bigoh(prec) for k in range(1, k0)])]
    L2_series_list = [R([0]), R([0])]
    Li1_series_list = [R([0]), R([0])]

    for residue in range(2, p):
        Li_series = compute_polylog_series(residue, 2, p, prec, g, k0)
        ζ = K.teichmuller(residue)
        logseries = R([0] + [(-(-p)^k/(k*ζ^k)).add_bigoh(prec) for k in range(1, k0)])
        L2_series = Li_series[2] - (1/2)*logseries*Li_series[1]
        zeta_list.append(ζ)
        logseries_list.append(logseries)
        L2_series_list.append(L2_series)
        Li1_series_list.append(Li_series[1])

    data = {
        'k0': k0,
        'zeta_list': zeta_list,
        'logseries_list': logseries_list,
        'L2_series_list': L2_series_list,
        'Li1_series_list': Li1_series_list,
    }
    return data


def _Qzeta8_build_sol_pair_data(p, prec):
    """
    Build the list of off-diagonal pairs with precomputed L₂ sums.

    INPUT:
        - ``p`` -- a prime
        - ``prec`` -- p-adic precision

    OUTPUT: a list of tuples ``(z1, z2, sum_L2, X1, Y1)`` where
        ``sum_L2 = L₂(z1)+L₂(z2)``, ``X1 = log(z1)``, ``Y1 = -log(1-z1)``

    """

    offdiag_pairs = imagquad_stable_depth1_locus_offdiag(p, prec)
    _, L2 = Ln_functions(2, p, prec)
    return [(z1, z2, L2(z1)+L2(z2), log(z1), -log(1-z1)) for z1, z2 in offdiag_pairs]


def Qzeta8_depth2_locus_on_on(p, prec, Parallel=False):
    """
    Compute the "on-on" part of the depth-2 Chabauty—Kim locus X(O_K ⊗ ℤₚ)_{S,2}
    for K = ℚ(ζ₈), S = {(1-ζ₈)}, i.e. the set of quadruples (z₁,z₂,z₃,z₄) in
    X(O_K ⊗ ℤₚ)_{S,2} such that z₁=z₂ and z₃=z₄.

    This is the set of quadruples (z,z,w,w) where (z,w) is in the depth-2
    Chabauty—Kim locus for K = ℚ(√2), S={(√2)}.

    The full locus is computed by ``Qzeta8_depth2_locus``.

    INPUT:
        - ``p`` -- a prime, must be ≡ 1 mod 8
        - ``prec`` -- p-adic precision
        - ``Parallel`` -- (default: False) if True, use parallel computation

    OUTPUT: the locus as a list of quadruples of p-adic numbers

    """

    # (z,z,w,w) with (z,w) in the locus for K = Q(√2), S={(√2)}
    c2 = Qsqrt2_depth2_coeff(p, prec)
    return [(z,z,w,w) for (z,w) in realquad_stable_depth2_locus(p, prec, c2, Parallel=Parallel)]


def Qzeta8_depth2_locus_off_on(p, prec, series_data=None, sol_pair_data=None, Parallel=False):
    """
    Compute the "off-on" part of the depth-2 Chabauty—Kim locus X(O_K ⊗ ℤₚ)_{S,2}
    for K = ℚ(ζ₈), S = {(1-ζ₈)}, i.e. the set of quadruples (z₁,z₂,z₃,z₄) in
    X(O_K ⊗ ℤₚ)_{S,2} such that z₁≠z₂ and z₃=z₄.

    Uses a hash-based approach: for each residue disc, find roots of L₂
    via ``Zproots`` once, then match against off-diagonal pairs via hash lookup.

    The full locus is computed by ``Qzeta8_depth2_locus``.

    INPUT:
        - ``p`` -- a prime, must be ≡ 1 mod 8
        - ``prec`` -- p-adic precision
        - ``series_data`` -- (default: None) precomputed series from
            ``_Qzeta8_precompute_series``; computed internally if None
        - ``sol_pair_data`` -- (default: None) precomputed list of
            ``(z1, z2, sum_L2, X1, Y1)`` tuples; computed internally if None
        - ``Parallel`` -- (default: False) if True, use parallel computation

    OUTPUT: the locus as a list of quadruples of p-adic numbers

    """

    if series_data is None:
        series_data = _Qzeta8_precompute_series(p, prec)

    k0 = series_data['k0']
    zeta_list = series_data['zeta_list']
    L2_series_list = series_data['L2_series_list']

    c2 = Qsqrt2_depth2_coeff(p, prec)
    cc = -c2
    _, L2 = Ln_functions(2, p, prec)

    if sol_pair_data is None:
        sol_pair_data = _Qzeta8_build_sol_pair_data(p, prec)

    sum_L2_map = defaultdict(list)
    for z1, z2, sum_L2, X1, Y1 in sol_pair_data:
        sum_L2_map[-2 * sum_L2].append((z1, z2, sum_L2, X1, Y1))
    sum_L2_map = dict(sum_L2_map)

    def _check_residue(residue):
        zeta = zeta_list[residue]
        L2_series = L2_series_list[residue]
        results = []
        # Find all z with L2(z) = 0 in this residue disc
        fseries = L2_series.truncate(k0)
        roots = Zproots(fseries, prec)
        for r in roots:
            z = zeta + p * r
            L2z = L2(z)
            # We need L2(z) = -sum_L2/2, i.e. sum_L2 = -2*L2(z)
            key = -2 * L2z
            for z1, z2, sum_L2, X1, Y1 in sum_L2_map.get(key, []):
                X3 = log(z)
                Y3 = -log(1 - z)
                if cc * (-X3 * Y1 + X1 * Y3) == sum_L2:
                    results.append((z1, z2, z, z))
        return results

    if Parallel:
        import os
        @parallel(ncpus=os.cpu_count())
        def check_offon_residue(residue):
            return (_check_residue(residue),)
        locus = []
        for _, (results,) in check_offon_residue([(r,) for r in range(2, p)]):
            locus += results
        return locus
    else:
        locus = []
        for residue in range(2, p):
            locus += _check_residue(residue)
        return locus


def Qzeta8_depth2_locus_off_off(p, prec, sol_pair_data=None, Parallel=False):
    """
    Compute the "off-off" part of the depth-2 Chabauty—Kim locus X(O_K ⊗ ℤₚ)_{S,2}
    for K = ℚ(ζ₈), S = {(1-ζ₈)}, i.e. the set of quadruples (z₁,z₂,z₃,z₄) in
    X(O_K ⊗ ℤₚ)_{S,2} such that z₁≠z₂ and z₃≠z₄.

    Uses a hash-based approach: precompute L₂ sums for all off-diagonal pairs,
    build a hash map, then for each pair O(1)-lookup matching candidates.

    The full locus is computed by ``Qzeta8_depth2_locus``.

    INPUT:
        - ``p`` -- a prime, must be ≡ 1 mod 8
        - ``prec`` -- p-adic precision
        - ``sol_pair_data`` -- (default: None) precomputed list of
            ``(z1, z2, sum_L2, X1, Y1)`` tuples; computed internally if None
        - ``Parallel`` -- (default: False) if True, use parallel computation

    OUTPUT: the locus as a list of quadruples of p-adic numbers

    """

    if sol_pair_data is None:
        sol_pair_data = _Qzeta8_build_sol_pair_data(p, prec)
    c2 = Qsqrt2_depth2_coeff(p, prec)

    # off-off hash map: -(L2(z3)+L2(z4)) -> [(z3, z4, X3, Y3), ...]
    sum_map = defaultdict(list)
    for z1, z2, sum_L2, X1, Y1 in sol_pair_data:
        sum_map[-sum_L2].append((z1, z2, X1, Y1))
    sum_map = dict(sum_map)

    # Equations:
    #   (E1) L2(z1)+L2(z2) == -(L2(z3)+L2(z4))
    #   (E2) L2(z1)+L2(z2) == c2 * (log(z3)*Y1 - log(z1)*Y3)
    # E1 is satisfied by construction via hash lookup on sum_L2.
    # Only need to verify E2 on candidates.
    def _check_pair(z1, z2, sum_L2, X1, Y1):
        results = []
        for z3, z4, X3, Y3 in sum_map.get(sum_L2, []):
            if sum_L2 == c2 * (X3 * Y1 - X1 * Y3):
                results.append((z1, z2, z3, z4))
                results.append((z3, z4, z1, z2))
        return results

    if Parallel:
        import os
        @parallel(ncpus=os.cpu_count())
        def check_offoff_par(z1, z2, sum_L2, X1, Y1, sum_map_ref, c2_val):
            results = []
            for z3, z4, X3, Y3 in sum_map_ref.get(sum_L2, []):
                if sum_L2 == c2_val * (X3 * Y1 - X1 * Y3):
                    results.append((z1, z2, z3, z4))
                    results.append((z3, z4, z1, z2))
            return results
        inputs = [(z1, z2, sum_L2, X1, Y1, sum_map, c2)
                  for z1, z2, sum_L2, X1, Y1 in sol_pair_data]
        locus_set = set()
        for _, results in check_offoff_par(inputs):
            for tup in results:
                locus_set.add(tup)
        return list(locus_set)
    else:
        locus_set = set()
        for info in sol_pair_data:
            for tup in _check_pair(*info):
                locus_set.add(tup)
        return list(locus_set)


def Qzeta8_depth2_locus(p, prec, Parallel=False):
    """
    Compute the depth-2 Chabauty—Kim locus X(O_K ⊗ ℤₚ)_{S,2} for
    K = ℚ(ζ₈), S = {(1-ζ₈)}.

    This is the set of quadruples (z₁,z₂,z₃,z₄) in X(ℤₚ)^4 satisfying the
    following equations:
        log(z₁) = log(z₂),  log(z₃) = log(z₄),
        Li₁(z₁) = Li₁(z₂),  Li₁(z₃) = Li₁(z₄),
        L₂(z₁) + L₂(z₂) + L₂(z₃) + L₂(z₄) = 0,
        L₂(z₁) + L₂(z₂) + c₂(log(z₁) Li₁(z₃) - log(z₃) Li₁(z₁)) = 0.
    The constant c₂ is the one computed by ``Qsqrt2_depth2_coeff``.

    INPUT:
        - ``p`` -- a prime, must be ≡ 1 mod 8
        - ``prec`` -- p-adic precision
        - ``Parallel`` -- (default: False) if True, use parallel computation

    OUTPUT: the CK locus as a list of quadruples of p-adic numbers

    """

    # precompute shared data once
    series_data = _Qzeta8_precompute_series(p, prec)
    sol_pair_data = _Qzeta8_build_sol_pair_data(p, prec)

    on_on = Qzeta8_depth2_locus_on_on(p, prec, Parallel=Parallel)
    off_on = Qzeta8_depth2_locus_off_on(p, prec, series_data=series_data,
                                         sol_pair_data=sol_pair_data, Parallel=Parallel)
    on_off = [(z3, z4, z1, z2) for (z1, z2, z3, z4) in off_on]
    off_off = Qzeta8_depth2_locus_off_off(p, prec, sol_pair_data=sol_pair_data, Parallel=Parallel)
    return on_on + off_on + on_off + off_off



# ---------------- refined loci ---------------------


def Qzeta8_depth2_locus_refined_1_on_on(p, prec, Parallel=False):
    """
    Compute the "on-on" part of the (1)-refined depth-2 Chabauty—Kim locus
    for K = ℚ(ζ₈), S = {(1-ζ₈)}.

    This is the set of quadruples (z,z,w,w), where (z,w) is in the
    (1)-refined depth-2 locus for K = ℚ(√2), S = {(√2)}.

    INPUT:
        - ``p`` -- a prime, must be ≡ 1 mod 8
        - ``prec`` -- p-adic precision
        - ``Parallel`` -- (default: False) if True, use parallel computation

    OUTPUT: the locus as a list of quadruples of p-adic numbers

    """

    c2 = Qsqrt2_depth2_coeff(p, prec)
    return [(z,z,w,w) for (z,w) in realquad_stable_depth2_locus_refined_1(p, prec, c2, Parallel=Parallel)]


def Qzeta8_depth2_locus_refined_1_off_on(p, prec, sol_pair_data=None, Parallel=False):
    """
    Compute the "off-on" part of the (1)-refined depth-2 Chabauty—Kim locus
    for K = ℚ(ζ₈), S = {(1-ζ₈)}.

    The refined condition is log(z₁)+log(z₃)=0. For a fixed off-diagonal
    pair (z₁,z₂), this means z₃ = ζ/z₁ for a Teichmuller root ζ, so the
    search is finite and no p-adic root finding is needed in this part.

    INPUT:
        - ``p`` -- a prime, must be ≡ 1 mod 8
        - ``prec`` -- p-adic precision
        - ``sol_pair_data`` -- (default: None) precomputed list from
            ``_Qzeta8_build_sol_pair_data``
        - ``Parallel`` -- (default: False) if True, distribute groups with
            the same first coordinate over all available CPUs

    OUTPUT: the locus as a list of quadruples of p-adic numbers

    """

    if sol_pair_data is None:
        sol_pair_data = _Qzeta8_build_sol_pair_data(p, prec)

    Kp = Qp(p, prec)
    roots_of_unity = [Kp.teichmuller(i) for i in range(1, p)]
    _, L2 = Ln_functions(2, p, prec)
    c2 = Qsqrt2_depth2_coeff(p, prec)

    def _check_group(group):
        results = []
        z_cache = {}
        for z1, z2, sum_L2, X1, Y1 in group:
            for zeta in roots_of_unity:
                z = zeta / z1
                if z == 1:
                    continue
                if (1-z).valuation() > 0:
                    continue
                if z not in z_cache:
                    z_cache[z] = (log(z), -log(1-z), L2(z))
                X3, Y3, L2z = z_cache[z]
                if X1 + X3 != 0:
                    continue
                if sum_L2 + 2*L2z != 0:
                    continue
                if sum_L2 == c2 * (X3 * Y1 - X1 * Y3):
                    results.append((z1, z2, z, z))
        return results

    if Parallel:
        grouped_data = defaultdict(list)
        for info in sol_pair_data:
            grouped_data[info[0]].append(info)

        import os
        @parallel(ncpus=os.cpu_count())
        def check_offon_refined_group(group):
            return _check_group(group)

        locus_set = set()
        for _, results in check_offon_refined_group([(group,) for group in grouped_data.values()]):
            for tup in results:
                locus_set.add(tup)
        return list(locus_set)

    locus_set = set()
    z_cache = {}
    for z1, z2, sum_L2, X1, Y1 in sol_pair_data:
        for zeta in roots_of_unity:
            z = zeta / z1
            if z == 1:
                continue
            if (1-z).valuation() > 0:
                continue
            if z not in z_cache:
                z_cache[z] = (log(z), -log(1-z), L2(z))
            X3, Y3, L2z = z_cache[z]
            if X1 + X3 != 0:
                continue
            if sum_L2 + 2*L2z != 0:
                continue
            if sum_L2 == c2 * (X3 * Y1 - X1 * Y3):
                locus_set.add((z1, z2, z, z))
    return list(locus_set)


def Qzeta8_depth2_locus_refined_1_off_off(p, prec, sol_pair_data=None, Parallel=False):
    """
    Compute the "off-off" part of the (1)-refined depth-2 Chabauty—Kim locus
    for K = ℚ(ζ₈), S = {(1-ζ₈)}.

    A hash map is used for the two linear matching conditions
    L₂(z₁)+L₂(z₂)=-(L₂(z₃)+L₂(z₄)) and log(z₁)+log(z₃)=0; only the remaining
    depth-2 equation is checked on the resulting candidates.

    INPUT:
        - ``p`` -- a prime, must be ≡ 1 mod 8
        - ``prec`` -- p-adic precision
        - ``sol_pair_data`` -- (default: None) precomputed list from
            ``_Qzeta8_build_sol_pair_data``
        - ``Parallel`` -- (default: False) if True, use parallel computation

    OUTPUT: the locus as a list of quadruples of p-adic numbers

    """

    if sol_pair_data is None:
        sol_pair_data = _Qzeta8_build_sol_pair_data(p, prec)
    c2 = Qsqrt2_depth2_coeff(p, prec)

    pair_map = defaultdict(list)
    for z3, z4, sum_L2, X3, Y3 in sol_pair_data:
        pair_map[(-sum_L2, X3)].append((z3, z4, X3, Y3))
    pair_map = dict(pair_map)

    def _check_pair(z1, z2, sum_L2, X1, Y1):
        results = []
        for z3, z4, X3, Y3 in pair_map.get((sum_L2, -X1), []):
            if sum_L2 == c2 * (X3 * Y1 - X1 * Y3):
                results.append((z1, z2, z3, z4))
        return results

    if Parallel:
        import os
        @parallel(ncpus=os.cpu_count())
        def check_offoff_refined_par(z1, z2, sum_L2, X1, Y1):
            return _check_pair(z1, z2, sum_L2, X1, Y1)
        locus_set = set()
        for _, results in check_offoff_refined_par(sol_pair_data):
            for tup in results:
                locus_set.add(tup)
        return list(locus_set)

    locus_set = set()
    for info in sol_pair_data:
        for tup in _check_pair(*info):
            locus_set.add(tup)
    return list(locus_set)


def Qzeta8_depth2_locus_refined_1(p, prec, sol_pair_data=None, Parallel=False):
    """
    Compute the (1)-refined depth-2 Chabauty—Kim locus for
    K = ℚ(ζ₈), S = {(1-ζ₈)}.

    This is the depth-2 locus together with the refinement condition
    log(z₁)+log(z₃)=0.

    INPUT:
        - ``p`` -- a prime, must be ≡ 1 mod 8
        - ``prec`` -- p-adic precision
        - ``sol_pair_data`` -- (default: None) precomputed list from
            ``_Qzeta8_build_sol_pair_data``
        - ``Parallel`` -- (default: False) if True, use parallel computation

    OUTPUT: the locus as a list of quadruples of p-adic numbers

    """

    if sol_pair_data is None:
        sol_pair_data = _Qzeta8_build_sol_pair_data(p, prec)

    on_on = Qzeta8_depth2_locus_refined_1_on_on(p, prec, Parallel=Parallel)
    off_on = Qzeta8_depth2_locus_refined_1_off_on(
        p, prec, sol_pair_data=sol_pair_data, Parallel=Parallel
    )
    on_off = [(z3, z4, z1, z2) for (z1, z2, z3, z4) in off_on]
    off_off = Qzeta8_depth2_locus_refined_1_off_off(p, prec, sol_pair_data=sol_pair_data, Parallel=Parallel)
    return on_on + off_on + on_off + off_off


def Qzeta8_depth2_locus_refined_0(p, prec, sol_pair_data=None, Parallel=False):
    """
    Compute the (0)-refined depth-2 Chabauty—Kim locus for
    K = ℚ(ζ₈), S = {(1-ζ₈)}.

    This is obtained from the (1)-refined locus by applying z ↦ 1-z.

    INPUT:
        - ``p`` -- a prime, must be ≡ 1 mod 8
        - ``prec`` -- p-adic precision
        - ``sol_pair_data`` -- (default: None) forwarded to
            ``Qzeta8_depth2_locus_refined_1``
        - ``Parallel`` -- (default: False) forwarded to the internal call

    OUTPUT: the locus as a list of quadruples of p-adic numbers

    """

    locus_1 = Qzeta8_depth2_locus_refined_1(p, prec, sol_pair_data=sol_pair_data, Parallel=Parallel)
    return [(1-z1, 1-z2, 1-z3, 1-z4) for (z1, z2, z3, z4) in locus_1]


def Qzeta8_depth2_locus_refined_infty(p, prec, sol_pair_data=None, Parallel=False):
    """
    Compute the (∞)-refined depth-2 Chabauty—Kim locus for
    K = ℚ(ζ₈), S = {(1-ζ₈)}.

    This is obtained from the (1)-refined locus by applying z ↦ 1/(1-z).

    INPUT:
        - ``p`` -- a prime, must be ≡ 1 mod 8
        - ``prec`` -- p-adic precision
        - ``sol_pair_data`` -- (default: None) forwarded to
            ``Qzeta8_depth2_locus_refined_1``
        - ``Parallel`` -- (default: False) forwarded to the internal call

    OUTPUT: the locus as a list of quadruples of p-adic numbers

    """

    locus_1 = Qzeta8_depth2_locus_refined_1(p, prec, sol_pair_data=sol_pair_data, Parallel=Parallel)
    return [(1/(1-z1), 1/(1-z2), 1/(1-z3), 1/(1-z4)) for (z1, z2, z3, z4) in locus_1]


def _Qzeta8_refined_locus_from_refined_1(refined_1_locus):
    """
    Compute the refined locus from the (1)-refined locus by adding the
    corresponding 0- and ∞-refined candidates and taking the largest
    S₃-stable subset.

    INPUT:
        - ``refined_1_locus`` -- a list of quadruples of p-adic numbers

    OUTPUT: the refined locus as a list of quadruples of p-adic numbers

    """

    candidates = set(refined_1_locus)
    for z1, z2, z3, z4 in refined_1_locus:
        candidates.add((1-z1, 1-z2, 1-z3, 1-z4))
        candidates.add((1/(1-z1), 1/(1-z2), 1/(1-z3), 1/(1-z4)))
    return list(s3_symmetrize(candidates))


def Qzeta8_depth2_locus_refined(p, prec, refined_1_locus=None, Parallel=False):
    """
    Compute the depth-2 refined Chabauty—Kim locus
    X(O_K ⊗ ℤₚ)_{S,2}^{min} for K = ℚ(ζ₈), S = {(1-ζ₈)}.

    It is obtained from the (1)-refined locus by adjoining its transforms
    corresponding to the base points 0 and ∞, and then taking the largest
    S₃-stable subset.

    INPUT:
        - ``p`` -- a prime, must be ≡ 1 mod 8
        - ``prec`` -- p-adic precision
        - ``refined_1_locus`` -- (default: None) a precomputed
            (1)-refined depth-2 locus
        - ``Parallel`` -- (default: False) if True, use parallel computation

    OUTPUT: the locus as a list of quadruples of p-adic numbers

    """

    if refined_1_locus is None:
        sol_pair_data = _Qzeta8_build_sol_pair_data(p, prec)
        refined_1_locus = Qzeta8_depth2_locus_refined_1(p, prec, sol_pair_data=sol_pair_data, Parallel=Parallel)

    return _Qzeta8_refined_locus_from_refined_1(refined_1_locus)


# S3 acts on ℙ^1 \ {0, 1, ∞} by permuting {0, 1, ∞}
s3_funcs = [
    lambda z: z,           # identity
    lambda z: 1/z,         # (0 ∞)
    lambda z: 1 - z,       # (0 1)
    lambda z: 1/(1 - z),   # (0 1 ∞)
    lambda z: z/(z - 1),   # (0 ∞ 1)
    lambda z: (z - 1)/z,   # (1 ∞)
]

def apply_s3_to_tuple(tup, f):
    """
    Apply a Möbius transformation f to each component of a tuple.

    INPUT:
        - ``tup`` -- a tuple of p-adic numbers
        - ``f`` -- a function (e.g. one of ``s3_funcs``)

    OUTPUT: the tuple ``(f(z₁), ..., f(zₙ))``

    """

    return tuple(f(z) for z in tup)


def s3_symmetrize(sol_set):
    """
    Return the S3-symmetric subset of a set of tuples: those tuples whose
    entire S3 orbit lies in ``sol_set``.

    INPUT:
        - ``sol_set`` -- a set of tuples of p-adic numbers

    OUTPUT: a set of tuples

    """

    sym = set()
    for sol in sol_set:
        if all(apply_s3_to_tuple(sol, f) in sol_set for f in s3_funcs):
            sym.add(sol)
    return sym


def locus_type(sol):
    """
    Classify a 4-tuple as ``"offoff"``, ``"offon"``, ``"onoff"``, or ``"onon"``
    based on whether z₁=z₂ and z₃=z₄.

    INPUT:
        - ``sol`` -- a 4-tuple of p-adic numbers

    OUTPUT: a string

    """

    z1, z2, z3, z4 = sol
    d12 = (z1 != z2)
    d34 = (z3 != z4)
    if d12 and d34: return "offoff"
    if d12 and not d34: return "offon"
    if not d12 and d34: return "onoff"
    return "onon"


def Qzeta8_s_unit_embeddings(p, prec):
    """
    Compute all solutions to the S-unit equation x+y=1 in K = ℚ(ζ₈) with
    S = primes above 2, and their four p-adic embeddings corresponding to
    ζ₈, ζ₈⁻¹, -ζ₈, -ζ₈⁻¹.

    INPUT:
        - ``p`` -- a prime, must be ≡ 1 mod 8
        - ``prec`` -- p-adic precision

    OUTPUT: a tuple ``(s_unit_sols, embed, embed2, embed3, embed4, p_adic_s_unit_sols)``
        where ``s_unit_sols`` is the list of number field elements,
        ``embed``..``embed4`` are the four ``NumberFieldEmbedding`` objects,
        and ``p_adic_s_unit_sols`` is the list of p-adic images under ``embed``

    """

    if p % 8 != 1:
        raise ValueError("p must be 1 mod 8 to split completely in ℚ(ζ₈)")

    Kp = Qp(p, prec)
    ζ8 = Kp.primitive_root_of_unity(8)

    L.<xi> = NumberField(1 + x^4)
    from sage.rings.number_field.S_unit_solver import solve_S_unit_equation
    S = L.primes_above(2)
    s_unit_sols = []
    for _, _, z, _ in solve_S_unit_equation(L, S):
        if z == 1/2:
            s_unit_sols.append(z)
        else:
            s_unit_sols += [z, 1 - z]

    from sage.rings.number_field.number_field_morphisms import NumberFieldEmbedding
    embed = NumberFieldEmbedding(L, Kp, ζ8)
    embed2 = NumberFieldEmbedding(L, Kp, ζ8^(-1))
    embed3 = NumberFieldEmbedding(L, Kp, -ζ8)
    embed4 = NumberFieldEmbedding(L, Kp, -ζ8^(-1))
    p_adic_s_unit_sols = [embed(z) for z in s_unit_sols]

    return s_unit_sols, embed, embed2, embed3, embed4, p_adic_s_unit_sols


def Qzeta8_depth3_coeffs(p, prec):
    """
    Compute the depth-3 coefficients c₃₁,...,c₃₄ for K = ℚ(ζ₈),
    S = {(1-ζ₈)}.

    The depth-3 equations (divided by logα·logβ) are:
        W₁-W₂+W₃-W₄ = c₃₁(X₁+X₃)(Z₁+Z₃) + c₃₂(X₁-X₃)(Z₁+Z₄)
        W₁-W₂-W₃+W₄ = c₃₃(X₁-X₃)(Z₁+Z₃) + c₃₄(X₁+X₃)(Z₁+Z₄)

    where Xᵢ=log(zᵢ), Zᵢ=L₂(zᵢ), Wᵢ=L₃(zᵢ).

    INPUT:
        - ``p`` -- a prime, must be ≡ 1 mod 8
        - ``prec`` -- p-adic precision

    OUTPUT: a tuple ``(c31, c32, c33, c34)`` of p-adic numbers

    """

    if p % 8 != 1:
        raise ValueError("p must be 1 mod 8 to split completely in ℚ(ζ₈)")

    Kp = Qp(p, prec)
    ζ8 = Kp.primitive_root_of_unity(8)

    _, L2, L3 = Ln_functions(3, p, prec)

    α = 1 + ζ8^2
    β = ζ8^3 - ζ8 - 1
    logα = log(α)
    logβ = log(β)

    # special points for depth-3 coefficients
    s1, s2, s3, s4 = (1+ζ8)/2, (1-ζ8^3)/2, (1-ζ8)/2, (1+ζ8^3)/2
    p1, p2, p3, p4 = ζ8^3+ζ8^2, -ζ8-ζ8^2, -ζ8^3+ζ8^2, ζ8-ζ8^2

    ca1 = -logα*(L3(p1)-L3(p2)+L3(p3)-L3(p4)) / ((log(p2)+log(p4))*(L2(p2)+L2(p4)))
    ca2 = -logα*(L3(s1)-L3(s2)-L3(s3)+L3(s4)) / ((log(s2)+log(s4))*(L2(s2)+L2(s3)))
    cb1 = -logβ*(L3(p1)-L3(p2)-L3(p3)+L3(p4)) / ((log(p2)-log(p4))*(L2(p2)+L2(p4)))
    cb2 = -logβ*(L3(s1)-L3(s2)+L3(s3)-L3(s4)) / ((log(s2)-log(s4))*(L2(s2)+L2(s3)))

    # Relative to the former equations, the paper's convention permutes the
    # coefficients as (c34, c33, c32, c31).  On the depth-2 locus this follows
    # from X2=X1, X4=X3 and Z1+Z2+Z3+Z4=0.
    c31 = ca1 / logα
    c32 = cb2 / logβ
    c33 = cb1 / logβ
    c34 = ca2 / logα

    return c31, c32, c33, c34


def Qzeta8_depth4_coeffs(p, prec):
    """
    Compute the depth-4 coefficients c₄₁,...,c₄₇ for K = ℚ(ζ₈),
    S = {(1-ζ₈)} by solving overdetermined linear systems from the
    S-unit solutions.

    The equations are:
        V₁+V₂+V₃+V₄ = c₄₁ Wp Xp + c₄₂ Wm Xm + c₄₃ Xm Xp ZZ
        V₁+V₂-V₃-V₄ = c₄₄ Wp Xm + c₄₅ Wm Xp + c₄₆ Xm² ZZ + c₄₇ Xp² ZZ

    where Xp=X₁+X₃, Xm=X₁-X₃, Wp=∑Wᵢ, Wm=W₁+W₂-W₃-W₄, etc.

    INPUT:
        - ``p`` -- a prime, must be ≡ 1 mod 8
        - ``prec`` -- p-adic precision

    OUTPUT: a tuple ``(c41, c42, c43, c44, c45, c46, c47)`` of p-adic numbers

    """

    Kp = Qp(p, prec)
    _, L2, L3, L4 = Ln_functions(4, p, prec)

    s_unit_sols, embed, embed2, embed3, embed4, _ = Qzeta8_s_unit_embeddings(p, prec)

    eq1_rows = []
    eq2_rows = []

    for z in s_unit_sols:
        z1, z2, z3, z4 = embed(z), embed2(z), embed3(z), embed4(z)
        X1, X2, X3, X4 = log(z1), log(z2), log(z3), log(z4)
        Z1, Z2, Z3, Z4 = L2(z1), L2(z2), L2(z3), L2(z4)
        W1, W2, W3, W4 = L3(z1), L3(z2), L3(z3), L3(z4)
        V1, V2, V3, V4 = L4(z1), L4(z2), L4(z3), L4(z4)

        Xp = X1 + X3;  Xm = X1 - X3
        Wp = W1+W2+W3+W4;  Wm = W1+W2-W3-W4
        Vp = V1+V2+V3+V4;  Vm = V1+V2-V3-V4
        Z_sum = Z1 + Z2

        eq1_rows.append((Wp*Xp, Wm*Xm, Xm*Xp*Z_sum, Vp))
        eq2_rows.append((Wp*Xm, Wm*Xp, Xm^2*Z_sum, Xp^2*Z_sum, Vm))

    n = len(s_unit_sols)
    A1 = matrix(Kp, n, 3, [r[:3] for r in eq1_rows])
    b1 = vector([r[3] for r in eq1_rows])
    c41, c42, c43 = A1.solve_right(b1)

    A2 = matrix(Kp, n, 4, [r[:4] for r in eq2_rows])
    b2 = vector([r[4] for r in eq2_rows])
    c44, c45, c46, c47 = A2.solve_right(b2)

    return c41, c42, c43, c44, c45, c46, c47


def _Qzeta8_build_z_cache(locus, p, prec):
    """
    Build a cache mapping each unique z value in a locus to
    ``(log(z), L₂(z), L₃(z))``.

    INPUT:
        - ``locus`` -- a list of 4-tuples of p-adic numbers
        - ``p`` -- a prime
        - ``prec`` -- p-adic precision

    OUTPUT: a dict ``{z: (log(z), L2(z), L3(z))}``

    """

    _, L2, L3 = Ln_functions(3, p, prec)
    z_cache = {}
    for z1, z2, z3, z4 in locus:
        for z in (z1, z2, z3, z4):
            if z not in z_cache:
                z_cache[z] = (log(z), L2(z), L3(z))
    return z_cache


def Qzeta8_depth3_locus(p, prec, depth2_locus=None, d3_coeffs=None, z_cache=None):
    """
    Compute the depth-3 Chabauty—Kim locus for K = ℚ(ζ₈), S = {(1-ζ₈)}
    by filtering the depth-2 locus.

    Equations (divided by logα·logβ):
        W₁-W₂+W₃-W₄ = c₃₁(X₁+X₃)(Z₁+Z₃) + c₃₂(X₁-X₃)(Z₁+Z₄)
        W₁-W₂-W₃+W₄ = c₃₃(X₁-X₃)(Z₁+Z₃) + c₃₄(X₁+X₃)(Z₁+Z₄)

    where Xᵢ=log(zᵢ), Zᵢ=L₂(zᵢ), Wᵢ=L₃(zᵢ).

    INPUT:
        - ``p`` -- a prime, must be ≡ 1 mod 8
        - ``prec`` -- p-adic precision
        - ``depth2_locus`` -- (default: None) the depth-2 locus; computed
            internally via ``Qzeta8_depth2_locus`` if None
        - ``d3_coeffs`` -- (default: None) tuple from
            ``Qzeta8_depth3_coeffs``; computed internally if None
        - ``z_cache`` -- (default: None) precomputed cache from
            ``_Qzeta8_build_z_cache``; computed internally if None

    OUTPUT: the depth-3 locus as a list of quadruples of p-adic numbers

    """

    if depth2_locus is None:
        depth2_locus = Qzeta8_depth2_locus(p, prec)
    if d3_coeffs is None:
        d3_coeffs = Qzeta8_depth3_coeffs(p, prec)

    c31, c32, c33, c34 = d3_coeffs

    if z_cache is None:
        z_cache = _Qzeta8_build_z_cache(depth2_locus, p, prec)

    locus = []
    for z1, z2, z3, z4 in depth2_locus:
        X1, Z1, W1 = z_cache[z1]
        X2, Z2, W2 = z_cache[z2]
        X3, Z3, W3 = z_cache[z3]
        X4, Z4, W4 = z_cache[z4]

        test1 = ((W1-W2+W3-W4)
                 - c31*(X1+X3)*(Z1+Z3) - c32*(X1-X3)*(Z1+Z4))
        test2 = ((W1-W2-W3+W4)
                 - c33*(X1-X3)*(Z1+Z3) - c34*(X1+X3)*(Z1+Z4))

        if test1 == 0 and test2 == 0:
            locus.append((z1, z2, z3, z4))

    return locus


def Qzeta8_depth4_locus(p, prec, depth3_locus=None, d3_coeffs=None, c4_coeffs=None, z_cache=None):
    """
    Compute the depth-4 Chabauty—Kim locus for K = ℚ(ζ₈), S = {(1-ζ₈)}
    by filtering the depth-3 locus.

    Equations:
        c₄₁ Wp Xp + c₄₂ Wm Xm + c₄₃ Xm Xp ZZ = Vp
        c₄₄ Wp Xm + c₄₅ Wm Xp + c₄₆ Xm² ZZ + c₄₇ Xp² ZZ = Vm

    where Xp=X₁+X₃, Xm=X₁-X₃, Wp=∑Wᵢ, Wm=W₁+W₂-W₃-W₄,
    Vp=∑Vᵢ, Vm=V₁+V₂-V₃-V₄, ZZ=Z₁+Z₂.

    INPUT:
        - ``p`` -- a prime, must be ≡ 1 mod 8
        - ``prec`` -- p-adic precision
        - ``depth3_locus`` -- (default: None) the depth-3 locus; computed
            internally via ``Qzeta8_depth3_locus`` if None
        - ``d3_coeffs`` -- (default: None) tuple from
            ``Qzeta8_depth3_coeffs``; computed internally if None
        - ``c4_coeffs`` -- (default: None) tuple from
            ``Qzeta8_depth4_coeffs``; computed internally if None
        - ``z_cache`` -- (default: None) precomputed cache from
            ``_Qzeta8_build_z_cache``; extended with L₄ values internally

    OUTPUT: the depth-4 locus as a list of quadruples of p-adic numbers

    """

    if depth3_locus is None:
        depth3_locus = Qzeta8_depth3_locus(p, prec, d3_coeffs=d3_coeffs)
    if c4_coeffs is None:
        c4_coeffs = Qzeta8_depth4_coeffs(p, prec)

    c41, c42, c43, c44, c45, c46, c47 = c4_coeffs

    _, L2, L3, L4 = Ln_functions(4, p, prec)

    # extend z_cache with L4 (reuse if provided, otherwise build from scratch)
    if z_cache is None:
        z_cache = _Qzeta8_build_z_cache(depth3_locus, p, prec)
    z_cache_full = {}
    for z, vals in z_cache.items():
        if len(vals) == 3:
            X, Z, W = vals
        else:
            X, Z, W, _ = vals
        z_cache_full[z] = (X, Z, W, L4(z))

    locus = []
    for z1, z2, z3, z4 in depth3_locus:
        X1, Z1, W1, V1 = z_cache_full[z1]
        X2, Z2, W2, V2 = z_cache_full[z2]
        X3, Z3, W3, V3 = z_cache_full[z3]
        X4, Z4, W4, V4 = z_cache_full[z4]

        Xp = X1 + X3;  Xm = X1 - X3
        Wp = W1+W2+W3+W4;  Wm = W1+W2-W3-W4
        Vp = V1+V2+V3+V4;  Vm = V1+V2-V3-V4
        ZZ = Z1 + Z2

        val1 = c41*Wp*Xp + c42*Wm*Xm + c43*Xm*Xp*ZZ - Vp
        val2 = c44*Wp*Xm + c45*Wm*Xp + c46*Xm^2*ZZ + c47*Xp^2*ZZ - Vm

        if val1 == 0 and val2 == 0:
            locus.append((z1, z2, z3, z4))

    return locus


def Qzeta8_depth3_locus_refined_1(p, prec, depth3_locus=None,
                                   depth2_locus=None, d3_coeffs=None, z_cache=None):
    """
    Compute the (1)-refined depth-3 Chabauty—Kim locus for
    K = ℚ(ζ₈), S = {(1-ζ₈)}.

    This is obtained from the depth-3 locus by imposing
    log(z₁)+log(z₃)=0.

    INPUT:
        - ``p`` -- a prime, must be ≡ 1 mod 8
        - ``prec`` -- p-adic precision
        - ``depth3_locus`` -- (default: None) the depth-3 locus; computed
            internally via ``Qzeta8_depth3_locus`` if None
        - ``depth2_locus`` -- (default: None) forwarded to
            ``Qzeta8_depth3_locus`` when ``depth3_locus`` is None
        - ``d3_coeffs`` -- (default: None) forwarded to
            ``Qzeta8_depth3_locus`` when ``depth3_locus`` is None
        - ``z_cache`` -- (default: None) forwarded to
            ``Qzeta8_depth3_locus`` when ``depth3_locus`` is None

    OUTPUT: the locus as a list of quadruples of p-adic numbers

    """

    if depth3_locus is None:
        depth3_locus = Qzeta8_depth3_locus(p, prec, depth2_locus=depth2_locus,
                                           d3_coeffs=d3_coeffs, z_cache=z_cache)
    return [sol for sol in depth3_locus if log(sol[0]) + log(sol[2]) == 0]


def Qzeta8_depth3_locus_refined_0(p, prec, depth3_locus=None,
                                   depth2_locus=None, d3_coeffs=None, z_cache=None):
    """
    Compute the (0)-refined depth-3 Chabauty—Kim locus for
    K = ℚ(ζ₈), S = {(1-ζ₈)}.

    This is obtained from the depth-3 locus by imposing
    log(1-z₁)+log(1-z₃)=0.
    """

    if depth3_locus is None:
        depth3_locus = Qzeta8_depth3_locus(p, prec, depth2_locus=depth2_locus,
                                           d3_coeffs=d3_coeffs, z_cache=z_cache)
    return [sol for sol in depth3_locus if log(1-sol[0]) + log(1-sol[2]) == 0]


def Qzeta8_depth3_locus_refined_infty(p, prec, depth3_locus=None,
                                       depth2_locus=None, d3_coeffs=None, z_cache=None):
    """
    Compute the (∞)-refined depth-3 Chabauty—Kim locus for
    K = ℚ(ζ₈), S = {(1-ζ₈)}.

    This is obtained from the depth-3 locus by imposing
    (log(z₁)-log(1-z₁))+(log(z₃)-log(1-z₃))=0.
    """

    if depth3_locus is None:
        depth3_locus = Qzeta8_depth3_locus(p, prec, depth2_locus=depth2_locus,
                                           d3_coeffs=d3_coeffs, z_cache=z_cache)
    return [sol for sol in depth3_locus
            if log(sol[0]) - log(1-sol[0]) + log(sol[2]) - log(1-sol[2]) == 0]


def Qzeta8_depth3_locus_refined(p, prec, refined_0_locus=None,
                                refined_1_locus=None, refined_infty_locus=None,
                                depth3_locus=None, depth2_locus=None,
                                d3_coeffs=None, z_cache=None):
    """
    Compute the refined depth-3 Chabauty—Kim locus for
    K = ℚ(ζ₈), S = {(1-ζ₈)}.

    It is the union of the refined loci at 0, 1, and ∞.
    """

    if refined_0_locus is None or refined_1_locus is None or refined_infty_locus is None:
        if depth3_locus is None:
            depth3_locus = Qzeta8_depth3_locus(p, prec, depth2_locus=depth2_locus,
                                               d3_coeffs=d3_coeffs, z_cache=z_cache)
        if refined_0_locus is None:
            refined_0_locus = [sol for sol in depth3_locus if log(1-sol[0]) + log(1-sol[2]) == 0]
        if refined_1_locus is None:
            refined_1_locus = [sol for sol in depth3_locus if log(sol[0]) + log(sol[2]) == 0]
        if refined_infty_locus is None:
            refined_infty_locus = [sol for sol in depth3_locus
                                   if log(sol[0]) - log(1-sol[0]) + log(sol[2]) - log(1-sol[2]) == 0]
    return list(set(refined_0_locus).union(set(refined_1_locus)).union(set(refined_infty_locus)))


def Qzeta8_depth4_locus_refined_1(p, prec, depth4_locus=None,
                                   depth3_locus=None, d3_coeffs=None,
                                   c4_coeffs=None, z_cache=None):
    """
    Compute the (1)-refined depth-4 Chabauty—Kim locus for
    K = ℚ(ζ₈), S = {(1-ζ₈)}.

    This is obtained from the depth-4 locus by imposing
    log(z₁)+log(z₃)=0.
    """

    if depth4_locus is None:
        depth4_locus = Qzeta8_depth4_locus(p, prec, depth3_locus=depth3_locus,
                                           d3_coeffs=d3_coeffs,
                                           c4_coeffs=c4_coeffs, z_cache=z_cache)
    return [sol for sol in depth4_locus if log(sol[0]) + log(sol[2]) == 0]


def Qzeta8_depth4_locus_refined_0(p, prec, depth4_locus=None,
                                   depth3_locus=None, d3_coeffs=None,
                                   c4_coeffs=None, z_cache=None):
    """
    Compute the (0)-refined depth-4 Chabauty—Kim locus for
    K = ℚ(ζ₈), S = {(1-ζ₈)}.

    This is obtained from the depth-4 locus by imposing
    log(1-z₁)+log(1-z₃)=0.
    """

    if depth4_locus is None:
        depth4_locus = Qzeta8_depth4_locus(p, prec, depth3_locus=depth3_locus,
                                           d3_coeffs=d3_coeffs,
                                           c4_coeffs=c4_coeffs, z_cache=z_cache)
    return [sol for sol in depth4_locus if log(1-sol[0]) + log(1-sol[2]) == 0]


def Qzeta8_depth4_locus_refined_infty(p, prec, depth4_locus=None,
                                       depth3_locus=None, d3_coeffs=None,
                                       c4_coeffs=None, z_cache=None):
    """
    Compute the (∞)-refined depth-4 Chabauty—Kim locus for
    K = ℚ(ζ₈), S = {(1-ζ₈)}.

    This is obtained from the depth-4 locus by imposing
    (log(z₁)-log(1-z₁))+(log(z₃)-log(1-z₃))=0.
    """

    if depth4_locus is None:
        depth4_locus = Qzeta8_depth4_locus(p, prec, depth3_locus=depth3_locus,
                                           d3_coeffs=d3_coeffs,
                                           c4_coeffs=c4_coeffs, z_cache=z_cache)
    return [sol for sol in depth4_locus
            if log(sol[0]) - log(1-sol[0]) + log(sol[2]) - log(1-sol[2]) == 0]


def Qzeta8_depth4_locus_refined(p, prec, refined_0_locus=None,
                                refined_1_locus=None, refined_infty_locus=None,
                                depth4_locus=None, depth3_locus=None,
                                d3_coeffs=None, c4_coeffs=None, z_cache=None):
    """
    Compute the refined depth-4 Chabauty—Kim locus for
    K = ℚ(ζ₈), S = {(1-ζ₈)}.

    It is the union of the refined loci at 0, 1, and ∞.
    """

    if refined_0_locus is None or refined_1_locus is None or refined_infty_locus is None:
        if depth4_locus is None:
            depth4_locus = Qzeta8_depth4_locus(p, prec, depth3_locus=depth3_locus,
                                               d3_coeffs=d3_coeffs,
                                               c4_coeffs=c4_coeffs, z_cache=z_cache)
        if refined_0_locus is None:
            refined_0_locus = [sol for sol in depth4_locus if log(1-sol[0]) + log(1-sol[2]) == 0]
        if refined_1_locus is None:
            refined_1_locus = [sol for sol in depth4_locus if log(sol[0]) + log(sol[2]) == 0]
        if refined_infty_locus is None:
            refined_infty_locus = [sol for sol in depth4_locus
                                   if log(sol[0]) - log(1-sol[0]) + log(sol[2]) - log(1-sol[2]) == 0]
    return list(set(refined_0_locus).union(set(refined_1_locus)).union(set(refined_infty_locus)))


############# helper functions #################

def S_unit_solutions(K,S):
    """
    Computes the list of solutions to the S-unit equation in the number field K.
    Essentially a wrapper around ``solve_S_unit_equation`` which returns all solutions
    as a list instead of pairs (x,y) with x+y=1.

    """

    from sage.rings.number_field.S_unit_solver import solve_S_unit_equation

    s_unit_sol_pairs = solve_S_unit_equation(K,S,include_exponents=False)
    s_unit_sols = []
    for z,_ in s_unit_sol_pairs:
        if z == 1/2:
            s_unit_sols.append(z)
        else:
            s_unit_sols += [z,1-z]
    return s_unit_sols


def projection(tuples):
    """
    Take a list of tuples of p-adic numbers and computes its projection onto the first component.
    Returns a list without duplicates.

    INPUT:
        - ``tuples`` -- a list of tuples of p-adic numbers
    
    OUTPUT: a list of p-adic numbers obtained by projecting onto the first component

    """

    L = []
    for t in tuples:
        z1 = t[0]
        already_present = False
        for i in range(len(L)):
            if L[i] == z1:
                already_present = True
                # if the precision of z1 is lower than the found list entry, remove all entries
                # further down the list which are also equal to z1 up to its precision
                if z1.precision_absolute() < L[i].precision_absolute():
                    L[i] = z1
                    j = i+1
                    while j < len(L):
                        if L[j] == z1:
                            del L[j]
                        else:
                            j += 1
                break
        if not already_present:
            L.append(z1)
    return L


def L2_roots(p,prec):
    r"""
    Compute all roots in X(ℤₚ) of the function L₂(z) =  Li₂(z) - 1/2 log(z) Li₁(z).

    INPUT:
        - ``p`` -- a prime
        - ``prec`` -- p-adic precision
    
    OUTPUT: the list of points z in X(ℤₚ) satisfying L₂(z) = 0

    """
    
    Kp = Qp(p,prec)
    L2_series = precompute_Ln_series(2,p,prec)[2]
    roots = []
    for residue in range(2,p):
        ζ = Kp.teichmuller(residue)
        t_roots = Zproots(L2_series[residue])
        roots += [ζ + p*r for r in t_roots]

    return roots


def _find_k0(p,m,N):
    """
    Find a positive integer k₀ such that k - m ⌊logₚ(k)⌋ ≥ N for k ≥ k₀.

    """
    # use function _findprec from RefinedCK.sage
    return _findprec(1,m,N,p)


from sage.rings.padics.precision_error import PrecisionError

def Zp2roots(f, g, coeff_prec=Infinity, prec1=4):
    """
    Find the common roots in ℤₚ^2 of two polynomials in two variables.
    This uses the function ``two_variable_padic_system_solver`` from
    ``Solve_p-adic_systems.sage`` originally due to Francesca Bianchi.

    INPUT:
        - ``f``, ``g`` -- two p-adic polynomials
        - ``coeff_prec`` -- a parameter indicating that the polynomials
            (or power series) are known only up to this precision (default: Infinity)
        - ``prec1`` -- precision for the initial naive lifting in
            ``two_variable_padic_system_solver`` (default: 4)

    OUTPUT: a tuple consisting of
        - a list `L` of common roots of `f` and `g` in ℤₚ^2
        - an integer `n`: the number of roots in `L` which might not lift to
          a root in ℤₚ^2 or might not lift uniquely. In particular, when `n`
          is 0 then `L` is exactly the set of common roots of `f` and `g`

    """

    if f == 0 or g == 0:
        raise ValueError("polynomial is indistinguishable from zero")
    Kp = parent(f).base_ring()
    p = Kp.prime()
    min_coeff_vals = [min(c.valuation() for c in h.monomial_coefficients().values()) for h in [f,g]]
    if max(min_coeff_vals) >= coeff_prec:
        raise PrecisionError("normalised polynomial has coefficients of precision 0")
    f /= p^min_coeff_vals[0] # normalise
    g /= p^min_coeff_vals[1]
    coeff_prec -= max(min_coeff_vals)
    # use "two_variable_padic_system_solver" from "Solve_p-adic_systems.sage"
    roots, double = two_variable_padic_system_solver(f, g, p, prec1, coeff_prec)
    t1,t2 = parent(f).gens()
    f1,f2 = [f.derivative(ti) for ti in [t1,t2]]
    g1,g2 = [g.derivative(ti) for ti in [t1,t2]]
    roots_with_imprecision = []
    for r in roots:
        J = matrix([[f1(r),g1(r)],[f2(r),g2(r)]])
        ord_det_J = J.determinant().valuation()
        m = coeff_prec-ord_det_J
        roots_with_imprecision.append((Kp(r[0]).add_bigoh(m), Kp(r[1]).add_bigoh(m)))
    return roots_with_imprecision,double
    


def precompute_Ln_series(n,p,prec):
    """
    Compute approximations of the power series L_m(ζ + pt) for m=0,...,n
    and roots of unity ζ.

    INPUT:
        - ``n`` -- a nonnegative integer
        - ``p`` -- a prime
        - ``prec`` -- a nonnegative integer representing the desired precision
    
    OUTPUT: a list of lists of polynomials f[m][residue] approximating the
        power series L_m(ζ + pt) with precision ``prec`` for m=0,...,n,
        where ζ is the root of unity reducing to ``residue`` mod p for
        the residues 2,...,p-1.

    """

    δ = 0 if p > n else 1 + (n-1)//(p-1)  # maximum precision loss from B_k/k! factors
    Kp = Qp(p,prec+δ)
    R = PolynomialRing(Kp, names='t')
    g,k0 = polylog_data(n,p,prec+δ)

    Ln_series = [[None]*p for m in range(n+1)]
    for residue in range(1,p):
        ζ = Kp.teichmuller(residue)
        log_series = R([0] + [(-(-p)^k/(k*ζ^k)).add_bigoh(prec+δ) for k in range(1,k0)])
        Ln_series[0][residue] = log_series
        if residue == 1:
            continue
        for m in range(1,n+1):
            Li_series = compute_polylog_series(residue, m, p, prec+δ, g, k0)
            Lm_series = 0
            for k in range(m):
                if k%2==0 or k==1: # odd Bernoulli numbers except B_1 are zero
                    Lm_series += (bernoulli(k)/factorial(k) * log_series^k * Li_series[m-k]).truncate(k0)
            Ln_series[m][residue] = Lm_series
    
    return Ln_series

def Ln_functions(n,p,prec):
    """
    The functions Lₘ(z) := ∑_{k=1}^m B_k/k! log(z)^k Li_{m-k}(z) on X(ℤₚ)
    for m=1,...,n.
    
    INPUT:
        - ``n`` -- a nonnegative integer
        - ``p`` -- a prime
        - ``prec`` -- p-adic precision parameter
    
    OUTPUT: a list of lambda functions L_1,...,L_n

    """

    Kp = Qp(p,prec)
    g,k0 = polylog_data(n,p,prec)
    Li = [lambda z,m=m: fast_polylog(z,m,p,prec,g,k0) for m in range(n+1)]
    return [lambda z,m=m: sum(bernoulli(k)/factorial(k) * log(Kp(z))^k*Li[m-k](z) for k in range(m)) for m in range(1,n+1)]
