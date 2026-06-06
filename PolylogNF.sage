
# from https://github.com/martinluedtke/RefinedCK
load("RefinedCK.sage")
load("Zproots.sage")

# from https://github.com/steffenmueller/LinQC
load("Solve_p-adic_systems.sage")


############# K imaginary quadratic, S Galois-stable of size 1 #################

def imagquad_stable_depth1_locus_offdiag(p,prec):
    """
    Compute the off-diagonal part of the Chabauty—Kim locus X(O_K ⊗ ℤₚ)_{S,1}
    for K imaginary quadratic and S Galois-stable of size 1.

    Equations:
          log(z₁) = log(z₂)
        log(1-z₁) = log(1-z₂)

    The off-diagonal solutions are ((1-η)/(ζ-η), ζ * (1-η)/(ζ-η)) where ζ,η
    are roots of unity with ζ,η ≠ 1 and ζ ≠ η.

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
                residues = [lift(z)%p for z in [z1,z2]]
                ζs = [Kp.teichmuller(z) for z in [z1,z2]]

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
    we can solve for the coefficients c₃ and c₄.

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

    The equations are:
        L₄(z₁) + L₄(z₂) = c_{4,1} log(z₁)(L₃(z₁) - L₃(z₂))
        L₄(z₁) - L₄(z₂) = c_{4,2} log(z₁)(L₃(z₁) + L₃(z₂))
    """

    p = parent(z1).prime()
    prec = z1.precision_absolute()
    _,L2,L3,L4 = Ln_functions(4,p,prec)
    c41 = (L4(z1) + L4(z2))/(log(z1)*(L3(z1) - L3(z2)))
    c42 = (L4(z1) - L4(z2))/(log(z1)*(L3(z1) + L3(z2)))
    return [c41, c42]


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
    
    OUTPUT: the list of p-adic coefficients [c_{4,1},c_{4,2}]
    
    """

    if p%5 != 1 and p%5 != 4:
        raise ValueError("p must be ±1 mod 5")
    Kp = Qp(p,prec)
    sqrt5 = sqrt(Kp(5))
    z1,z2 = (-1+sqrt5)/2, (-1-sqrt5)/2
    return realquad_integral_depth4_coeffs_from_known_sol(z1,z2)


def check_Qsqrt5_period_conjecture(p,prec=10):
    """
    Confirm that c_{σ₃}, c_{χ₃} ≠ 0 in ℚₚ by checking that L₃(z) + L₃(σz)
    L₃(z) - L₃(σz) are nonzero on the integral point (-1+√5)/2.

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
                    # print(double_roots,L) # debug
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
            # print(double_roots,L) # debug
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
    one can solve for c₂.

    INPUT:
        - ``z1,z2`` - p-adic numbers such that (z₁,z₂) satisfies the equations
    
    OUTPUT: the p-adic coefficient ``c2``
      
    """

    p = parent(z1).prime()
    prec = z1.precision_absolute()
    L1,L2 = Ln_functions(2,p,prec)
    return -2*L2(z1)/(log(z1)*L1(z2) - log(z2)*L1(z1))


def Qsqrt2_depth2_coeff(p,prec):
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
    linear system of equations is invertible.

    INPUT:
        - ``sols`` - a list of three pairs (z1,z2) of p-adic numbers
    
    OUTPUT: the list of p-adic coefficients c_{4,1}, c_{4,2}, c_{4,3}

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
    return list(coeffs)


def realquad_stable_depth4_coeffs_from_known_sols_2(sols):
    """
    Compute the coefficients c_{4,4},...,c_{4,7} in the second depth-4 function
    for K real quadratic and S Galois-stable of size 1.
    The coefficients form part of the input of ``realquad_stable_depth4_locus``.

    Each known solution (z₁,z₂) gives a linear equation for the coefficients.
    We need four known solutions for which the 4x4 matrix describing the
    linear system of equations is invertible.

    INPUT:
        - ``sols`` - a list of four pairs (z1,z2) of p-adic numbers
    
    OUTPUT: the list of p-adic coefficients c_{4,4},...,c_{4,7}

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
    return list(coeffs)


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
    
    OUTPUT: the list of p-adic coefficients c_{4,1},...,c_{4,7}
    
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
    
    OUTPUT: the list of p-adic coefficients c_{4,2}, c_{4,8}

    """

    p = parent(sols[0][0]).prime()
    prec = sols[0][0].precision_absolute()
    L1,L2,L3,L4 = Ln_functions(4,p,prec)
    M = matrix([log(z1)*(L3(z1)-L3(z2)), log(z1)^2*L2(z1)] for (z1,z2) in sols)
    rhs_vector = vector([L4(z1) + L4(z2) for (z1,z2) in sols])
    if M.determinant() == 0:
        raise ValueError("Cannot determine coefficients: matrix not invertible")
    coeffs = M.solve_right(rhs_vector)
    return list(coeffs)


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
    
    OUTPUT: the list of p-adic coefficients c_{4,4}, c_{4,9}

    """

    p = parent(sols[0][0]).prime()
    prec = sols[0][0].precision_absolute()
    L1,L2,L3,L4 = Ln_functions(4,p,prec)
    M = matrix([log(z1)*(L3(z1)+L3(z2)), log(z1)^2*L2(z1)] for (z1,z2) in sols)
    rhs_vector = vector([L4(z1) - L4(z2) for (z1,z2) in sols])
    if M.determinant() == 0:
        raise ValueError("Cannot determine coefficients: matrix not invertible")
    coeffs = M.solve_right(rhs_vector)
    return list(coeffs)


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
    
    OUTPUT: the list of p-adic coefficients [c42, c48, c44, c49]
    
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

def Qzeta8_depth2_locus_on_on(p,prec):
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
    
    OUTPUT: the locus as a list of quadruples of p-adic numbers

    """

    # (z,z,w,w) with (z,w) in the locus for K = Q(√2), S={(√2)}
    c2 = Qsqrt2_depth2_coeff(p,prec)
    return [(z,z,w,w) for (z,w) in realquad_stable_depth2_locus(p,prec,c2)]


def Qzeta8_depth2_locus_on_off(p,prec):
    """
    Compute the "on-off" part of the depth-2 Chabauty—Kim locus X(O_K ⊗ ℤₚ)_{S,2} 
    for K = ℚ(ζ₈), S = {(1-ζ₈)}, i.e. the set of quadruples (z₁,z₂,z₃,z₄) in
    X(O_K ⊗ ℤₚ)_{S,2} such that z₁=z₂ and z₃≠z₄.

    This is the set of quadruples (z,z,z₃,z₄) where (z₃,z₄) is of the form 
        ((1-η)/(ζ-η), ζ * (1-η)/(ζ-η)) 
    with ζ,η roots of unity with ζ,η ≠ 1 and ζ ≠ η 
    (as computed by ``imagquad_stable_depth1_locus_offdiag``),
    and z satisfies 
        -L₂(z₃) - L₂(z₄) + c₂(Li₁(z₃) log(z) - log(z₃) Li₁(z)) = 0,
        2L₂(z) + L₂(z₃) + L₂(z₄) = 0.

    The full locus is computed by ``Qzeta8_depth2_locus``.

    INPUT:
        - ``p`` -- a prime, must be ≡ 1 mod 8
        - ``prec`` -- p-adic precision
    
    OUTPUT: the locus as a list of quadruples of p-adic numbers

    """

    Kp = Qp(p,prec)
    c2 = Qsqrt2_depth2_coeff(p,prec)
    log_series,L1_series,L2_series = precompute_Ln_series(2,p,prec)
    L1,L2 = Ln_functions(2,p,prec)
    locus = []
    for (z3,z4) in imagquad_stable_depth1_locus_offdiag(p,prec):
        X3 = log(z3)
        Y3 = L1(z3)
        Z3 = L2(z3)
        Z4 = L2(z4)
        for residue in range(2,p):
            ζr = Kp.teichmuller(residue)
            for rt in Zproots(X3*L1_series[residue] - Y3*log_series[residue] + (Z3+Z4)/c2,prec):
                z1 = ζr + p*rt
                if 2*L2(z1) == -Z3-Z4:
                    locus.append((z1,z1,z3,z4))
    return locus

def Qzeta8_depth2_locus_off_off(p,prec):
    """
    Compute the "off-off" part of the depth-2 Chabauty—Kim locus X(O_K ⊗ ℤₚ)_{S,2} 
    for K = ℚ(ζ₈), S = {(1-ζ₈)}, i.e. the set of quadruples (z₁,z₂,z₃,z₄) in
    X(O_K ⊗ ℤₚ)_{S,2} such that z₁≠z₂ and z₃≠z₄.

    This is the set of quadruples (z₁,z₂,z₃,z₄) where (z₁,z₂) and (z₃,z₄) are 
    both of the form 
        ((1-η)/(ζ-η), ζ * (1-η)/(ζ-η)) 
    with ζ,η roots of unity with ζ,η ≠ 1 and ζ ≠ η 
    (as computed by ``imagquad_stable_depth1_locus_offdiag``),
    and in addition satisfy
        L₂(z₁) + L₂(z₂) + c₂(Li₁(z₃) log(z₁) - log(z₃) Li₁(z₁)) = 0,
        L₂(z₁) + L₂(z₂) + L₂(z₃) + L₂(z₄) = 0.

    The full locus is computed by ``Qzeta8_depth2_locus``.

    INPUT:
        - ``p`` -- a prime, must be ≡ 1 mod 8
        - ``prec`` -- p-adic precision
    
    OUTPUT: the locus as a list of quadruples of p-adic numbers

    """

    offdiag_pairs = imagquad_stable_depth1_locus_offdiag(p,prec)
    c2 = Qsqrt2_depth2_coeff(p,prec)
    L1,L2 = Ln_functions(2,p,prec)
    locus = []
    for (z1,z2) in offdiag_pairs:
        X1 = log(z1)
        Y1 = L1(z1)
        Z1 = L2(z1)
        Z2 = L2(z2)
        for (z3,z4) in offdiag_pairs:
            if Z1+Z2 == -L2(z3)-L2(z4) and Z1+Z2 == c2*(log(z3)*Y1 - L1(z3)*X1):
                locus.append((z1,z2,z3,z4))
    return locus


def Qzeta8_depth2_locus(p,prec):
    """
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
    
    OUTPUT: the CK locus as a list of quadruples of p-adic numbers

    """

    on_on = Qzeta8_depth2_locus_on_on(p,prec)
    on_off = Qzeta8_depth2_locus_on_off(p,prec)
    off_on = [(z3,z4,z1,z2) for (z1,z2,z3,z4) in on_off]
    off_off = Qzeta8_depth2_locus_off_off(p,prec)
    return on_on + on_off + off_on + off_off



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


def S3_orbit(z):
    # {2,-1,1/2} and {ζ_6, ζ_6^{-1}} are orbits with nontrivial S3-stabiliser
    if z == -1:
        return [z, 1-z, 1/(1-z)]
    elif z == 2:
        return [z, 1-z, 1/z]
    elif z == 1/2:
        return [z, 1/z, 1-1/z]
    elif z^6 == 1 and z^2 != 1 and z^3 != 1:
        return [z,1/z]
    else:
        return [z, 1-z, 1/z, 1/(1-z), (z-1)/z, z/(z-1)]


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
