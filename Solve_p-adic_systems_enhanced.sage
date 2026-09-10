# from https://github.com/steffenmueller/LinQC
load("Solve_p-adic_systems.sage")

def two_variable_padic_system_solver(G, H, p, prec1, prec2):
    r"""
    Solve systems of two `p`-adic polynomials in two variables
    by combining naive lifting of roots with the multivariable
    Hensel's lemma. See Appendix A, Algorithm 1 (4) of [BBBM19].

    Optimised version: after each step of naive lifting, evaluate the
    Jacobian determinant at every candidate root.  Nonsingular roots
    (det J not divisible by p) are immediately switched to Hensel /
    Newton lifting, avoiding further O(p^2) enumeration per root.
    Only singular roots continue the naive lifting loop.

    AUTHOR:
            - Francesca Bianchi (original)
    INPUT:
    - ``G``, ``H`` -- polynomials over `\ZZ_p`, normalised so
      that the minimal valuation of the coefficients is `0`.
    - ``p`` -- the prime of the first input.
    - ``prec1`` -- precision for initial naive lifting.
    - ``prec2`` -- the `p`-adic precision at which we would like to
      compute the roots of `G` and `H`. `prec2` should be at most
      equal to the precision of the coefficients of `G` and `H`.
    OUTPUT:
    A tuple consisting of:
    - A list `L` of common roots in `Qp(p, prec2')^2` of `G` and `H`
      (each root is returned as a `2`-tuple, where the `i`-th entry
      corresponds to the `i`-th variable; prec2' is an integer `\le prec2`).
    - an integer `n`: the number of roots in `L` which might not lift to
      a root in `\QQ_p^2` or might not lift uniquely. In particular, if `n`
      is zero, then there is a bijection between `L` and the common roots of
      `G` and `H`.
      If `n` is positive, then the roots in `L` which force `n` to be
      positive are returned modulo `p^{prec1-3}`.
    EXAMPLES:
    An example with no double roots modulo `p` (the same example as `hensel_lift_n`)::
        sage: _.<s, t> = PolynomialRing(Qp(5, 10))
        sage: f1 = s + t - 2*s*t
        sage: f2 = s - t
        sage: a, b = two_variable_padic_system_solver(f1,f2, 5, 4, 10)
        sage: print a
        [(1 + O(5^10), 1 + O(5^10)), (0, 0)]
        sage: print b
        0
    An example with double roots modulo `p` (the same example as `hensel_lift_n`)::
        sage: _.<s, t> = PolynomialRing(Qp(5, 10))
        sage: f1 = s - 11* t + 5*s*t
        sage: f2 = s - t
        sage: a, b = two_variable_padic_system_solver(f1, f2, 5, 6, 10)
        sage: print a
        [(2 + O(5^5), 2 + O(5^5)), (0, 0)]
        sage: print b
        0
    An example of an actual double root::
        sage: _.<s, t> = PolynomialRing(Qp(5, 10))
        sage: f1 = s*t
        sage: f2 = s - t
        sage: a, b = two_variable_padic_system_solver(f1, f2, 5, 6, 10)
        sage: print a
        [(O(5^3), O(5^3))]
        sage: print b
        1
    """
    K = Qp(p, prec2)
    x, y = G.variables()
    Zxy = PolynomialRing(ZZ, ['x','y'])
    x, y = Zxy.gens()
    gprec = Zxy(G)
    hprec = Zxy(H)

    # Integer-polynomial Jacobian (for fast evaluation at integer points)
    gx = gprec.derivative(x); gy = gprec.derivative(y)
    hx = hprec.derivative(x); hy = hprec.derivative(y)
    def _det_J(ax, ay):
        return gx(ax,ay)*hy(ax,ay) - gy(ax,ay)*hx(ax,ay)

    # Hensel/Newton lifting from an integer root r0 to precision prec2
    def _hensel_lift(r0, flist, flistnew, Jlist, K, p, prec2):
        r0 = [ZZ(r0[0]), ZZ(r0[1])]
        r = [ZZ(r0[0]), ZZ(r0[1])]
        valuesval = [F(*r).valuation() for F in flistnew]
        min_val = min(valuesval)
        ord_det_J = M(*r).valuation()
        if min_val == infinity:
            return (K(ZZ(r0[0])), K(ZZ(r0[1])))
        rt_info_0 = min_val - 2*ord_det_J
        rt_info_1 = ord_det_J
        if rt_info_0 <= 0:
            return None
        i_l = matrix(len(flist), 1, r0)
        Jeval = matrix(len(flistnew), len(flistnew), [f(*r0) for f in Jlist])
        B = Jeval.transpose() * Jeval
        k = 0
        while k < ceil(log(RR((prec2 - rt_info_1) / rt_info_0)) / log(2.)) + 1 \
              and (Jeval.transpose() * Jeval).determinant() != 0:
            A = matrix(len(flistnew), 1, [-f(*r) for f in flistnew])
            i_l = i_l + ~B * Jeval.transpose() * A
            r = [i_l[0,0], i_l[1,0]]
            k += 1
            Jeval = matrix(len(flistnew), len(flistnew), [f(*r) for f in Jlist])
            B = Jeval.transpose() * Jeval
        return (K(i_l[0][0]), K(i_l[1][0]))

    # --- Determine working precision for p-adic Jacobian evaluation ---
    flist = [G, H]
    precvec = []
    for F in flist:
        R1 = F.parent()
        F1 = R1.base_ring()
        if F1.is_exact():
            precision1 = prec2
        else:
            precision1 = F1.precision_cap()
            if prec2 > F1.precision_cap():
                print('Cannot get %s digits of precision due to precision of inputs of f1; raise precision of inputs' % prec2)
            if prec2 < F1.precision_cap():
                precision1 = prec2
        precvec.append(precision1)
    precision = min(precvec)
    slist = list(var('s%d' % i) for i in (1..len(flist)))
    s = ''
    for i in range(len(flist)):
        s += str(slist[i]) + ','
    a = s[0:len(s)-1]
    R = Qp(p, precision, 'capped-rel')[a]
    flistnew = [R(F) for F in flist]
    Jlist = []
    for F in flistnew:
        for cars in list(flistnew[0].parent().gens()):
            Jlist.append(F.derivative(cars))
    J = matrix(len(flistnew), len(flistnew), Jlist)
    M = J.determinant()

    # --- Naive lifting with early Hensel switching ---
    actual_roots = []
    # Working copies for the naive loop (updated each step)
    sols = []
    fct_list = []
    new_list = []
    x, y = Zxy.gens()  # reset symbols after polynomial ring creation

    for i in range(1, prec1 + 1):
        modulus_one_less = p^(i-1)
        tempsols = []
        temp_new_list = []
        temp_fct_list = []
        if i == 1:
            for k1 in range(p):
                for j1 in range(p):
                    if gprec(k1, j1) % p == 0 and hprec(k1, j1) % p == 0:
                        tempsols.append(vector([ZZ(k1), ZZ(j1)]))
                        temp_fct_list.append([gprec, hprec])
                        temp_new_list.append(vector([ZZ(k1), ZZ(j1)]))
            sols = tempsols
            fct_list = temp_fct_list
            new_list = temp_new_list
        else:
            for ind in range(len(sols)):
                gnew = Zxy(fct_list[ind][0](sols[ind][0] + p*x, sols[ind][1] + p*y) / p)
                hnew = Zxy(fct_list[ind][1](sols[ind][0] + p*x, sols[ind][1] + p*y) / p)
                for k1 in range(p):
                    for j1 in range(p):
                        if gnew(k1, j1) % p == 0 and hnew(k1, j1) % p == 0:
                            xnew = new_list[ind][0] + k1 * modulus_one_less
                            ynew = new_list[ind][1] + j1 * modulus_one_less
                            tempsols.append(vector([ZZ(k1), ZZ(j1)]))
                            temp_fct_list.append([gnew, hnew])
                            temp_new_list.append([xnew, ynew])
            sols = tempsols
            fct_list = temp_fct_list
            new_list = temp_new_list

        # --- Partition: nonsingular -> Hensel, singular -> keep naive lifting ---
        still_singular_sols = []
        still_singular_fct = []
        still_singular_new = []
        for idx in range(len(new_list)):
            nx, ny = new_list[idx][0], new_list[idx][1]
            if _det_J(nx, ny) % p != 0:
                # Nonsingular: switch to Hensel immediately
                r = _hensel_lift([nx, ny], flist, flistnew, Jlist, K, p, prec2)
                if r is not None:
                    actual_roots.append(r)
            else:
                still_singular_sols.append(sols[idx])
                still_singular_fct.append(fct_list[idx])
                still_singular_new.append(new_list[idx])
        sols = still_singular_sols
        fct_list = still_singular_fct
        new_list = still_singular_new

    # --- Singular roots: deduplicate and attempt Hensel ---
    dedup_prec = prec1 - 3
    if dedup_prec > 0:
        sols_padic = [(K(x) + O(p^dedup_prec), K(y) + O(p^dedup_prec)) for (x, y) in new_list]
        sols_padic = sorted(set(sols_padic))
    else:
        sols_padic = [(K(x), K(y)) for (x, y) in new_list]

    double_count = 0
    for r in sols_padic:
        r_int = [ZZ(r[0]), ZZ(r[1])]
        valuesval = [F(*r_int).valuation() for F in flistnew]
        min_val = min(valuesval)
        ord_det_J = M(*r_int).valuation()
        if min_val > 2 * ord_det_J:
            lifted = _hensel_lift(r_int, flist, flistnew, Jlist, K, p, prec2)
            if lifted is not None:
                actual_roots.append(lifted)
            else:
                actual_roots.append(r)
                double_count += 1
        else:
            actual_roots.append(r)
            double_count += 1

    return actual_roots, double_count

