"""The table for the unit circle and the numerical constants of the text.

For d = 2 the keys fill an arc, listed by angle. Lemma "From densities to
heads" then bounds R_sep and R_sh from below by explicit integrals. Nothing
here is used in a proof.

Run it with `python compute.py`. It needs the standard library and the file
ouropen_emit.py, which lies next to it. That helper collects the values,
stops if a check fails and writes numbers.json into the same folder.
"""
from math import cos, e, exp, gamma, lgamma, log, pi, sin, sqrt, tan

from ouropen_emit import Emitter  # writes the results to numbers.json

BETAS = [('a', 4), ('b', 10), ('c', 100), ('d', 1000)]
# ROUND is a relative margin for rounding errors in double precision, where
# one operation has a relative error of at most 2^-53. We take cos and exp to
# be accurate to a few units in the last place. An exponent beta (cos - cos)
# with beta <= 1000 then has an absolute error below 1e-11, which is also a
# bound for the relative error of its exponential. All terms are positive, so
# a sum of at most 60000 of them adds a relative error of at most
# 60000 * 2^-53 < 1e-11. In all this is below 1e-10. The bound for one term
# fails where the exponential is so small that it loses digits or becomes 0,
# as near the angle pi for beta = 1000. There the absolute error of a term is
# below 1e-300. The sums are at least 1e-5, because their first terms are, so
# these errors change them by a relative amount below 1e-290.
MARGIN = -9
ROUND = 1 + 10.0**MARGIN
POINTS = 4000  # of the trapezoidal rule for C


def constant(beta):
    """C = e^beta / Phi_2(beta), by the trapezoidal rule on the circle.

    With m points the rule gives I_0 + 2 (I_m + I_2m + ...) for the mean I_0
    of e^(beta cos), where I_k is the modified Bessel function at beta. Since
    I_k <= (beta/2)^k / k! * e^(beta^2 / (4k)), the other terms are below
    e^-4000 for m = 4000 and beta <= 1000. The program checks this for each
    beta of the table. So the value is too small by a relative error far below
    the rounding errors, and ROUND covers both where the gain divides by 2C.
    """
    m = POINTS
    return m / sum(exp(-beta * (1 - cos(2*pi*j/m))) for j in range(m))


def arc_value(beta, lead, m=20000):
    """Best L / (integral over [0, L] of e^(beta (cos(lead+u) - cos lead))).

    The keys fill an arc of length L and each query is ahead of its key by
    the angle lead. With lead = 0 every query equals its key. Simpson's rule
    on m steps, over all even numbers of steps.

    The value is a lower bound: the integral is replaced by an upper bound.
    The integrand is f = e^(beta p) with a function p whose derivatives lie
    between -1 and 1. So its fourth derivative is at most quartic * f, and f
    is at most e^(beta h) times its value at the middle of a double step.
    Simpson's rule on a double step has an error of at most h^5 / 90 times
    the largest fourth derivative there. ROUND covers the rounding errors.
    """
    quartic = beta**4 + 6*beta**3 + 7*beta**2 + beta
    # Without the bound 2 pi - 2 lead some earlier key would score higher.
    top = 2*pi - 2*lead if lead else 2*pi * (1 - 1e-6)
    h = top / m
    f = [exp(beta * (cos(lead + j*h) - cos(lead))) for j in range(m + 1)]
    total, best = 0.0, 0.0
    for j in range(2, m + 1, 2):
        total += h/3 * (f[j - 2] + 4*f[j - 1] + f[j])
        total += h**5/90 * quartic * exp(beta*h) * f[j - 1]
        best = max(best, j*h / (total * ROUND))
    return best


def best_lead():
    """The solution of tan(lead) = pi - lead between 0 and pi/2."""
    low, high = 1.0, 1.3
    for _ in range(80):
        mid = (low + high) / 2
        low, high = (mid, high) if tan(mid) < pi - mid else (low, mid)
    return low


def ball(m):
    """The volume of the unit ball of R^m."""
    return pi**(m/2) / gamma(m/2 + 1)


def chain_constant(d):
    """K_d = 3 kappa_d (d / a_d)^(1/2)."""
    n = d - 1
    a = 64.0**-n * 2.0**-(d + 2) * ball(n)**2 * n**(-n/2)
    return 3 * ball(d) * sqrt(d / a)


def log_chain_constant(d):
    """log K_d, from the same formula."""
    def log_ball(m):
        return m/2 * log(pi) - lgamma(m/2 + 1)
    n = d - 1
    log_a = (-n * log(64) - (d + 2) * log(2) + 2 * log_ball(n)
             - n/2 * log(n))
    return log(3) + log_ball(d) + (log(d) - log_a) / 2


def down(x, digits=1):
    """x rounded down to the given number of decimals."""
    return f'{int(x * 10**digits) / 10**digits:.{digits}f}'


if __name__ == '__main__':
    out = Emitter()
    lead = best_lead()
    slope = 2 * (pi - lead) * sin(lead)
    out.emit('margin', f'10^{{{MARGIN}}}')
    for name, beta in BETAS:
        c = constant(beta)
        # The logarithm of the bound for I_m in the docstring of constant.
        tail = (POINTS * log(beta / 2) - lgamma(POINTS + 1)
                + beta**2 / (4*POINTS))
        out.check(f'trapezoidal rule below e^-4000, beta={beta}',
                  tail < -4000)
        shared, separate = arc_value(beta, 0), arc_value(beta, lead)
        out.check(f'shared arc between C and 2C, beta={beta}',
                  c < shared < 2*c)
        out.check(f'separate arc above 2C, beta={beta}', separate > 2*c)
        out.emit(f'C{name}', f'{c:.2f}')
        out.emit(f'shared{name}', down(shared))
        out.emit(f'separate{name}', down(separate))
        out.emit(f'gain{name}', down(separate / (2*c * ROUND)))
    out.check('slope about 3.64', abs(slope - 3.64) < 0.005)
    out.check('lead about 1.11', abs(lead - 1.11) < 0.005)
    # The upper bound e (1 + K_d beta^(d/2)) and the bound e^(2 beta).
    two, three = chain_constant(2), chain_constant(3)
    out.check('K_2 about 213', abs(two - 213) < 0.5)
    out.check('K_3 about 3547', abs(three - 3547) < 0.5)
    out.check('d = 2: smaller than e^(2 beta) at beta = 4',
              e * (1 + 4*two) < exp(8))
    out.check('d = 3: smaller than e^(2 beta) at beta = 6',
              e * (1 + 6**1.5 * three) < exp(12))
    out.check('d = 3: larger than e^(2 beta) at beta = 5',
              e * (1 + 5**1.5 * three) > exp(10))
    out.check('log K_3 agrees', abs(log_chain_constant(3) - log(three)) < 1e-9)
    # Logarithms, since the numbers for d = 64 and d = 128 are very large.
    for d in (64, 128):
        out.check(f'd = {d}, beta = 16: larger than e^(2 beta)',
                  1 + log_chain_constant(d) + d/2 * log(16) > 32)
    out.save()
