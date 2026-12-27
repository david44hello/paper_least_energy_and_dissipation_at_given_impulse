#!/usr/bin/env python3
"""Check the rounded values in the Gaussian dipole example by rational bounds."""
# Copyright (C) Dave Goel 2026--now. See LICENSE.
from argparse import ArgumentParser
from fractions import Fraction as Q


def require(condition, reason):
    if not condition:
        raise ArithmeticError(reason)


def atan_inverse(denominator, length):
    """Adjacent partial sums of arctan(1/denominator), even length first."""
    require(denominator > 1 and length > 0 and length % 2 == 0, "arctangent range")
    terms = [Q((-1)**k, (2*k+1)*denominator**(2*k+1)) for k in range(length+1)]
    return sum(terms[:-1]), sum(terms)


def pi_bounds():
    """Machin's identity for pi with alternating remainders."""
    a_lo, a_hi = atan_inverse(5, 18)
    b_lo, b_hi = atan_inverse(239, 6)
    return 16*a_lo - 4*b_hi, 16*a_hi - 4*b_lo


def sine_squared(power):
    """Bounds for sin(5 pi / (2p)) squared, p = 3, 4, 5."""
    if power == 3:
        return Q(1, 4), Q(1, 4)
    if power == 4:
        lower, upper = Q("1.41421356237309504"), Q("1.41421356237309505")
        require(lower**2 < 2 < upper**2, "square root of two")
        return (2 + lower)/4, (2 + upper)/4
    require(power == 5, "unlisted power")
    return Q(1), Q(1)


def verify_moment(power, rounded):
    """Raise the positive fraction to 2p so every exponent is integral."""
    moment = Q(1)
    for k in range(power):
        moment *= Q(5, 2) + k
    pi_lo, pi_hi = pi_bounds()
    sin_lo, sin_hi = sine_squared(power)
    factor = 12**(2*power) * (2*power-5)**(2*power-5) * (5/moment)**5
    lower = factor * (sin_lo/pi_hi)**power
    upper = factor * (sin_hi/pi_lo)**power
    half = Q(1, 20000)
    require(0 < rounded-half and (rounded-half)**(2*power) < lower <= upper
            < (rounded+half)**(2*power), "weighted impulse fraction")


def series_bounds(radius, length=24):
    """Enclose exp(-x²/2) and J(x)/x³ at x = radius.

    The terms of the second series are those of the first divided by 2k+3.
    After k = 1 the absolute terms decrease for 0 < x < 2. The remainder
    is bounded by the next term, also after integration on the unit interval.
    """
    require(0 < radius < 2 and length >= 2 and length % 2 == 0, "series range")
    term, exp_lower, mean_lower = Q(1), Q(0), Q(0)
    for k in range(length):
        exp_lower += term
        mean_lower += term / (2*k+3)
        term *= -radius**2 / (2*(k+1))
    return exp_lower, exp_lower+term, mean_lower, mean_lower+term/(2*length+3)


def sign(radius):
    """Sign of 2 exp(-x²/2) - 3 J(x)/x³."""
    exp_lo, exp_hi, mean_lo, mean_hi = series_bounds(radius)
    if 2*exp_lo > 3*mean_hi:
        return 1
    require(2*exp_hi < 3*mean_lo, "stationarity sign unresolved")
    return -1


def peak_interval():
    lower, upper = Q("1.74745"), Q("1.74755")
    require(sign(lower) == 1 and sign(upper) == -1, "stationarity bracket")
    for _ in range(12):
        middle = (lower + upper)/2
        if sign(middle) == 1:
            lower = middle
        else:
            upper = middle
    return lower, upper


def verify_peak():
    """At the positive stationary point B² = 256 x⁶ exp(-2x²)/(9 pi)."""
    lower, upper = peak_interval()
    pi_lo, pi_hi = pi_bounds()
    exp_lo = series_bounds(upper)[0]
    exp_hi = series_bounds(lower)[1]
    require(0 < exp_lo <= exp_hi, "exponential interval")
    bound_lo = 256 * lower**6 * exp_lo**4 / (9*pi_hi)
    bound_hi = 256 * upper**6 * exp_hi**4 / (9*pi_lo)
    require(Q("0.75755")**2 < bound_lo <= bound_hi < Q("0.75765")**2,
            "captured fraction")
    return lower, upper


def self_test():
    lower, upper = pi_bounds()
    require(Q("3.14159265358979") < lower < upper < Q("3.14159265358980"),
            "pi interval")
    require(sign(Q(1)) == 1 and sign(Q("1.9")) == -1, "sign tests")
    try:
        verify_moment(5, Q("0.9022"))
    except ArithmeticError as exc:
        require(str(exc) == "weighted impulse fraction", "unexpected test failure")
    else:
        raise AssertionError("incorrect rounding accepted")
    print("PASS rational bound tests")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--test", action="store_true")
    args = parser.parse_args()
    if args.test:
        return self_test()
    for power, rounded in [(3, "0.6063"), (4, "0.8959"), (5, "0.9023")]:
        verify_moment(power, Q(rounded))
        print(f"PASS squared impulse fraction for p = {power} rounds to {rounded}")
    lower, upper = verify_peak()
    print(f"PASS positive stationary radius in ({lower}, {upper})")
    print("PASS radius ratio rounds to 1.7475 and captured energy to 75.76%")


if __name__ == "__main__":
    main()
