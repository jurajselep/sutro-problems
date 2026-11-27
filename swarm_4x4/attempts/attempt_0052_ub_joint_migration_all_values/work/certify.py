"""Produce or replay an exact integer lower-bound certificate for one fixed migration model.

Usage: python certify.py [--replay] certificate.npz ROOT SEED OUTPUT [migrate options].
"""

import json
from pathlib import Path
import sys
from unittest.mock import patch

import numpy as np
from scipy.optimize import linprog
import migrate


def integer(values):
    values = np.asarray(values)
    rounded = values.astype(np.int64)
    if not np.array_equal(values, rounded):
        raise ValueError("The model has a nonintegral coefficient")
    return rounded


def check(c, model, p, q, scale):
    # p is free and q <= 0 since constraints are Gx <= h in a minimization.
    if model["bounds"] != (0, 1) or any(q > 0) or scale <= 0:
        raise ValueError("Invalid multiplier sign or box bounds")
    eq = model["A_eq"].copy()
    le = model["A_ub"].copy()
    for matrix in (eq, le):
        matrix.data = integer(matrix.data)
        if np.any(np.abs(matrix.data) > 1):
            raise ValueError("Model coefficient outside [-1,1]")
    cost = integer(c)
    erhs = integer(model["b_eq"])
    irhs = integer(model["b_ub"])
    if (
        scale > 10**8
        or max(np.abs(p).max(), np.abs(q).max()) > 10**9
        or (eq.shape[0] + le.shape[0]) > 10**7
        or max(np.abs(cost)) > 1000
    ):
        raise ValueError("Integer-matrix arithmetic would exceed the supported range")
    reduced = scale * cost - eq.T @ p - le.T @ q
    # Convert before summation, as a sum over many individually safe int64s can exceed int64.
    total = sum(int(x) * int(y) for x, y in zip(erhs, p, strict=True))
    total += sum(int(x) * int(y) for x, y in zip(irhs, q, strict=True))
    total += sum(int(x) for x in reduced if x < 0)
    return {
        "dual_numerator": total,
        "denominator": scale,
        "integer_lower_bound": -(-total // scale),
    }


def main():
    replay = sys.argv[1] == "--replay"
    if replay:
        sys.argv.pop(1)
    destination = Path(sys.argv.pop(1))

    def certified(c, **model):
        if replay:
            with np.load(destination, allow_pickle=False) as data:
                p, q, scale = (
                    integer(data["eq"]),
                    integer(data["le"]),
                    int(data["scale"]),
                )
        else:
            result = linprog(c, **model)
            if not result.success:
                raise ValueError(result.message)
            scale = 1_000_000
            p = np.rint(result.eqlin.marginals * scale).astype(np.int64)
            q = np.minimum(0, np.rint(result.ineqlin.marginals * scale)).astype(
                np.int64
            )
        bound = check(c, model, p, q, scale)
        print(
            json.dumps({"certificate": destination.name, "replay": replay, **bound}),
            flush=True,
        )
        if replay:
            raise SystemExit(0)
        np.savez_compressed(destination, eq=p, le=q, scale=scale)
        return result

    with patch.object(migrate, "linprog", certified):
        migrate.main()


if __name__ == "__main__":
    main()
