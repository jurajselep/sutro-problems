"""Exact tier-budget Pareto probe for fixed read-before-write SSA traces."""
import argparse
from dataclasses import dataclass
from pathlib import Path
import sys

import numpy as np
from scipy.optimize import Bounds, LinearConstraint, milp
from scipy.sparse import lil_matrix
from ortools.graph.python import min_cost_flow

sys.path.insert(0, str(Path(__file__).resolve().parents[4]))
import matmul
from matmul import matmul as mm


@dataclass
class Version:
    birth: int
    last: int
    reads: int = 0


class Trace:
    def __init__(self, source):
        inputs, ops, outputs = mm._parse(source)
        self.versions = [Version(0, 0) for _ in inputs]
        self.ops = []
        mem = dict(zip(inputs, range(len(inputs))))
        for t, (op, args) in enumerate(ops, 1):
            dst, *src = args
            if op != "copy" and len(src) == 1:
                src.insert(0, dst)
            operands = [mem[a] for a in src]
            for j in operands:
                self.use(j, 2 * t - 1)
            j = len(self.versions)
            self.versions.append(Version(2 * t, 2 * t))
            self.ops.append((op, j, operands))
            mem[dst] = j
        self.exits = [mem[a] for a in outputs]
        for j in self.exits:
            self.use(j, 2 * len(ops) + 1)
        self.total = sum(v.reads for v in self.versions)

    def use(self, j, tick):
        self.versions[j].last = tick
        self.versions[j].reads += 1

    def independent(self, cap):
        end = 2 * len(self.ops) + 2
        flow = min_cost_flow.SimpleMinCostFlow()
        for t in range(end):
            flow.add_arc_with_capacity_and_unit_cost(t, t + 1, cap, 0)
        for v in self.versions:
            flow.add_arc_with_capacity_and_unit_cost(v.birth, v.last + 1, 1, -v.reads)
        flow.set_node_supply(0, cap)
        flow.set_node_supply(end, -cap)
        assert flow.solve() == flow.OPTIMAL
        return self.total + flow.optimal_cost()

    def joint(self, caps, fixed, limit):
        n = len(self.versions)
        ticks = sorted({v.birth for v in self.versions})
        weights = np.array([v.reads for v in self.versions])
        matrix = lil_matrix((n + 2 * len(ticks) + 1, 2 * n))
        for j in range(n):
            matrix[j, j] = matrix[j, n + j] = 1
        for k, t in enumerate(ticks):
            for j, v in enumerate(self.versions):
                if v.birth <= t <= v.last:
                    matrix[n + 2 * k, j] = 1
                    matrix[n + 2 * k + 1, n + j] = 1
        matrix[-1, :] = np.tile(weights, 2)
        reserved = self.total - fixed
        upper = [1] * n + list((caps[0], caps[1] - caps[0])) * len(ticks) + [reserved]
        lower = [0] * (len(upper) - 1) + [reserved]
        objective = -np.concatenate((weights, np.zeros(n)))
        result = milp(objective, integrality=np.ones(2 * n),
                      bounds=Bounds(0, 1),
                      constraints=LinearConstraint(matrix.tocsc(), lower, upper),
                      options={"time_limit": limit, "mip_rel_gap": 0})
        if result.x is None:
            return str(result.message), None, None, None
        colors = np.rint(result.x).astype(int).reshape(2, n)
        addresses = self.color(caps, colors)
        attained = self.total - round(-result.fun)
        self.check_recoloring(addresses, caps, fixed, attained)
        bound = self.total - int(np.floor(-result.mip_dual_bound + 1e-6))
        return ("OPTIMAL" if result.status == 0 else str(result.message),
                attained, bound, addresses)

    def color(self, caps, colors):
        last = {}
        addresses = []
        for j, v in enumerate(self.versions):
            if colors[0][j]:
                candidates = range(1, caps[0] + 1)
            elif colors[1][j]:
                candidates = range(caps[0] + 1, caps[1] + 1)
            else:
                candidates = [caps[1] + j + 1]
            addr = next(a for a in candidates if last.get(a, -1) < v.birth)
            addresses.append(addr)
            last[addr] = v.last
        return addresses

    def render(self, addresses):
        def addr_line(indices):
            return ",".join(str(addresses[j]) for j in indices)
        lines = [addr_line(range(32))]
        lines.extend(f"{op} {addr_line([j, *src])}" for op, j, src in self.ops)
        lines.append(addr_line(self.exits))
        return "\n".join(lines) + "\n"

    def check_recoloring(self, addresses, caps, high, medium):
        for cap, expected in zip(caps, (medium, high)):
            slots = [j for _, _, src in self.ops for j in src] + self.exits
            assert sum(addresses[j] > cap for j in slots) == expected
        assert isinstance(matmul.score_4x4(self.render(addresses)), int)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("paths", type=Path, nargs="+")
    parser.add_argument("--caps", type=int, nargs=2, default=[16, 25])
    parser.add_argument("--limit", type=float, default=5)
    parser.add_argument("--slack", type=int, default=0,
                        help="also try this many reads above the separate high-tier minimum")
    parser.add_argument("--witness-dir", type=Path)
    args = parser.parse_args()
    for path in args.paths:
        source = path.read_text()
        score = matmul.score_4x4(source)
        trace = Trace(source)
        low, high = [trace.independent(cap) for cap in args.caps]
        for extra in range(args.slack + 1):
            fixed = high + extra
            status, attained, lower_bound, addresses = trace.joint(args.caps, fixed, args.limit)
            print(f"{path.name} score={score} independent=({low},{high}) fixed_Rhi={fixed} "
                  f"joint_Rlo={attained} lower_bound={lower_bound} status={status}", flush=True)
            if addresses and args.witness_dir:
                name = f"{path.stem}_Rhi{fixed}.ir"
                (args.witness_dir / name).write_text(trace.render(addresses))


if __name__ == "__main__":
    main()
