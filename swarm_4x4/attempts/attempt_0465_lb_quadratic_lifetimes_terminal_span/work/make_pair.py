from pathlib import Path

inputs, *ops, exits = Path("candidate/best_4x4.ir").read_text().splitlines()
assert ops[-1] == "add 4,22,4"
assert 18 not in set(map(int, exits.split(",")))
output_addresses = set(map(int, exits.split(",")))
for doubling, name in [("add 18,18,18", "torsion"), ("copy 18,18", "primitive")]:
    # Read q while it is still at 22. Keep the temporary 2q cheap through the
    # subtraction so the final read above the cut threshold is the only one.
    splice = ["add 18,22,22", "copy 62,18", "sub 4,4,18", doubling]
    # Dead cheap values are still credited by the relaxation. Explicitly clear
    # them so only the candidate carrier and completed outputs generate free rows.
    splice += [f"sub {address},4,4" for address in range(1, 26)
               if address not in output_addresses | {18}]
    splice += ["add 4,4,62"]
    Path(f"work/{name}.ir").write_text("\n".join([inputs, *ops, *splice, exits]) + "\n")

assert ops[-2] == "add 1,40,1"
assert {18, 19}.isdisjoint(output_addresses)
splice = []
for output, q, cheap, high in [(1, 40, 19, 63), (4, 22, 18, 62)]:
    splice += [f"add {cheap},{q},{q}", f"copy {high},{cheap}",
               f"sub {output},{output},{cheap}", f"add {cheap},{cheap},{cheap}"]
splice += [f"sub {address},4,4" for address in range(1, 26)
           if address not in output_addresses | {18, 19}]
splice += ["add 1,1,63", "add 4,4,62"]
Path("work/two_generators.ir").write_text("\n".join([inputs, *ops, *splice, exits]) + "\n")
