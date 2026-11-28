from itertools import permutations

# Standard Strassen M1..M7, output indices in row-major order.
USE = (
    ((0, 1), (3, 1)),
    ((2, 1), (3, -1)),
    ((1, 1), (3, 1)),
    ((0, 1), (2, 1)),
    ((0, -1), (1, 1)),
    ((3, 1),),
    ((0, 1),),
)
COUNTS = [sum(any(o == out for o, _ in users) for users in USE)
          for out in range(4)]


def schedules():
    for order in permutations(range(7)):
        active = set()
        done = [0] * 4
        for index in order:
            if len(active) == 4:
                break
            remaining = tuple(USE[index])
            for routing in permutations(remaining):
                pending = set(active)
                ready = []
                for step, (out, sign) in enumerate(routing):
                    pending.add(out)
                    if done[out] + 1 == COUNTS[out]:
                        ready.append(out)
                    if len(pending) + (step + 1 < len(routing)) > 4:
                        break
                else:
                    if ready and len(pending) == 4:
                        continue
                    active = pending.difference(ready)
                    break
            else:
                break
            for out, sign in remaining:
                done[out] += 1
        else:
            yield order


if __name__ == "__main__":
    good = list(schedules())
    print(len(good), good[:10])
