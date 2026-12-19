"""Replay exact closure, branch search and the scope of sign-state sharing."""

from itertools import product
from random import Random

from autarky_activation_experiment import autarky, partials


def names(formula):
    return tuple(dict.fromkeys(v for row in formula for v, _ in row))


def all_marks(formula):
    return frozenset((v, sign) for v in names(formula) for sign in (0, 1))


def close(formula, eligible):
    while eligible:
        forbidden = set()
        for row in formula:
            if not any(lit in eligible for lit in row):
                forbidden.update((v, s) for v, _ in row for s in (0, 1))
        remaining = eligible - forbidden
        if remaining == eligible:
            break
        eligible = remaining
    return eligible


def conflicts(formula, eligible):
    return tuple(v for v in names(formula) if (v, 0) in eligible and (v, 1) in eligible)


def search(formula, eligible, share="none"):
    cache = {}
    visits = 0
    computed = 0

    def solve(allowed):
        nonlocal visits, computed
        visits += 1
        closed = close(formula, allowed)
        if share == "memo" and closed in cache:
            return cache[closed]
        computed += 1
        if not closed:
            answer = False
        else:
            pending = conflicts(formula, closed)
            if not pending:
                answer = True
            else:
                v = pending[0]
                left_eligible = closed - {(v, 1)}
                right_eligible = closed - {(v, 0)}
                left = solve(left_eligible)
                if share == "siblings" and close(formula, left_eligible) == close(formula, right_eligible):
                    answer = left
                else:
                    right = solve(right_eligible)
                    answer = left or right
        if share == "memo":
            cache[closed] = answer
        return answer

    return solve(eligible), visits, computed


def fixtures():
    yield ()
    yield ((),)
    yield (((0, 1),), ((0, 0),))
    yield (((0, 1), (1, 1)), ((0, 1), (1, 0)))
    rng = Random(0x83DA)
    for _ in range(74):
        used = (0, 7, 2**128 + 17)[: rng.randrange(1, 4)]
        yield tuple(
            tuple((rng.choice(used), rng.randrange(2)) for _ in range(rng.randrange(4)))
            for _ in range(rng.randrange(7))
        )


def verify():
    checked = 0
    for formula in fixtures():
        available = sorted(all_marks(formula))
        witnesses = [frozenset(partial.items()) for partial in partials(names(formula)) if autarky(formula, partial)]
        for bits in product((0, 1), repeat=len(available)):
            eligible = frozenset(lit for lit, bit in zip(available, bits) if bit)
            expected = any(witness <= eligible for witness in witnesses)
            closed = close(formula, eligible)
            assert search(formula, eligible)[0] == expected
            assert search(formula, eligible, share="memo")[0] == expected
            assert search(formula, eligible, share="siblings")[0] == expected
            for v, sign in eligible:
                assert close(formula, closed - {(v, sign)}) == close(formula, eligible - {(v, sign)})
                if (v, sign) not in close(formula, eligible - {(v, 1 - sign)}):
                    assert all((v, sign) not in witness for witness in witnesses if witness <= eligible)
            checked += 1

    forced = (((0, 1), (1, 1)), ((0, 1), (1, 0)))
    positive_branch = close(forced, all_marks(forced) - {(0, 0)})
    negative_branch = close(forced, all_marks(forced) - {(0, 1)})
    assert {v for v, _ in positive_branch} == {v for v, _ in negative_branch}
    assert len(positive_branch) == len(negative_branch)
    assert conflicts(forced, positive_branch) == conflicts(forced, negative_branch) == (1,)
    assert search(forced, positive_branch)[0] and not search(forced, negative_branch)[0]

    n = 12
    repeated = tuple(((v, s),) for v in range(n) for s in (1, 0))
    raw = search(repeated, all_marks(repeated))
    shared = search(repeated, all_marks(repeated), share="memo")
    siblings = search(repeated, all_marks(repeated), share="siblings")
    assert raw == (False, 2 ** (n + 1) - 1, 2 ** (n + 1) - 1)
    assert shared == (False, 2 * n + 1, n + 1)
    assert siblings == (False, n + 1, n + 1)
    print(f"Checked exact search, closure and sign deletion on {checked} eligibility states.")
    print("The two branches with the same live names, cardinality and conflict list have opposite feasibility.")
    print(f"Paired units: {raw[1]} raw nodes versus {siblings[1]} nodes after comparing siblings.")
    print(f"Global memoization evaluates {shared[2]} distinct states after {shared[1]} closure calls.")

    n = 7
    blocks = tuple(((2 * i, a), (2 * i + 1, b)) for i in range(n) for a, b in product((1, 0), repeat=2))
    sibling_blocks = search(blocks, all_marks(blocks), share="siblings")
    memo_blocks = search(blocks, all_marks(blocks), share="memo")
    assert sibling_blocks == (False, 4 * 2**n - 3, 4 * 2**n - 3)
    assert memo_blocks == (False, 6 * n + 1, 3 * n + 1)
    print(f"Four-clause blocks: {sibling_blocks[1]} sibling-shared nodes versus {memo_blocks[2]} distinct memoized states.")


if __name__ == "__main__":
    verify()
