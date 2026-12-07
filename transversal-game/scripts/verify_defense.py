"""Explore every X move against the deterministic O defense in 证明.md."""

import argparse
from itertools import permutations
from math import prod
from time import perf_counter


def first_bit(mask):
    return mask & -mask


def bits(mask):
    while mask:
        bit = first_bit(mask)
        yield bit
        mask ^= bit


class Board:
    def __init__(self, n):
        self.n = n
        self.full = (1 << (n * n)) - 1
        cells = [[1 << (r * n + c) for c in range(n)] for r in range(n)]
        rows = [sum(row) for row in cells]
        cols = [sum(col) for col in zip(*cells)]
        self.row = {cells[r][c]: rows[r] for r in range(n) for c in range(n)}
        self.cross = {
            cells[r][c]: rows[r] | cols[c] for r in range(n) for c in range(n)
        }
        self.transversals = {
            sum(cells[r][c] for r, c in enumerate(perm))
            for perm in permutations(range(n))
        }
        self.winning_with_extra = set()
        self.complete_n_minus_1 = {}
        self.complete_n = {}
        for transversal in self.transversals:
            outside = self.full ^ transversal
            for extra in bits(outside):
                self.winning_with_extra.add(transversal | extra)
            for missing in bits(transversal):
                matching = transversal ^ missing
                self.complete_n_minus_1[matching] = missing
                for extra in bits(outside):
                    position = matching | extra
                    self.complete_n[position] = self.complete_n.get(position, 0) | missing

    def reply_before_n(self, k, x, latest, free, x_lines, o_open):
        if k < self.n - 1:
            # If X entered the open block, delete its row with a different cell.
            choices = o_open & self.row[latest] if o_open & latest else o_open
            return first_bit(choices & free)

        if completion := self.complete_n_minus_1.get(x):
            return first_bit(completion & free or free)

        # With one X cell in the 2 x 2 block, the admissible completions
        # are its two neighboring corners. With zero, all four qualify.
        intrusion = x & o_open
        if intrusion not in (0, latest) or o_open.bit_count() != 4:
            raise AssertionError("O's open block invariant failed")
        candidates = o_open
        if intrusion:
            candidates &= self.cross[intrusion] & ~intrusion
        completion = first_bit(candidates & x_lines or candidates)
        return o_open & ~self.cross[completion]

    def reply_at_n(self, x, o, free):
        threats = self.complete_n.get(x, 0) & free
        forced_win = threats.bit_count() > 1
        if forced_win:
            reply = self.complete_n_minus_1.get(o, 0) & free
        else:
            reply = first_bit(threats or free)
        return reply, forced_win

    def coordinates(self, move):
        r, c = divmod(move.bit_length() - 1, self.n)
        return r + 1, c + 1


def verify(n):
    start = perf_counter()
    board = Board(n)
    x_plies = [0] * (n + 1)
    o_wins = 0
    o_wins_against_two_threats = 0
    postgame_moves = 0
    postgame_x_wins = 0
    first_postgame_x_win = None
    history = []

    def fail(reason, *tail):
        line = [board.coordinates(move) for move in (*history, *tail) if move]
        raise AssertionError(f"n={n}, {reason}, chronological cells={line}")

    def visit(k, x, o, free, x_lines, o_open):
        nonlocal o_wins, o_wins_against_two_threats
        nonlocal postgame_moves, postgame_x_wins, first_postgame_x_win

        x_plies[k - 1] += free.bit_count()
        for move in bits(free):
            next_x = x | move
            next_free = free ^ move
            if k < n:
                next_x_lines = x_lines | board.cross[move]
                reply = board.reply_before_n(k, next_x, move, next_free, next_x_lines, o_open)
                if not (reply and reply.bit_count() == 1 and reply & next_free):
                    fail("illegal O reply", move, reply)
                next_o_open = o_open & ~board.cross[reply]
                if k < n - 1 and next_o_open & next_x:
                    fail("O's open block contains X", move, reply)
                history.extend((move, reply))
                visit(k + 1, next_x, o | reply, next_free ^ reply, next_x_lines, next_o_open)
                del history[-2:]
                continue

            if next_x in board.transversals:
                fail("X won with n stones", move)
            reply, forced_win = board.reply_at_n(next_x, o, next_free)
            if not (reply and reply.bit_count() == 1 and reply & next_free):
                fail("illegal O reply", move, reply)
            o_won = (o | reply) in board.transversals
            if forced_win and not o_won:
                fail("O did not complete against two threats", move, reply)
            last_moves = next_free ^ reply
            if o_won:
                o_wins += 1
                o_wins_against_two_threats += forced_win
                postgame_moves += last_moves.bit_count()
            else:
                x_plies[n] += last_moves.bit_count()

            # Use complete transversal masks here, independently of the O rule.
            # Also test illegal postgame continuations for the stronger variant.
            for last in bits(last_moves):
                if (next_x | last) in board.winning_with_extra:
                    if not o_won:
                        fail("X won with n+1 stones", move, reply, last)
                    postgame_x_wins += 1
                    if first_postgame_x_win is None:
                        first_postgame_x_win = [
                            board.coordinates(cell) for cell in (*history, move, reply, last)
                        ]

    visit(1, 0, 0, board.full, 0, board.full)
    for k in range(1, n + 2):
        expected = prod(n * n - 2 * j for j in range(k))
        counted = x_plies[k - 1] + (postgame_moves if k == n + 1 else 0)
        if counted != expected:
            raise AssertionError(f"n={n}, X move {k}: counted {counted}, expected {expected}")
    elapsed = perf_counter() - start
    print(f"n={n}: PASS, X wins in the actual game = 0", flush=True)
    print(f"  Legal X moves by depth: {x_plies}", flush=True)
    print(f"  O wins: {o_wins} ({o_wins_against_two_threats} against two threats)", flush=True)
    print(f"  Hypothetical moves after an O win: {postgame_moves}", flush=True)
    print(f"  X transversals on those hypothetical moves: {postgame_x_wins}", flush=True)
    if first_postgame_x_win:
        print(f"  First such line (1-based, X/O alternating): {first_postgame_x_win}", flush=True)
    print(f"  Elapsed seconds: {elapsed:.2f}", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int, nargs="+", help="board sizes to exhaustively verify")
    args = parser.parse_args()
    for size in args.n:
        if size < 4:
            parser.error("the checker accepts n >= 4")
        verify(size)
