"""Find a concrete block far past the finite verification, using integer arithmetic."""
from fractions import Fraction as Q


def main():
    start, size = 10**100, 10**12
    k, length = 28, 3**9
    d_squared = 9 * Q(79705, 100000)
    assert d_squared**k <= size**2 < d_squared**(k + 1)
    # D**alpha = 3/2. These strict bounds fix the largest allowed power of 3.
    assert 3 * length <= Q(3, 2)**k
    assert Q(3, 2)**(k + 1) <= 9 * length

    modulus = 3**(k + 1)
    first = ((start + length - 1) // length) * length
    for left in range(first, start + size - length + 1, length):
        x = pow(2, left, modulus)
        hits = [0] * (k + 1)
        for offset in range(length):
            y = x
            for j in range(k + 1):
                y, digit = divmod(y, 3)
                if digit == 2:
                    hits[j] += 1
                    break
            else:
                break  # An unresolved exponent disqualifies this block.
            x = (2 * x) % modulus
        if sum(hits) == length:
            assert left % length == 0 and left + length <= start + size
            print("Offset from 10^100:", left - start)
            print("Length:", length)
            print("First-hit counts at positions 0 through 28:", hits)
            return
    raise AssertionError("No qualifying block found")


if __name__ == "__main__":
    main()
