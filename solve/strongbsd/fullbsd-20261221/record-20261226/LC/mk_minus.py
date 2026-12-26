"""mk_minus.py - compose LC/LCLib_minus.lean (standalone kernel check of the minus-period comparison).

Header (imports, opens, library instances) is taken verbatim from LC/LCLib_ratio.lean up to its plus-period theorem;
the body is LC/LCLib_minus_part.lean (theorem symbol_minus_rat).        usage: python -u LC/mk_minus.py
"""
import io
import os

HERE = os.path.dirname(os.path.abspath(__file__))


def main() -> int:
    src = io.open(os.path.join(HERE, "LCLib_ratio.lean"), encoding="utf-8").read()
    mark = "/-- **Rational comparison of plus-periods (library).**"
    if src.count(mark) != 1:
        raise SystemExit("REFUSED: the plus-period docstring is not there exactly once")
    part = io.open(os.path.join(HERE, "LCLib_minus_part.lean"), encoding="utf-8").read()
    out = src[:src.index(mark)] + part + "\n#print axioms symbol_minus_rat\n\nend FullBSDQ.LCLib\n"
    io.open(os.path.join(HERE, "LCLib_minus.lean"), "w", encoding="utf-8", newline="\n").write(out)
    print("WROTE LCLib_minus.lean", len(out))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
