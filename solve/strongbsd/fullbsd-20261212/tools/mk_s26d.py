"""Step 26 repair: drop the bullet so the ramified (case neg) branch keeps running. 188->190, 189->191."""
import pathlib
import sys

HERE = pathlib.Path(__file__).parent
OLD = "; · exact fun hd => (not_dvd_differentIdeal_iff"
NEW = "; exact fun hd => (not_dvd_differentIdeal_iff"


def main() -> int:
    for src, dst in (("188", "190"), ("189", "191")):
        t = (HERE / f"TB15_{src}_fullBSD_Q.lean").read_text(encoding="utf-8")
        if OLD not in t:
            print(f"MISS {src}")
            return 1
        t = t.replace(OLD, NEW).replace("step 26 idea 5:", "step 26 idea 5b:").replace("step 26 idea 6:", "step 26 idea 6b:")
        (HERE / f"TB15_{dst}_fullBSD_Q.lean").write_text(t, encoding="utf-8")
        print(f"WROTE TB15_{dst}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
