"""General a_p / ordinary-reduction check for y^2 = x^3 + A x + B over F_p (Wilder e34-ap-ord-53, e34-ap-ord-61, e34-ap-ord-73).
Kernel facts: E34: y^2 = x^3 - 1156 x has 67 affine points mod 53, 71 mod 61 and 67 mod 73, so a_53 = -14, a_61 = -10, a_73 = 6, all ordinary."""
def affine_count(p, A, B):
    sq = [0] * p
    for y in range(p):
        sq[y * y % p] += 1
    return sum(sq[(x ** 3 + A * x + B) % p] for x in range(p))

def a_p(p, A, B):
    return p - affine_count(p, A, B)

def is_ordinary(p, A, B):
    return a_p(p, A, B) % p != 0

def test_e34_ap_ord_53_positive():
    assert affine_count(53, -1156, 0) == 67 and a_p(53, -1156, 0) == -14 and is_ordinary(53, -1156, 0)

def test_e34_ap_ord_61_positive():
    assert affine_count(61, -1156, 0) == 71 and a_p(61, -1156, 0) == -10 and is_ordinary(61, -1156, 0)

def test_ap_ord_negative():
    assert affine_count(53, -1156, 0) != 68 and affine_count(61, -1156, 0) != 70
    assert not is_ordinary(59, -1156, 0)   # p = 3 mod 4: CM curve is supersingular, a_p = 0

def test_e34_ap_ord_73_positive():
    # kernel fact e34-ap-ord-73: 67 affine points mod 73, so a_73 = 73 - 67 = 6, ordinary
    assert affine_count(73, -1156, 0) == 67 and a_p(73, -1156, 0) == 6 and is_ordinary(73, -1156, 0)

def test_e34_ap_ord_73_negative():
    assert affine_count(73, -1156, 0) != 68 and a_p(73, -1156, 0) != 0
    assert not is_ordinary(71, -1156, 0)   # 71 = 3 mod 4: supersingular

if __name__ == "__main__":
    for f in [test_e34_ap_ord_53_positive, test_e34_ap_ord_61_positive, test_ap_ord_negative,
              test_e34_ap_ord_73_positive, test_e34_ap_ord_73_negative]:
        f(); print("PASS", f.__name__)
