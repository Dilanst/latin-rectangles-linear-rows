"""Draw two column comparisons on the same Latin rectangle and check them exactly."""
from collections import Counter
from fractions import Fraction
from pathlib import Path

import reportlab
from reportlab.lib.colors import HexColor
from reportlab.lib.units import mm
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.pdfgen.canvas import Canvas


ROWS = ((1, 2, 3, 4, 5), (2, 3, 4, 5, 1))
PAIRS = ((0, 1), (0, 2))
INK = "#183650"
MUTED = "#50606B"
GRID = "#B5C2C6"
ACCENT = "#176660"


def verify():
    m, n = len(ROWS), len(ROWS[0])
    assert all(set(row) == set(range(1, n + 1)) for row in ROWS)
    cols = [set(col) for col in zip(*ROWS)]
    assert all(len(col) == m for col in cols)
    center = Fraction(m*m, n)
    overlaps = [cols[a] & cols[b] for a, b in PAIRS]
    assert overlaps == [{2}, set()]
    assert [len(shared) - center for shared in overlaps] == [Fraction(1, 5), Fraction(-4, 5)]
    freq = Counter(len(cols[i] & cols[j]) for i in range(n) for j in range(n) if i != j)
    assert freq == {0: 10, 1: 10}
    dev = sum(count * (value - center)**2 for value, count in freq.items())
    assert dev == Fraction(34, 5)
    d = n - m
    matrix = [[Fraction(int(s not in col), d) - Fraction(1, n) for s in range(1, n+1)] for col in cols]
    trace = sum(sum(x*y for x,y in zip(a,b))**2 for a in matrix for b in matrix)
    assert trace == Fraction(m,d)**2/n + dev/d**4 == Fraction(14,81)
    return cols, center


def draw():
    cols, center = verify()
    fonts = Path(reportlab.__file__).parent / "fonts"
    for name, face in (("Vera", "Vera.ttf"), ("VeraBold", "VeraBd.ttf")):
        pdfmetrics.registerFont(TTFont(name, str(fonts/face)))
    c = Canvas(str(Path(__file__).with_suffix(".pdf")), pagesize=(158*mm, 53*mm), invariant=1)
    c.setTitle("Reading a codegree from a Latin rectangle")
    c.setAuthor("")

    def text(x, y, value, size, *, bold=False, color=INK, centered=False):
        c.setFont("VeraBold" if bold else "Vera", size)
        c.setFillColor(HexColor(color))
        (c.drawCentredString if centered else c.drawString)(x, y, value)

    def show_set(values):
        return "{" + ", ".join(map(str, sorted(values))) + "}"

    def panel(x, letter, pair):
        first, other = pair
        shared = cols[first] & cols[other]
        text(x, 137, f"{letter}   Columns {first+1} and {other+1}", 11, bold=True)
        left, top, dx, dy = x+17, 108, 32, 23
        for col in range(len(cols)):
            on = col in pair
            cx = left + (col+0.5)*dx
            text(cx, top+5, f"c{col+1}", 8.8, bold=on, centered=True, color=ACCENT if on else MUTED)
            for row, values in enumerate(ROWS):
                y = top - (row+1)*dy
                c.setFillColor(HexColor("#E8F2EF" if on else "#FFFFFF"))
                c.setStrokeColor(HexColor(GRID))
                c.setLineWidth(0.5)
                c.rect(left+col*dx, y, dx, dy, fill=1)
                if on and values[col] in shared:
                    c.setStrokeColor(HexColor(INK))
                    c.setLineWidth(1.2)
                    c.circle(cx, y+dy/2, 8, fill=0)
                text(cx, y+dy/2-3.6, str(values[col]), 10.4, bold=on, centered=True,
                     color=INK if on else MUTED)
        for col in pair:
            c.setStrokeColor(HexColor(ACCENT))
            c.setLineWidth(1.45)
            c.rect(left+col*dx, top-2*dy, dx, 2*dy, fill=0)
        nshared = len(shared)
        outcome = ("Shared symbol: " + ", ".join(map(str, sorted(shared)))) if shared else "No shared symbol"
        text(x,45,show_set(cols[first])+" and "+show_set(cols[other]),9.1)
        text(x,28,outcome,10,bold=True)
        val = str(nshared-center).replace("-", "−")
        text(x,8,f"Centered value:  {nshared} − {center} = {val}",9)
    panel(12,"A",PAIRS[0])
    panel(242,"B",PAIRS[1])
    c.setStrokeColor(HexColor(GRID))
    c.setLineWidth(0.6)
    c.line(223,8,223,137)
    c.showPage()
    c.save()


if __name__ == "__main__":
    draw()
