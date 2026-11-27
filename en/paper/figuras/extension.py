"""Draw a Latin rectangle, its residual mask, and a one-cell minor."""

from fractions import Fraction
from itertools import permutations
from pathlib import Path

import reportlab
from reportlab.lib.colors import HexColor
from reportlab.lib.units import mm
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.pdfgen.canvas import Canvas


NAVY = '#183650'
TEAL = '#00766D'
OCHRE = '#AE571A'
RULE = '#A9B6BD'
MUTED = '#4F606B'
PALE = '#E9EDF0'
WHITE = '#FFFFFF'
WIDTH, HEIGHT = 158 * mm, 60 * mm
SIZE = 15.4

RECTANGLE = ((1, 2, 3, 4, 5), (2, 3, 4, 5, 1))
EXTENSION = (5, 1, 2, 3, 4)
CELL = (3, 2)
INDICES = tuple(range(1, len(EXTENSION) + 1))


def matchings(rows, symbols, support):
    return [p for p in permutations(symbols)
            if all((i, s) in support for i, s in zip(rows, p))]


def counts():
    assert all(tuple(sorted(row)) == INDICES for row in RECTANGLE)
    assert all(len(set(column)) == len(RECTANGLE) for column in zip(*RECTANGLE))
    support = {(i, s) for i in INDICES for s in INDICES
               if all(row[i - 1] != s for row in RECTANGLE)}
    full = matchings(INDICES, INDICES, support)
    i0, s0 = CELL
    rows = tuple(i for i in INDICES if i != i0)
    symbols = tuple(s for s in INDICES if s != s0)
    minor = matchings(rows, symbols, support)
    restricted = {p[:i0 - 1] + p[i0:] for p in full if p[i0 - 1] == s0}
    assert restricted == set(minor)
    assert EXTENSION in full and EXTENSION[i0 - 1] == s0
    assert (len(minor), len(full)) == (4, 13)
    return support, rows, symbols, len(minor), len(full)


def figure(path):
    support, retained_rows, retained_symbols, numerator, denominator = counts()
    fonts = Path(reportlab.__file__).parent / 'fonts'
    for name, filename in [('Vera', 'Vera.ttf'), ('VeraBold', 'VeraBd.ttf'),
                           ('VeraItalic', 'VeraIt.ttf')]:
        pdfmetrics.registerFont(TTFont(name, str(fonts / filename)))
    pdf = Canvas(str(path), pagesize=(WIDTH, HEIGHT), invariant=1)
    pdf.setTitle('A row extension and a prescribed cell')
    pdf.setCreator('extension.py (ReportLab)')
    pdf.setLineJoin(1)

    def line(x1, y1, x2, y2, color, width=0.5):
        pdf.setStrokeColor(HexColor(color))
        pdf.setLineWidth(width)
        pdf.line(x1, HEIGHT - y1, x2, HEIGHT - y2)

    def tile(x, top, width, height, fill, edge=None, weight=0.45):
        pdf.setFillColor(HexColor(fill))
        if edge:
            pdf.setStrokeColor(HexColor(edge))
        pdf.setLineWidth(weight)
        pdf.rect(x, HEIGHT - top - height, width, height, fill=1, stroke=int(bool(edge)))

    def circle(x, y, radius, fill, edge=None):
        pdf.setFillColor(HexColor(fill))
        if edge:
            pdf.setStrokeColor(HexColor(edge))
        pdf.setLineWidth(0.8)
        pdf.circle(x, HEIGHT - y, radius, fill=1, stroke=int(bool(edge)))

    def label(x, y, value, font='Vera', size=8.3, color=NAVY, align='center'):
        pdf.setFillColor(HexColor(color))
        pdf.setFont(font, size)
        draw = pdf.drawCentredString if align == 'center' else pdf.drawString
        draw(x, HEIGHT - y - 0.34 * size, str(value))

    def arrow(x, y):
        line(x - 6, y, x + 6, y, MUTED, 0.85)
        line(x + 2.5, y - 2.8, x + 6, y, MUTED, 0.85)
        line(x + 2.5, y + 2.8, x + 6, y, MUTED, 0.85)

    def matrix(x, top, rows, symbols):
        width = len(symbols) * SIZE
        label(x + width / 2, top - 19, 'symbol', color=MUTED)
        for j, s in enumerate(symbols):
            label(x + (j + 0.5) * SIZE, top - 6, s)
        pdf.saveState()
        pdf.translate(x - 19.4, HEIGHT - (top + len(rows) * SIZE / 2))
        pdf.rotate(90)
        pdf.setFillColor(HexColor(MUTED))
        pdf.setFont('Vera', 8.3)
        pdf.drawCentredString(0, 0, 'column')
        pdf.restoreState()
        for k, i in enumerate(rows):
            cy = top + (k + 0.5) * SIZE
            label(x - 6.1, cy, i)
            for j, s in enumerate(symbols):
                left, upper = x + j * SIZE, top + k * SIZE
                cx = left + SIZE / 2
                available = (i, s) in support
                tile(left, upper, SIZE, SIZE, WHITE if available else PALE, RULE)
                if (i, s) == CELL:
                    tile(cx - 5.9, cy - 5.9, 11.8, 11.8, OCHRE)
                elif EXTENSION[i - 1] == s:
                    circle(cx, cy, 6.1, TEAL)
                chosen = EXTENSION[i - 1] == s
                label(cx, cy, int(available), 'VeraBold' if chosen else 'Vera',
                      8.6, WHITE if chosen else (NAVY if available else MUTED))

    def math_line(cx, cy, parts):
        widths = [pdfmetrics.stringWidth(v, f, n) for v, f, n, _ in parts]
        x = cx - sum(widths) / 2
        for (value, font, size, offset), width in zip(parts, widths):
            label(x, cy + offset, value, font, size, align='left')
            x += width

    def per_name(minor=False):
        parts = [('per ', 'Vera', 9, 0), ('M', 'VeraItalic', 9.5, 0)]
        if minor:
            parts.append(('e', 'VeraItalic', 8, 2.8))
        return parts

    rect_mid, mask_mid, minor_mid = 69, 222, 372
    for mid, title in [(rect_mid, 'Latin rectangle'), (mask_mid, 'Residual mask'),
                       (minor_mid, 'Prescribed minor')]:
        label(mid, 9, title, 'VeraBold', 10.8)
    top = 43.5
    left = rect_mid - len(INDICES) * SIZE / 2
    label(rect_mid, top - 19, 'column', color=MUTED)
    for j, i in enumerate(INDICES):
        label(left + (j + 0.5) * SIZE, top - 6, i)
    for r, row in enumerate(RECTANGLE):
        for j, s in enumerate(row):
            tile(left + j * SIZE, top + r * SIZE, SIZE, SIZE, WHITE, RULE)
            label(left + (j + 0.5) * SIZE, top + (r + 0.5) * SIZE, s, size=9.4)

    def node_x(v):
        return left + (v - 0.5) * SIZE

    label(rect_mid, 84, 'One extension', 'VeraBold', 8.5)
    upper_y, lower_y = 99, 128
    label(left - 6.5, upper_y, 'i', 'VeraItalic')
    label(left - 6.5, lower_y, 's', 'VeraItalic')
    for i, s in zip(INDICES, EXTENSION):
        if (i, s) != CELL:
            line(node_x(i), upper_y, node_x(s), lower_y, TEAL, 1.05)
    i0, s0 = CELL
    pdf.setDash(2, 1.6)
    line(node_x(i0), upper_y, node_x(s0), lower_y, OCHRE, 1.4)
    pdf.setDash()
    for y, fixed in [(upper_y, i0), (lower_y, s0)]:
        for v in INDICES:
            x = node_x(v)
            if v == fixed:
                tile(x - 5.55, y - 5.55, 11.1, 11.1, OCHRE)
            else:
                circle(x, y, 5.55, WHITE, TEAL)
            label(x, y, v, 'VeraBold' if v == fixed else 'Vera', 8.2,
                  WHITE if v == fixed else NAVY)

    matrix(mask_mid - 2.5 * SIZE, top, INDICES, INDICES)
    matrix(minor_mid - 2 * SIZE, top, retained_rows, retained_symbols)
    arrow(139, 61)
    arrow(295, 61)
    label(minor_mid, 114, 'Delete row 3 and column 2', size=8.1, color=MUTED)
    math_line(mask_mid, 131, per_name() + [(f' = {denominator}', 'Vera', 9, 0)])
    math_line(minor_mid, 131, per_name(True) + [(f' = {numerator}', 'Vera', 9, 0)])
    line(6, 144, WIDTH - 6, 144, RULE, 0.55)
    prob = Fraction(numerator, denominator)
    fixed_probability = [('Uniform next row     ', 'VeraBold', 9.2, 0),
                         ('Pr(column 3 receives symbol 2) = ', 'Vera', 9.2, 0)]
    ratio = per_name(True) + [(' / ', 'Vera', 9.2, 0)] + per_name()
    value = [(f' = {prob.numerator}/{prob.denominator}', 'VeraBold', 9.6, 0)]
    math_line(WIDTH / 2, 157, fixed_probability + ratio + value)
    pdf.showPage()
    pdf.save()
    return prob


if __name__ == '__main__':
    print(figure(Path(__file__).with_suffix('.pdf')))
