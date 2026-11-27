"""Draw the two exchangeable pairs. Run with Python and ReportLab."""

from itertools import permutations
from pathlib import Path
import os

from reportlab.lib.colors import HexColor, white
from reportlab.lib.units import mm
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.pdfgen.canvas import Canvas


R = ((1, 2, 3, 4), (3, 4, 2, 1))
H = 2  # Zero-based index of column 3.
PATH = (1, 3, 2)
ROW = 1  # Zero-based index of row 2.
NEW_ROW = (2, 1, 4, 3)


def codegree(rect):
    first, second = list(zip(*rect))[:2]
    return len(set(first) & set(second))


def is_latin(rect):
    m, n = len(rect), len(rect[0])
    symbols = set(range(1, n + 1))
    return all(len(row) == n and set(row) == symbols for row in rect) and all(
        len(set(col)) == m for col in zip(*rect)
    )


def paths(rect, h):
    edges = {row[0]: row[h] for row in rect}
    for head in sorted(edges.keys() - set(edges.values())):
        path = [head]
        while path[-1] in edges:
            path.append(edges[path[-1]])
        yield tuple(path)


def switch(rect, h, path):
    edges = set(zip(path, path[1:]))
    result = []
    for row in rect:
        values = list(row)
        if (row[0], row[h]) in edges:
            values[0], values[h] = values[h], values[0]
        result.append(tuple(values))
    return tuple(result)


def verify():
    m, n = len(R), len(R[0])
    assert is_latin(R)
    column_two = {row[1] for row in R}
    options = [(h, path) for h in range(1, n) for path in paths(R, h)]
    assert len(options) == m * (n - m) and (H, PATH) in options
    for h, path in options:
        other = switch(R, h, path)
        assert is_latin(other) and path[::-1] in tuple(paths(other, h))
        assert switch(other, h, path[::-1]) == R
        delta = 0 if h == 1 else int(path[-1] in column_two) - int(path[0] in column_two)
        assert codegree(other) - codegree(R) == delta
    path_result = switch(R, H, PATH)
    assert codegree(R) == 0 and codegree(path_result) == 1
    kept = tuple(row for i, row in enumerate(R) if i != ROW)
    admissible = [p for p in permutations(range(1, n + 1)) if is_latin((*kept, p))]
    assert len(admissible) == 9 and NEW_ROW in admissible and R[ROW] in admissible
    row_result = tuple(NEW_ROW if i == ROW else row for i, row in enumerate(R))
    assert is_latin(row_result) and codegree(row_result) == 2
    return path_result, row_result


def fonts():
    windows = Path(os.environ.get("WINDIR", "C:/Windows")) / "Fonts"
    dejavu = Path("/usr/share/fonts/truetype/dejavu")
    choices = {
        "ui": (windows / "segoeui.ttf", dejavu / "DejaVuSans.ttf"),
        "bold": (windows / "segoeuib.ttf", dejavu / "DejaVuSans-Bold.ttf"),
        "formula": (windows / "cambria.ttc", dejavu / "DejaVuSerif.ttf"),
    }
    for name, candidates in choices.items():
        match = next((p for p in candidates if p.is_file()), None)
        if match is None:
            raise FileNotFoundError(f"Missing font for {name}: {candidates}")
        pdfmetrics.registerFont(TTFont(name, str(match)))


NAVY = HexColor("#183650")
TEAL = HexColor("#00766D")
OCHRE = HexColor("#AE571A")
GRAY = HexColor("#50606B")
RULE = HexColor("#A9B4BB")
TINT_A = HexColor("#E6F1EF")
TINT_B = HexColor("#F7EBDF")


def label(c, x, y, text, size=9, font="ui", color=NAVY, align="left"):
    c.setFont(font, size)
    c.setFillColor(color)
    if align == "center":
        c.drawCentredString(x, y, text)
    else:
        c.drawString(x, y, text)


def arrow(c, x, end, y, color=NAVY):
    c.setLineWidth(1.1)
    c.setStrokeColor(color)
    c.line(x, y, end, y)
    c.line(end - 3.5, y + 2.6, end, y)
    c.line(end - 3.5, y - 2.6, end, y)


def board(c, x, rect, state, mode):
    top, side = 144, 19
    width, height = len(rect[0]) * side, len(rect) * side
    accent, tint = (TEAL, TINT_A) if mode == "path" else (OCHRE, TINT_B)
    label(c, x + width / 2, 168, state, 11, "formula", align="center")
    for j in range(len(rect[0])):
        label(c, x + (j + 0.5) * side, top + 4.5, f"c{j+1}", 8, color=GRAY, align="center")
    if mode == "path":
        marked = [(j * side, 0, side, height) for j in (0, H)]
    else:
        marked = [(0, height - (ROW + 1) * side, width, side)]
    c.setFillColor(white)
    c.rect(x, top - height, width, height, stroke=0, fill=1)
    for dx, dy, w, h in marked:
        c.setFillColor(tint)
        c.rect(x + dx, top - height + dy, w, h, stroke=0, fill=1)
    c.setStrokeColor(RULE)
    c.setLineWidth(0.5)
    for j in range(len(rect[0]) + 1):
        c.line(x + j * side, top - height, x + j * side, top)
    for i in range(len(rect) + 1):
        c.line(x, top - i * side, x + width, top - i * side)
    c.setStrokeColor(accent)
    c.setLineWidth(1.15)
    for dx, dy, w, h in marked:
        c.rect(x + dx, top - height + dy, w, h, stroke=1, fill=0)
    for i, row in enumerate(rect):
        for j, entry in enumerate(row):
            active = j in (0, H) if mode == "path" else i == ROW
            label(c, x + (j + 0.5) * side, top - (i + 0.5) * side - 3.25, str(entry),
                  10, "bold" if active else "ui", accent if active else NAVY, "center")
    variable = "Z" if state == "R" else "Z′"
    label(c, x + width / 2, 90.5, f"{variable} = {codegree(rect)}", 10.5,
          "formula", align="center")


def draw():
    result_a, result_b = verify()
    fonts()
    width, height = 158 * mm, 78 * mm
    c = Canvas(str(Path(__file__).with_suffix(".pdf")), pagesize=(width, height), invariant=1)
    c.setTitle("Two exchangeable pairs on Latin rectangles")
    c.setAuthor("")
    x_a, x_b = 5, width / 2 + 9
    panels = [
        (x_a, "A", "Li’s path switch", TEAL, result_a, "path"),
        (x_b, "B", "Resampling one row", OCHRE, result_b, "row"),
    ]
    for x, letter, title, accent, result, mode in panels:
        label(c, x, 203, letter, 11, "bold", accent)
        label(c, x + 17, 202, title, 13, "bold")
        if mode == "path":
            label(c, x, 184.5, "Choose (h, Q) uniformly over all column–path pairs.", 8.3)
        else:
            label(c, x, 184.5, "Choose a row uniformly. Here r = 2.", 8.3)
        board(c, x + 4, R, "R", mode)
        board(c, x + 126, result, "R′", mode)
        arrow(c, x + 89, x + 117, 125)
    c.setStrokeColor(RULE)
    c.setLineWidth(0.5)
    c.line(width / 2 - 1, 10, width / 2 - 1, 215)
    label(c, x_a, 68.5, "Q", 11, "formula", TEAL)
    for index, value in enumerate(PATH):
        center = x_a + 28 + index * 34
        c.setFillColor(TINT_A)
        c.setStrokeColor(TEAL)
        c.setLineWidth(1.1)
        c.circle(center, 72, 8.5, stroke=1, fill=1)
        label(c, center, 68.8, str(value), 9.5, "bold", TEAL, "center")
        if index < len(PATH) - 1:
            arrow(c, center + 10.5, center + 23.5, 72, TEAL)
    label(c, x_a + 116, 68.5, "in columns 1 and 3", 8.7)
    label(c, x_a, 50, "Swap these columns in the rows of Q.", 8.8)
    label(c, x_a, 31.5, "Z′ − Z = 1[xₜ ∈ S₂] − 1[x₀ ∈ S₂]   (h ≠ 2).", 9.4, "formula")
    label(c, x_a, 16, "Z′ − Z = 0   (h = 2).", 9.4, "formula")
    label(c, x_b, 69.5, "Given row 1, both draws are independent", 8.8)
    label(c, x_b, 55, "and uniform over the 9 admissible rows.", 8.8)
    label(c, x_b, 31.5, "S₁ ∩ S₂ = ∅ in R and {1, 2} in R′.", 9.4, "formula")
    label(c, x_b, 16, "Δ = Z − Z′ = −2.", 9.4, "formula")
    c.showPage()
    c.save()


if __name__ == "__main__":
    draw()
