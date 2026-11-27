"""Draw the row correction and its normalized integral as a vector PDF."""

from math import fsum, isclose, log1p
from pathlib import Path

from reportlab.lib.colors import HexColor, white
from reportlab.lib.units import mm
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.pdfgen import canvas


NAVY = "#183650"
TEAL = "#00766D"
OCHRE = "#AE571A"
INK = "#253941"
GRAY = "#556970"
RULE = "#D6DFE1"


def psi(t):
    return -t * (1 - 2 * t) / (6 * (1 - t) ** 2)


def normalized_integral(x):
    if abs(x) < 0.05:
        # Taylor coefficients of phi(x)/x², including its continuous extension.
        return fsum((1 - 3 / j) * x ** (j - 2) / 6 for j in range(2, 18))
    return (x / (1 - x) + 2 * x + 3 * log1p(-x)) / (6 * x**2)


def register_fonts():
    import reportlab

    bundled = Path(reportlab.__file__).resolve().parent / "fonts"
    for name, windows, fallback in (
        ("PrintSans", "arial.ttf", "Vera.ttf"),
        ("PrintBold", "arialbd.ttf", "VeraBd.ttf"),
    ):
        font = Path("C:/Windows/Fonts") / windows
        if not font.exists():
            font = bundled / fallback
        pdfmetrics.registerFont(TTFont(name, str(font)))


def label(pdf, x, y, value, *, size=8.5, color=INK, bold=False, anchor="left"):
    pdf.setFillColor(HexColor(color))
    pdf.setFont("PrintBold" if bold else "PrintSans", size)
    draw = {"left": pdf.drawString, "center": pdf.drawCentredString,
            "right": pdf.drawRightString}[anchor]
    draw(x, y, value)


def stroke(pdf, points, color, width, dash=()):
    pdf.saveState()
    path = pdf.beginPath()
    path.moveTo(*points[0])
    for point in points[1:]:
        path.lineTo(*point)
    pdf.setStrokeColor(HexColor(color))
    pdf.setLineWidth(width)
    pdf.setLineJoin(1)
    pdf.setDash(dash)
    pdf.drawPath(path)
    pdf.restoreState()


def signed_area(pdf, xy, start, stop, steps, fill):
    path = pdf.beginPath()
    path.moveTo(*xy(start, 0))
    for i in range(steps + 1):
        t = start + (stop - start) * i / steps
        path.lineTo(*xy(t, psi(t)))
    path.lineTo(*xy(stop, 0))
    path.close()
    pdf.setFillColor(HexColor(fill))
    pdf.drawPath(path, stroke=0, fill=1)


def cartesian(pdf, left, right, xmax, ymin, ymax, y_ticks, x_ticks, title, x_label):
    bottom, top = 37, 144

    def xy(x, y):
        return (left + (right - left) * x / xmax,
                bottom + (top - bottom) * (y - ymin) / (ymax - ymin))

    label(pdf, left, 167, title, size=10.5, color=NAVY, bold=True)
    for y in y_ticks:
        _, py = xy(0, y)
        stroke(pdf, [(left, py), (right, py)], RULE, 0.45)
        value = "0" if y == 0 else f"{y:.2f}".replace("-", "−")
        label(pdf, left - 5, py - 2.8, value, size=8, color=GRAY, anchor="right")
    stroke(pdf, [(left, top), (left, bottom), (right, bottom)], GRAY, 0.65)
    for x in x_ticks:
        px, _ = xy(x, 0)
        stroke(pdf, [(px, bottom), (px, bottom - 3)], GRAY, 0.65)
        label(pdf, px, bottom - 12, f"{x:g}", size=8, color=GRAY, anchor="center")
    label(pdf, (left + right) / 2, 7.5, x_label, size=9, anchor="center")
    return xy


def legend_entry(pdf, x, y, text, ink, dash=()):
    pdf.setFillColor(white)
    text_width = pdfmetrics.stringWidth(text, "PrintSans", 8.5)
    pdf.rect(x - 1.5, y - 2, text_width + 21, 11, stroke=0, fill=1)
    stroke(pdf, [(x, y + 3), (x + 14, y + 3)], ink, 1.25, dash)
    label(pdf, x + 18, y, text)


def draw():
    register_fonts()
    output = Path(__file__).with_name("curva.pdf")
    pdf = canvas.Canvas(str(output), pagesize=(158 * mm, 65 * mm), invariant=1)
    pdf.setTitle("From the row correction to its normalized integral")
    pdf.setAuthor("")

    a = cartesian(pdf, 33, 210, 0.60, -0.055, 0.15, [-0.05, 0, 0.05, 0.10, 0.15],
                  [0, 0.1, 0.2, 0.3, 0.4, 0.5, 0.6], "(a)  Row correction",
                  "Row density  τ = m/n")
    signed_area(pdf, a, 0, 0.5, 120, "#E9EFF3")
    signed_area(pdf, a, 0.5, 0.6, 80, "#D9EEEA")
    stroke(pdf, [a(0, 0), a(0.6, 0)], GRAY, 0.65)

    n, k = 20, 12
    stairs = [a(0, psi(0))]
    for m in range(k):
        stairs.extend([a(m / n, psi(m / n)), a((m + 1) / n, psi(m / n))])
    stroke(pdf, stairs, OCHRE, 1.1, (2.8, 1.7))
    samples = [0.6 * i / 320 for i in range(321)]
    stroke(pdf, [a(t, psi(t)) for t in samples], NAVY, 1.6)
    legend_entry(pdf, 41, 132, "ψ(τ)", NAVY)
    legend_entry(pdf, 41, 118, "Left endpoints, n = 20", OCHRE, (2.8, 1.7))

    b = cartesian(pdf, 258, 437, 0.7, -0.094, 0.052, [-0.08, -0.04, 0, 0.04],
                  [0, 0.1, 0.2, 0.3, 0.4, 0.5, 0.6, 0.7],
                  "(b)  Integrated correction", "Density  x = k/n")
    stroke(pdf, [b(0, 0), b(0.7, 0)], GRAY, 0.65)
    stroke(pdf, [b(0, -1 / 12), b(0.7, -1 / 12)], OCHRE, 1.1, (4, 2))
    samples = [0.7 * i / 360 for i in range(361)]
    stroke(pdf, [b(x, normalized_integral(x)) for x in samples], TEAL, 1.6)
    pdf.setStrokeColor(HexColor(TEAL))
    pdf.setFillColor(white)
    pdf.setLineWidth(1.15)
    pdf.circle(*b(0, -1 / 12), 1.9, stroke=1, fill=1)
    legend_entry(pdf, 266, 132, "φ(x)/x²", TEAL)
    legend_entry(pdf, 266, 118, "Limit  −1/12", OCHRE, (4, 2))
    pdf.showPage()
    pdf.save()


def check_formulas():
    assert psi(0) == psi(0.5) == 0
    assert normalized_integral(0) == -1 / 12
    assert isclose(0.25 * normalized_integral(0.5), 1 / 3 + log1p(-0.5) / 2)
    for x in (0.01, 0.25, 0.5, 0.6, 0.7):
        g = x / (1 - x)
        f0 = -x * (1 + x) / (6 * (1 - x)**2)
        assert isclose(psi(x), f0 + g**2 / 2, abs_tol=2e-15)
        h = 1e-6
        derivative = ((x + h)**2 * normalized_integral(x + h)
                      - (x - h)**2 * normalized_integral(x - h)) / (2 * h)
        assert isclose(derivative, psi(x), abs_tol=2e-10)


if __name__ == "__main__":
    check_formulas()
    draw()
