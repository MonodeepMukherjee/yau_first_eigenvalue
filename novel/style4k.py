"""Shared dark theme for the novel/ figures. Every figure is exactly 3840x2160 px."""
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.colors import LinearSegmentedColormap

BG, PANEL, INK, MUTED, GRID = "#0b0e1a", "#12172a", "#f2f4ff", "#a9b0cc", "#2a3150"
# fixed categorical order (CVD-checked for adjacent use); never cycle past the end
CAT = ["#338ced", "#e76624", "#00a888", "#d28e05", "#e24d8b", "#0aac23", "#9887ef", "#eb6263"]
AURORA = LinearSegmentedColormap.from_list(  # magnitude: monotone in lightness
    "aurora", ["#0d1030", "#3b1f8f", "#a32a9b", "#ef5a6f", "#ffb14a", "#fff6c2"])
POLAR = LinearSegmentedColormap.from_list(  # signed data: neutral midpoint
    "polar", ["#5ff0ff", "#1f8bff", "#20408f", "#2b2d3a", "#96305a", "#ff5a4d", "#ffd36b"])


def figure(title, subtitle):
    """16x9 in at 240 dpi. Lay axes out below y=0.88."""
    plt.rcParams.update({
        "figure.facecolor": BG, "savefig.facecolor": BG, "axes.facecolor": PANEL,
        "axes.edgecolor": GRID, "axes.labelcolor": MUTED, "text.color": INK,
        "xtick.color": MUTED, "ytick.color": MUTED, "grid.color": GRID, "grid.linewidth": 0.7,
        "font.size": 11, "axes.titlesize": 13, "axes.titlecolor": INK, "lines.linewidth": 2,
        "legend.frameon": False, "axes.spines.top": False, "axes.spines.right": False})
    fig = plt.figure(figsize=(16, 9), dpi=240)
    fig.text(0.03, 0.955, title, fontsize=23, weight="bold", va="center")
    fig.text(0.03, 0.918, subtitle, fontsize=12.5, color=MUTED, va="center")
    return fig


def save(fig, path):
    fig.savefig(path, dpi=240)  # no bbox_inches="tight": it would change the pixel size
    plt.close(fig)
