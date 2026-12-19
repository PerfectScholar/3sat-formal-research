from pathlib import Path
import csv
import math

import matplotlib
matplotlib.use("Agg")
import matplotlib.font_manager as font_manager
import matplotlib.pyplot as plt
from matplotlib.lines import Line2D
from matplotlib.ticker import FixedLocator, FuncFormatter

root = Path("outputs")
with (root / "3sat-summary.csv").open() as stream:
    summary = list(csv.DictReader(stream))

font_manager.fontManager.addfont(r"C:\Windows\Fonts\msjh.ttc")
plt.rcParams.update({
    "font.family": font_manager.FontProperties(fname=r"C:\Windows\Fonts\msjh.ttc").get_name(),
    "font.size": 10,
    "text.color": "#182437",
    "axes.labelcolor": "#182437",
    "xtick.color": "#465467",
    "ytick.color": "#465467",
    "axes.edgecolor": "#CBD5E1",
    "axes.spines.top": False,
    "axes.spines.right": False,
    "figure.facecolor": "white",
})

families = (
    ("tseitin_unsat", "Tseitin 無解", "全部奇偶條件合起來會推出矛盾"),
    ("tseitin_sat", "Tseitin 有解", "配對題，只翻轉一個奇偶條件"),
    ("random_4.26", "隨機 3-SAT", "每個變數約配 4.26 個子句"),
)
stages = (
    ("K0", "K0 窮舉", "#64748B", "o"),
    ("K1", "K1 單位傳播", "#385FA1", "s"),
    ("K2", "K2 分支排序", "#9B5015", "D"),
    ("K3-CDCL", "K3 衝突學習", "#A23664", "P"),
    ("K3-affine", "K3 奇偶規律", "#007F75", "o"),
)
cap = 240_000
plot, axes = plt.subplots(1, 3, sharey=True, figsize=(12.4, 4.8))
plot.subplots_adjust(left=.085, right=.978, bottom=.24, top=.72, wspace=.14)
plot.text(.08, .924, "同一批 3-SAT 題目的求解成本", fontsize=21, fontweight="bold")
plot.text(.08, .856, "每種題型、每個規模各 6 題。線上標點為成本中位數，縱軸採對數刻度。",
          fontsize=10.5, color="#465467")

for panel, (ax, (family, title, subtitle)) in enumerate(zip(axes, families)):
    ax.axhline(cap, color="#A4AFBD", lw=1, linestyle=(0, (4, 3)), zorder=0)
    ax.yaxis.grid(True, color="#E1E7EE", linewidth=.7, zorder=0)
    for i, (stage, _, color, marker) in enumerate(stages):
        group = sorted((row for row in summary if row["family"] == family and row["stage"] == stage),
                       key=lambda item: int(item["variables"]))
        x = [int(row["variables"]) for row in group]
        y = [float(row["median_steps"]) if row["median_steps"] else math.nan for row in group]
        ax.plot(x, y, marker=marker, color=color, lw=2.3 if i == 4 else 1.35,
                ms=4.9 if i == 4 else 4.0, zorder=3 + i)
        capped_x = [number + .87 * (i - 2) for (number, row) in zip(x, group)
                    if not row["median_steps"]]
        if capped_x:
            ax.scatter(capped_x, [cap] * len(capped_x), marker="^", color=color,
                       s=22, zorder=6 + i, edgecolors="white", linewidths=.35)
    ax.text(0, 1.17, title, transform=ax.transAxes, fontsize=13, fontweight="bold")
    ax.text(0, 1.065, subtitle, transform=ax.transAxes, fontsize=9, color="#465467")
    ax.set_yscale("log")
    ax.set_xlim(5, 100)
    ax.set_ylim(275, 405_000)
    ax.set_xticks([9, 24, 45, 72, 96])
    ax.yaxis.set_major_locator(FixedLocator([500, 2000, 10_000, 50_000, cap]))
    ax.yaxis.set_major_formatter(FuncFormatter(lambda v, _: f"{v:,.0f}"))
    ax.tick_params(axis="both", which="both", length=0, pad=5)
    if panel > 0:
        ax.spines["left"].set_visible(False)
axes[0].set_ylabel("計數操作", labelpad=11)
axes[1].set_xlabel("變數個數", labelpad=8)

handles = [Line2D([0], [0], color=color, marker=marker, lw=1.8, markersize=5, label=label)
           for _, label, color, marker in stages]
plot.legend(handles=handles, ncol=5, frameon=False, loc="lower center", bbox_to_anchor=(.53, .081),
            handlelength=1.8, columnspacing=1.5)
plot.text(.08, .044, "▲  樣本中位數受 240,000 步預算截尾，位置稍微錯開以顯示重疊標記。",
          fontsize=9, color="#465467")
plot.savefig(root / "3sat-cost-curves.png", dpi=183)
