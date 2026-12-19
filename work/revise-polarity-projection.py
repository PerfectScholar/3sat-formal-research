from pathlib import Path

path = Path("work/PolarityProjection.lean")
source = path.read_text(encoding="utf-8")
source = source.replace("Bool.beq_iff_eq", "beq_iff_eq")
source = source.replace("Bool.and_eq_true.", "Bool.and_eq_true_iff.")
source = source.replace("Bool.or_eq_true.", "Bool.or_eq_true_iff.")
source = source.replace("theorem extends_congr", "omit [DecidableEq I] in\ntheorem extends_congr")
path.write_text(source, encoding="utf-8")
