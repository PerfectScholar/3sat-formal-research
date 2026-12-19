from pathlib import Path
import re
path = Path("work/PolarityRejection.lean")
path.write_text(re.sub(r"\bmatches\b", "fits", path.read_text(encoding="utf-8")), encoding="utf-8")
