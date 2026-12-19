from pathlib import Path
import re

path = Path('work/BooleanWitnessDegree.lean')
source = path.read_text(encoding='utf-8')
source = re.sub(r'\bprefix\b', 'runningProduct', source)
source = source.replace('if_true', 'ite_true').replace('if_false', 'ite_false')
source = source.replace('    rw [← output, unique_prefix x holds n le_rfl, prefix_end]', '    change evaluate p x = evaluate (monomial univ 1) x\n    rw [← output, unique_prefix x holds n le_rfl, prefix_end]')
source = source.replace('  have one : (1 : F₂) = 0 := by simpa [same, monomial] using vanishes\n  exact one_ne_zero one', '  exact one_ne_zero (show (1 : F₂) = 0 by rwa [same, monomial, if_pos rfl] at vanishes)')
path.write_text(source, encoding='utf-8')
