"""Print the public lemma and theorem names from this release's source layout."""
from pathlib import Path
import re
root = Path(__file__).resolve().parent.parent
print('import PSV\n')
for f in sorted((root / 'PSV').glob('*.lean')):
    stack = []
    for line in f.read_text(encoding="utf-8").splitlines():
        if line.startswith("namespace "):
            stack.append(line.split()[1])
        elif line.startswith("end "):
            assert stack.pop() == line.split()[1]
        elif re.match(r'^(lemma|theorem) ', line):
            print('#print axioms', '.'.join(stack+[line.split()[1]]))
    assert not stack
