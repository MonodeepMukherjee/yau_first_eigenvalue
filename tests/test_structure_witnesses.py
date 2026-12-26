"""Every structure of the library needs a witness in YauFirstEigenvalue/Consistency.lean."""
import collections
import pathlib
import re
import unittest

ROOT = pathlib.Path(__file__).resolve().parents[1]
CONSISTENCY = ROOT / "YauFirstEigenvalue" / "Consistency.lean"
DECL = re.compile(r"^\s*(?:@\[[^\]]*\]\s*)?(?:(?:public|private|protected|noncomputable)\s+)*"
                  r"(?:structure|class)\s+([\w.₀-₉]+)", re.M)


def code(path):
    """The file without comments."""
    return re.sub(r"/-.*?-/|--[^\n]*", "", path.read_text(), flags=re.S)


class StructureWitnesses(unittest.TestCase):
    def test_every_structure_has_a_witness(self):
        files = [ROOT / "YauFirstEigenvalue.lean", *(ROOT / "YauFirstEigenvalue").rglob("*.lean")]
        names = collections.Counter(n.split(".")[-1] for f in files for n in DECL.findall(code(f)))
        assert sum(names.values()) >= 63
        text = code(CONSISTENCY)
        missing = [n for n, k in names.items() if len(re.findall(rf"\b{n}\b", text)) < k]
        assert not missing, f"no witness in Consistency.lean: {missing}"


if __name__ == "__main__":
    unittest.main()
