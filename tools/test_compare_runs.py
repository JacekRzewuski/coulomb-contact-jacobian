"""Regression checks with synthetic files only. No Docker or Lean required."""
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch
from hashlib import sha256

import compare_runs as check


class EvidenceTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.w, self.l = (Path(tmp.name) / p for p in ("win", "lin"))
        self.row = "ContactJacobian.Example\tTest"
        self.header = "module\ttheorem\n"
        self.profile = {"sha256": {}}
        self.inputs = b"abc  Audit.lean\n"
        self.audit = b"Checked 1 safe declarations in 1 project module\n"
        self.profile["sha256"]["inputs"] = sha256(self.inputs).hexdigest()
        self.profile["sha256"]["audit"] = sha256(self.audit).hexdigest()
        for d, label, n in [(self.w, "windows", 10), (self.l, "linux", 11)]:
            d.mkdir()
            (d / "inputs.sha256").write_bytes(self.inputs)
            (d / "audit.txt").write_bytes(self.audit)
            helper = "Mathlib.Example\tfoo._proof_" + str(n)
            table = (self.header + self.row + "\n" + helper + "\n").encode()
            (d / "theorems.tsv").write_bytes(table)
            self.profile[label + "_only"] = [helper]
            self.profile["sha256"][label] = sha256(table).hexdigest()

    def compare(self):
        with patch.object(check, "project_manifest", return_value=self.inputs):
            return check.compare(self.profile, self.w, self.l)

    def test_exact_record(self):
        self.assertEqual(self.compare()["project_rows"], 1)

    def test_changes(self):
        for file, before, after, issue in [
            ("inputs.sha256", b"abc", b"xyz", "Different inputs"),
            ("audit.txt", b"1 safe", b"0 safe", "Different audits"),
            ("theorems.tsv", b"Test", b"Other", "project rows"),
            ("theorems.tsv", self.row.encode() + b"\n", b"", "project rows"),
            ("theorems.tsv", b"_proof_11", b"_proof_111", "Unreviewed"),
            ("theorems.tsv", b"Mathlib.", b"Init.", "outside"),
            ("theorems.tsv", b"Test", b"Test\n" + self.row.encode(), "Duplicate"),
            ("theorems.tsv", b"_proof_11", b"_proof_11\t", "Malformed"),
            ("theorems.tsv", b"\n", b"\r\n", "Changed bytes")]:
            p = self.l / file
            saved = p.read_bytes()
            with self.subTest(file=file, issue=issue):
                p.write_bytes(saved.replace(before, after))
                with self.assertRaisesRegex(ValueError, issue):
                    self.compare()
            p.write_bytes(saved)

    def test_unreviewed_common_changes(self):
        for d in (self.w, self.l):
            with (d / "theorems.tsv").open("ab") as out:
                out.write(b"ContactJacobian.Example\tNew\n")
        with self.assertRaisesRegex(ValueError, "Changed bytes"):
            self.compare()


if __name__ == "__main__":
    unittest.main()
