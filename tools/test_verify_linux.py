"""Fast checks of the local Linux runner. These never start Docker."""
import unittest
from unittest.mock import patch
import verify_linux as runner


class LinuxChecks(unittest.TestCase):
    def test_separate_logs_leave_store_untouched(self):
        from tempfile import TemporaryDirectory
        from types import SimpleNamespace
        with TemporaryDirectory() as temp:
            root = runner.Path(temp).resolve()
            store = root / "existing"
            store.mkdir()
            logs = root / "logs"
            with self.assertRaisesRegex(RuntimeError, "--prepare"):
                runner.run_directory(store, logs, True)
            with self.assertRaisesRegex(RuntimeError, "outside"):
                runner.run_directory(store, store / "run", False)
            with patch.object(runner.shutil, "disk_usage", return_value=SimpleNamespace(free=2_000_000_000)):
                out = runner.run_directory(store, logs, False)
            self.assertEqual(out.parent, logs)
            self.assertTrue(out.is_dir())
            self.assertEqual(list(store.iterdir()), [])

    def test_strict_check_stops_on_a_changed_input(self):
        read = runner.Path.read_bytes

        def changed(path):
            original = read(path)
            return original + b"\n" if path.name == "Audit.lean" else original

        with patch.object(runner.Path, "read_bytes", changed):
            with self.assertRaisesRegex(RuntimeError, "Proof inputs differ"):
                runner.snapshot(None, False)
            _, files, _, refs, _ = runner.snapshot(None, True)
            self.assertIn("Audit.lean", files)
            self.assertFalse(refs)

    def test_inventory_accepts_exact_match(self):
        table = b"module\ttheorem\nContactJacobian.Local\tproof\n"
        self.assertIn("Identical", runner.compare_inventory(table, table))

    def test_legacy_difference_is_version_scoped(self):
        head = b"module\ttheorem\nContactJacobian.Local\tproof\n"
        cau = b"Mathlib.Algebra.Order.CauSeq.Basic\tCauSeq.abv_pos_of_not_limZero._proof_"
        eq = b"Mathlib.Logic.Equiv.Set\tEquiv."
        win = head + b"".join(cau + n + b"\n" for n in [b"38", b"39", b"40", b"41", b"43"])
        win += eq + b"Set.sumCompl._proof_35\n" + eq + b"ofLeftInverse._proof_89\n"
        lin = head + eq + b"Set.sumCompl._proof_33\n" + eq + b"ofLeftInverse._proof_84\n"
        for version in ["0.2.0", "0.3.0"]:
            self.assertIn("Documented", runner.compare_inventory(win, lin, version=version))
            with self.assertRaises(RuntimeError):
                runner.compare_inventory(win, lin.replace(b"33", b"34"), version=version)
        for version in [None, "0.4.0", "0.5.0"]:
            with self.assertRaisesRegex(RuntimeError, "Full inventory differs"):
                runner.compare_inventory(win, lin, version=version)

    def test_missing_project_row_and_unrelated_helper_fail(self):
        header = b"module\ttheorem\n"
        core = b"ContactJacobian.AffineDisk\tPhoton.Contact.Impulse.affineDisk_zero_iff\n"
        extra = b"Mathlib.Logic.Equiv.Set\tEquiv.ofLeftInverse._proof_999\n"
        for other in (header + extra, header + core + extra, header + core + core):
            with self.assertRaises(RuntimeError):
                runner.compare_inventory(header + core, other)


if __name__ == "__main__":
    unittest.main()
