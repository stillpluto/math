"""正式重放、候选核验和搜索基线的独立清单。"""
import os
from pathlib import Path
import unittest

from descent import frozen


class FrozenVersionTests(unittest.TestCase):
    def test_frozen_hashes_match(self):
        root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
        self.assertEqual(frozen.verify_frozen(root), [])

    def test_all_replay_modules_pinned(self):
        root = Path(__file__).resolve().parents[1]
        sources = {p.relative_to(root).as_posix() for p in (root / 'lean_replay').iterdir()
                   if p.suffix in ('.py', '.lean') and not p.name.startswith('test_')
                   and p.name != 'bench.py'}
        self.assertEqual(sources | {'lean_replay/lean-toolchain', 'lean_replay/lakefile.toml'},
                         {p for p in frozen.REPLAY_HASHES if p.startswith('lean_replay/')})

    def test_search_is_not_kernel(self):
        self.assertIn('descent/plancheck.py', frozen.KERNEL_HASHES)
        self.assertFalse(frozen.KERNEL_HASHES.keys() & frozen.SEARCH_HASHES.keys())
        self.assertEqual(set(frozen.SEARCH_HASHES), {'descent/bidir.py', 'descent/ntkernel.py',
                                                     'descent/proofengine.py'})

    def test_interface_version(self):
        from descent.planner_interface import INTERFACE_VERSION
        self.assertEqual(frozen.INTERFACE_VERSION, INTERFACE_VERSION)
        self.assertTrue(frozen.KERNEL_VERSION.startswith('nt-kernel/'))


if __name__ == '__main__':
    unittest.main()
