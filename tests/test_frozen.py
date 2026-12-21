"""第十一阶段补充项 6：版本冻结核对。

descent/frozen.py 记录接口版本与内核/规划器文件 SHA-256；
本测试核对当前文件与冻结记录一致。任何修改须先显式更新
frozen.py 并在报告中记录（解冻），不得静默漂移。
"""
import os
import unittest

from descent import frozen


class FrozenVersionTests(unittest.TestCase):
    def test_frozen_hashes_match(self):
        root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
        self.assertEqual(frozen.verify_frozen(root), [])

    def test_interface_version(self):
        from descent.planner_interface import INTERFACE_VERSION
        self.assertEqual(frozen.INTERFACE_VERSION, INTERFACE_VERSION)
        self.assertTrue(frozen.KERNEL_VERSION.startswith('nt-kernel/'))


if __name__ == '__main__':
    unittest.main()
