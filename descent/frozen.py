"""核验、搜索基线和 Lean 重放代码的独立冻结清单。变更依据见 STATE.md。"""
import hashlib
import os

INTERFACE_VERSION = 'planner-session/1.1'
KERNEL_VERSION = 'nt-kernel/quantified-1.8.6'
PLANNER_VERSION = 'proofplan/poly-euclid-1.0'

KERNEL_HASHES = {
    'descent/algebra.py': '040813800d414477a56acf9bf71c4f9812f56a36583c6eb88eeedc9f3279b8d6',
    'descent/binary.py': '71264d812906f9f94fd1a5464df9c37fd41a96023fa3dac4b1793674e4341e3f',
    'descent/branches.py': '16aa539f8bddce037c4d49219fa423eef5497a8ae25203c033a8b2b8576352d7',
    'descent/check.py': '053c1bf957fe941fe28cd69e6b9d34e0e19af1fa2941489709d3546fc5732fa7',
    'descent/distribution.py': '9d9b9a80d1e0831a6e69b475504a6ed5c11a457c5b1920511cbc9e1c28f9c222',
    'descent/facts.py': '7ed867e337628c4a57246d8d12e0ca3b2bcbf72e043407a2addf91aa600462a0',
    'descent/forms.py': 'b15b5772bd82fa4375eecf0903ba399421012c72203680eccf7369fcb57b7d6f',
    'descent/gdcheck.py': '6592c800f4b2e91a1755db8b33431f5f960ac46977238bd32f96d7068889cba3',
    'descent/kernel_route.py': 'ca7bb768dfc083104a15c314db57d038ff9d53b5cc23f3a2fa8444e5953419ee',
    'descent/normring.py': '4d34aa640af07bf0399d9e9e771f9ce81ac25779630fd347b1dcfd469367a5ec',
    'descent/ntcheck.py': '25a8ffd093e2923da9497959e29f43b2f7da28ab9a613f5b0fc723a60c12bcce',
    'descent/ntfacts.py': '12e7afb9571073d7dbdc398edfb6a1c68e69b13014d5dbbd15994ebd36aebfa5',
    'descent/ntresidue.py': '365a401476ca760ab0fe60b710fb0587600bf0ea728a779babab18fedd29489d',
    'descent/plancheck.py': '6bf93b986d89008e6f0ed1d1059e56e548016f527beb284d077f86e73012f068',
    'descent/power_check.py': '7cf2764592c19ec5b2087a26f094e5c4d32d6e6b164e703f901055ffb2a031cd',
    'descent/proofcheck.py': '877fbba86d413b83447e794437759d7ab9c7fb9b3cdc78d50ad613417b37686b',
    'descent/qbalance_check.py': '1ea516259a5ea488672c28a4352676759c50d899b1fb57f07ac27f2977580552',
    'descent/qcheck.py': 'aef1816f263da34900aa695a50454160b7bc812de4b8ed4efcc424c31ef64b6d',
    'descent/qcollision_check.py': 'fa00d7f82de4c20983f028b51ac19d6fa576b7bcd6d3cdc90864046b06b0ef15',
    'descent/qcompose_check.py': '36913f2bc1158ba7451b4801a0ddf0e92fcd3c151e07e3ac661bcddba16853d2',
    'descent/qdescent.py': 'bc07e778e787b36f9564d438be1852671881e8bc28b1ad3b57406a084eba6410',
    'descent/qeuclid.py': 'd20885a57612ef48fe5e0bd8256c54eda67f980b07915db52d08b5e18fced9c4',
    'descent/qformula.py': '96c10758ba3d28ce9b3a3e41ae17122b1344764ed6b2beb79bf804483880a421',
    'descent/qhalf.py': 'b9397f6cb759c2200a8d4d8dc5f35f702b86265bb88aa6b698c322b84f7abc9e',
    'descent/qinterval_check.py': 'c65a3781bf8501e381634a32a9658e5c90406954f7354ffbf1260cbcda8bf5b5',
    'descent/qinvariant.py': 'f9edc36f0469f3ad2ccb03d3eb111f5d1c64194a00e1bab6a0ee3dac94fbb1c5',
    'descent/qlinear.py': 'eb1a99eaedf9e7bc8027ec608e7ecc74734ca4f8d3ee03a4d5fa1d6e3fc2125c',
    'descent/qnonneg.py': 'b0c5c09af68b83bd161967c49fd0e71562d20ab6f3401c3d80637d1b41bab0f2',
    'descent/qorder.py': 'd3ca515d568b5e2d46858281cb36937cd3ffa08230d4b9d6e701f70bbf0fcd44',
    'descent/qpolyorder.py': '237c593d7df0a42b8bd5092d76227ae181d84066ac5682950127e8cf2a3eb2b2',
    'descent/qrecurrence.py': 'a8b1b340be3d2b0d5fb061186d28c9a2fc5dff46127231c96cc7bfe176c55dd3',
    'descent/qrep_check.py': '3374a2c25a53e2575b5e136c63fd6e851a2ca3ba2752664986643f2c15c031fb',
    'descent/qresidue.py': 'dfb003be1ba04ea149b2ae6bf53a5cf001a699ff27d33677ae226f94c9bfa620',
    'descent/qroots.py': 'f763113e24a9de1adcbf6bb0f506e4f18ca137e0e4a2c34dbdbecb8ad8d52fe5',
    'descent/qshift.py': 'c232f20b8f36f8bdb92d46300634a7b5e238683f1645b2bcfd236c63f81edaa3',
    'descent/qshift_bridge.py': 'ce8c23441c3470d6d5eb90f634f371c54847e99fe11bb0d76949c4f1e01a3fe4',
    'descent/qspec_check.py': '82e6e36335dec1f2ed43db8da4f1f49a17f0dc24db60b56b74c9a2bc671425b9',
    'descent/rules.py': '17cb7a11ebe656922317050e2ab7d38f3adc3fefaa355628dafe761a5c3a0da9',
    'descent/statement.py': 'a7c091a437373587639cca28bf494e8f0669efddd6530d66154245b8025a8922',
    'descent/valuation_proof.py': 'ad578a93febc0deba6c4c7917e7b6dfb50afb894f684b06061370a4da21fa04d',
    'descent/whitelist.py': '3af1d0af119ae642a62215843f542a7649ec424bc667f3c9f142bea16b1c6814',
    'descent/qfinite_check.py': '9f9d5fb1bc78647d60ed52aeb3a4d4697f7f550af7f8f1200290b329a48000cb',
}

PLANNER_HASHES = {
    'descent/planner_interface.py': 'de1e0b7e659de8ef37fc358f2757ca2d8037a4c66290859a708d411cfb0026cc',
    'descent/proofplan.py': '1d223bc73d1f59c72d5e4e83c6065c25cddddcb853e15938ce46dc8af49924a7',
}

REPLAY_HASHES = {
    'descent/__init__.py': '49bf5e514e59864ffbadeba7942a54a869c3f028f1807568ab9178d5775e4f48',
    'descent/__main__.py': 'a92df92e4e1d1ac224c8046f0169ccb5d4a325c04237d152758c0505d1e2e9f8',
    'lean_replay/FiniteCount.lean': 'a406bee337bfc39066f722c66ecca8191de87882332be9c599255e0d2b926a02',
    'lean_replay/Descent.lean': '3704ff53e60ed906af3db6bb6700c86b0e12b65e281430031b6c99c58b76f122',
    'lean_replay/Elementary.lean': '4f155d9e6d6d07b29af872a602470c5637b9dea6cc7425241ca61771d6aa34bf',
    'lean_replay/Roots.lean': '580b2cbd85e840fa52c148072cc7741474263b43671a6300ac21b130f4210575',
    'lean_replay/SquareDivisor.lean': 'a69d2b1a0533120f111ae8ce7ee945a99562feeb4577fe4ea6ab1b7a600e74f0',
    'lean_replay/__init__.py': 'e9db265f6a57846216bbb705259d5aa6674927645f2bc801b35c92f3d4c61577',
    'lean_replay/algebra.py': '4bb62615a65f197bfe1da79d047fc49f2c5c860ecf11c1831923f5368a84eeff',
    'lean_replay/check.py': 'e0f699be251317ff3e7261bc0d0e27ecc076effa287b0cad938419105f62e297',
    'lean_replay/congruence.py': '7fec5b378b7659ee4ea3c697ab462b9b27243060723a7434b8ffb94b45baff18',
    'lean_replay/constructive.py': 'b5e5ac0be1ac507df77b172dcfa60c1ffae841423dd19a91169172071c98ac64',
    'lean_replay/counterexample.py': 'b0e45bdcd8b7a8da3e8fe0f4270f958502c8e1dc1a0da372d48f1228ef5f2056',
    'lean_replay/deduction.py': '679fed7891515e06961be99a8077a39fb66bfffbf6c0cd5b19682e51c649fe20',
    'lean_replay/eliminate.py': 'aa9f56314c8aa05a3cd9d15ecffd1a835f57b2d6a94c04909ea5ae1d6e4b78b4',
    'lean_replay/emit.py': 'bf91dd303e201abb0399ca1013d017f1cd04b2aacda3878df7d150651558fb51',
    'lean_replay/formula.py': 'ea5bd167b36c83b57885ba9db2aa6da07e4a0059797a49be46d7554bbb46de4d',
    'lean_replay/induction.py': '43b62e39436c08f7aac78ea1d02e377ad231d3bc0cab4dc71e1d053dd5df3ce7',
    'lean_replay/integer.py': 'd40f08818d7e6d833b09135a391ec3a28b72bdd7a74ff708cceb0b22ec4425d2',
    'lean_replay/lakefile.toml': '53fa4271b397e990b735d3193b7afceb27ec44b53dead2fb2a1eee7151543722',
    'lean_replay/lean-toolchain': '8f6680f8389e8adee06cb2bd44372c6d60dce0e8301630b61a99a5642d1bd71b',
    'lean_replay/nonnegative.py': '232a6e50bafec077d6bb2895b8bbb40fb68d20a40af496aab82f466258f41759',
    'lean_replay/polyfactor.py': '0e4a1b5d467d986813eda386c04b4f0f114074c2882f1fc8904b3840691fb5e0',
    'lean_replay/roots.py': '813217d5e0583b1a72df2b408273837e1e1ffb378efb002c225db2e9bb252557',
    'lean_replay/tactics.py': '415034fe069548334bda03023d7398e649d6c51f1bb389a5219aad3981f4f8d6',
}

SEARCH_HASHES = {
    'descent/bidir.py': 'f9b3870c57a8c51cd268264d23dc10692606b9e81afeccc9e2598232f85d2b7e',
    'descent/ntkernel.py': 'f98fab12ef7b027b29427ef9ceb70a47bc5f9090548dae0ea82ea0362c3f1d99',
    'descent/proofengine.py': '1053d8227101a7b52ff21f9df064570cb6816dd19868dd3516b07c53178e2234',
}

KERNEL_FILES = list(KERNEL_HASHES)
PLANNER_FILES = list(PLANNER_HASHES)


def verify_frozen(root="."):
    """逐一核对冻结清单，返回缺失或内容漂移的文件。"""
    bad = []
    for group in (REPLAY_HASHES, KERNEL_HASHES, PLANNER_HASHES, SEARCH_HASHES):
        for rel, expected in group.items():
            try:
                with open(os.path.join(root, rel), "rb") as source:
                    actual = hashlib.sha256(source.read()).hexdigest()
            except FileNotFoundError:
                bad.append(rel)
                continue
            if actual != expected:
                bad.append(rel)
    return bad
