# 延迟归档：原子分类隔离原型与封存素材（deferred）

结论先行：本目录是实验快照，非可执行交付，未做新正式测量。
本轮仅按字节归档历史隔离原型与未开封素材；未改任何实际执行
代码、配置、测试、现有测量，未把隔离补丁装入本树源码，未提交
Git。三份报告与 `results/directions/atomic-dev/` 为来源树原样
复制（非缓存文件）；所有正式结论仍须既有独立内核针对原题
重放，本轮无此重放，故不新增任何 PROVED/DISPROVED。

## 精简相对还原命令与范围

基线 `main@8e7ebda59e489cab8f50604bdd6e88010f3e5e87` 的干净
archive 上依次应用（在交付仓根目录执行）：

```
git archive 8e7ebda59e489cab8f50604bdd6e88010f3e5e87 | tar -x -C <临时目录>
patch -p1 -d <临时目录> < results/directions/repro/discovery-v1.patch
patch -p1 -d <临时目录> < results/directions/repro/logic-v1.patch
patch -p1 -d <临时目录> < results/directions/repro/atomic-v1.patch
```

`atomic-v1.patch` 为 `-U0` 相对补丁（相对上两补丁还原后的
树），仅含以下 8 件：

- `descent/{frozen,qcheck,qsearch,whitelist,qatomic}.py`
- `tests/{test_order_cover,test_divisibility_cover,test_qatomic}.py`

补丁 SHA256 `e8ed334800bf3a6e72982b5c73a9f0f9a017b3dac21791c1c9fd01852fb348af`
（67535 字节）。本轮在全新临时副本依次应用三补丁后核对：8 件
与来源原型逐项 SHA256 一致；`descent/`、`tests/` 全体非缓存
文件（266 件，按「相对路径+空格+SHA256」排序列表）清单摘要
`1bdf89e1373c00035fb68982d6f5daa9af696bebd6f0624a68b085a5e1620be9`
与来源原型一致。此为摘要核对记录，不是正式测量。

## 主要来源 SHA256（来源原型，逐项复核一致）

| 文件 | SHA256 |
|---|---|
| `descent/__main__.py` | `e4d23d280325ee31df9da51d90928633a05279c045782411181d8648dccbd169` |
| `descent/qsearch.py` | `d7e00febc5685d3dc53f125791473d229817acb79aad1b62d7b6a09946861d46` |
| `descent/qcheck.py` | `5f4811779aea9b9588a90e55b59425bbc32ad8ddb2018c4265f1174e8133211d` |
| `descent/whitelist.py` | `6a49e2805d5d71541827f69b0967a3c6d976219eac93d9900225e661cea5d6c2` |
| `descent/frozen.py` | `0b4e32c346274b9e89f5a2bc02d180efd33bdc4d435ec31faefdad6ff54c40f1` |
| `descent/qcombine.py` | `be0b86f562303b4fae700e87c4f3e2ea0abb54bb2c9a4abe57d5edf79deb75a1` |
| `descent/qdirection.py` | `a9ec93bbae637584f6ee628401b602c41ad359bf54780f56918fa3a2aae870b7` |
| `descent/qbranch.py` | `407180986b9957221e056096ab7967df0847f3216ddecb31dd5da3c43b123fc3` |
| `descent/qlogic.py` | `a41ca1ba502542af2d6bf2b300dfa3aa3e6301e8b822c152da81cb6788dd9426` |
| `descent/qatomic.py` | `4268dc443d1b476eae0055f11aace82ea8fec7b11815008c32db81fb7495b137` |

## 隔离属性与审核遗留（未在本轮修复）

- 三可信文件（`frozen.py`、`qcheck.py`、`whitelist.py`）与主干
  集成版不同，属于隔离实验 1.9；差异仅存于 `atomic-v1.patch`
  快照，绝不装到本树源码。
- 建池期间无完整截止检查。
- 部分切片仍误归 `callback_limit`。
- 派生/排序无独占证据。
- trunk 关开关模拟。
- 旧核 1.8 重放拒新叶。

## 封存素材 L、P（匿名，仅字节状态）

L、P 仍封存。本轮仅按字节复制并核验 SHA256，未查看或打印
文本、未解析内容、未运行实验，不提供任何题意或解法；未开封
前结论为 UNKNOWN。后续考虑相似题时仍只按跨命题可复用搜索
处理，并须由既有独立内核针对原题重放。

| 素材 | 输入 SHA256 | 键 SHA256 | 清单 SHA256 |
|---|---|---|---|
| L | `1e125e2accc3e4e8819d09ba472d598d3283d610b0cabb7331ded4fb29e447bf` | `41ed1bcfd6eec8d09709447223315cb15c68990b04df03b79d3090ee4efe0a68` | `48791d070182c7c3a2def722b6c1c30e23ef292614ddb94b9d521061d2668351` |
| P | `82e6b446c674fb3251a5bef30c5b28fb2de5dec5febe50fac11c5b5d761e124f` | `9faf571bbd257ff6b9d85650117f3f2f22686e19ad5ff4d0a603d1c161638216` | `ac8c9d2c55859d5f1f6c7ade9a45b7b82f76dbd74f08a51bc4bbc7c60ab5d1cf` |

归档落点：`benchmarks/dir_sealed_{l,p}.json`、
`results/directions/sealed_{l,p}_{key,manifest}.json`。

## 本轮交付清单与边界

- `results/directions/repro/atomic-v1.patch`
- `results/directions/atomic-dev/`（非缓存文件原样复制）
- `reports/direction-atomic-pilot.md`、`reports/direction-atomic.md`、
  `reports/direction-divisibility-cover.md`（原样复制）
- 本文件 `reports/directions-deferred.md`
- 上表 L、P 六件封存字节副本

除上述允许路径外未写入任何文件；既有工作树改动保持原样。
