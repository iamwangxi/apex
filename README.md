# Apex Math 论文验证与研究补充

本仓库汇集了围绕三篇 Apex Intelligence 竞赛论文开展的 16 项工作，包括逐步证明审计、Lean 4 形式化、可复跑的计算证据，以及对原论文结论的推广与反例。

This repository collects proof audits, Lean 4 formalizations, reproducible certificates, and mathematical follow-up work for three Apex Intelligence competition papers. Most packages have an English README, and package-level guides record the scope and assumptions of each result.

## P01 · Seifert 曲面与 Kakimizu 复形

研究从结的不可压缩 Seifert 曲面出发。交换理论部分覆盖抽象可缩性、几何交换引理和边界紧性。链环部分比较几何不交复形与循环距离复形，并研究具体链环类的可缩性。[原论文（2026-09-11）](https://math.apexin.net/papers/seifert-surfaces.pdf)

| 研究包 | 内容 |
| --- | --- |
| [Theorem B · Lean](p01-seifert-surfaces/exchange/theorem-b-lean/README.md) | 形式化抽象交换复形的可缩性。应用到结与链环时仍依赖明确列出的几何输入。 |
| [交换引理审计](p01-seifert-surfaces/exchange/lemma-audit/README.md) | 拆解 Theorem 5.1 的 87 个步骤，列出原证明的修补、依赖与待核事项。 |
| [边界紧性](p01-seifert-surfaces/exchange/boundary-compactness/README.md) | 在光滑固定边界极小曲面已存在的前提下证明边界紧性与最终同痕，给出 finiteness 与滑动边界极小值的应用。 |
| [等变交换](p01-seifert-surfaces/exchange/equivariant-exchange/README.md) | 研究保持复杂度的有限群作用，证明抽象交换复形的不动点空间可缩，并给出条件性的结对称应用。 |
| [问题 F](p01-seifert-surfaces/open-question-f/README.md) | 给出复合结和素结的反例，以及无环面结外部的有界亏格有限性。 |
| [Seifert 纤维化与图链环](p01-seifert-surfaces/links/fibred-and-graph-links/README.md) | 给出一般的几何／循环复形比较，以及多类图流形链环的可缩性结果。 |
| [链环的部分推广](p01-seifert-surfaces/links/partial-extensions/README.md) | 包含 Hopf 纤维链环、环带卫星和连通和的具体计算。 |
| [平行链环族](p01-seifert-surfaces/links/parallel-families/README.md) | 研究二桥结、环面结生成的递归类和纤维结的平行链环，详述整数 framing 与取向的适用范围。 |

## P02 · 亏格二曲线复形

从六标点球面的弧复形和 Budget 引理出发，研究亏格二曲线复形的条件式可缩性，以及更一般的有界交数复形的连通性和不动点。[原论文（2026-09-11）](https://math.apexin.net/papers/curve-complex-genus-two.pdf)

| 研究包 | 内容 |
| --- | --- |
| [曲线复形 Lean v2](p02-curve-complex/lean/v2/README.md) | 当前形式化入口。主定理显式接收 40 条经典输入，并给出八边形模型、弧复形维数与极大面分类的验证。 |
| [曲线复形 Lean v1](p02-curve-complex/lean/v1/README.md) | 较早的 43 输入版本，保留其定理类型、源文件和独立验证入口。 |
| [六点 Budget 验证](p02-curve-complex/budget-validation/README.md) | 复现六标点球面上的有限分类，随包提供 191 个 host 和 658 项类型记录。 |
| [高阶连通性与不动点](p02-curve-complex/connectivity/fixed-points/README.md) | 给出高阶连通性范围、亏格二不动点比较，以及完整映射类群的等变性障碍。 |
| [连通性再提高一阶](p02-curve-complex/connectivity/plus-one/README.md) | 给出有界交数曲线复形的改进连通性范围、有限替换论证和支持有限步骤的组合检查。 |

## P03 · 凸 Nivat 问题与星形配置

从星形配置的 Theorem A 入手，进一步比较有限窗口复杂度下界，求出伸缩窗口中的精确渐近系数，并研究准多项式的周期。[原论文（2026-09-12）](https://math.apexin.net/papers/convex-nivat.pdf)

| 研究包 | 内容 |
| --- | --- |
| [Theorem A 验证](p03-convex-nivat/theorem-a-validation/README.md) | 补全从上游结构到构造代数模块的推导，验证星形配置在非空有限格凸窗口中的下界 $\lvert S\rvert+1$。 |
| [互补下界](p03-convex-nivat/complementary-bounds/README.md) | 比较凸截面与全部二次位置给出的下界，提供具体窗口的证书、重建和负控。 |
| [星形配置的精确渐近](p03-convex-nivat/star-asymptotics/README.md) | 研究凸窗和非凸窗的面积系数、有理多边形窗口的最终准多项式，以及线性项和常数项的最小周期。 |

## 本地复跑

```sh
git clone https://github.com/iamwangxi/apex.git
cd apex
```

以下命令均在对应的**研究包目录**内运行。完整复跑请使用 Linux 或 macOS。原包的说明提供依赖版本、预期输出和证据边界。

| 想检查的结果 | 入口 |
| --- | --- |
| P01 · 交换复形 Theorem B | 安装 Elan 后运行 `lake exe cache get` 和 `python3 verification/verify.py`。[构建说明](p01-seifert-surfaces/exchange/theorem-b-lean/README.md#build-and-verify) |
| P01 · 图链环计算 | `python3 -B scripts/run_all.py`。[计算说明](p01-seifert-surfaces/links/fibred-and-graph-links/scripts/README.md) |
| P02 · 曲线复形 Lean v2 | 安装 Elan 后运行 `lake exe cache get` 和 `python3 verification/verify.py`。[构建说明](p02-curve-complex/lean/v2/README.md#build-and-verification) |
| P02 · 六点 Budget 证书 | `python3 -B code/verify_certificates.py`。[完整复跑](p02-curve-complex/budget-validation/REPRODUCE.zh-CN.md) |
| P03 · Theorem A 证书 | `python3 -B code/verify_all.py`。[完整复跑](p03-convex-nivat/theorem-a-validation/REPRODUCE.zh-CN.md) |
| P03 · 互补下界 | 分别运行 `python3 -B 检查器/独立重建检查.py` 和 `python3 -B 检查器/障碍与无限族检查.py`。[复跑说明](p03-convex-nivat/complementary-bounds/复跑说明.md) |
| P03 · 星形配置的渐近计算 | `python3 -B scripts/verify.py`。[计算说明](p03-convex-nivat/star-asymptotics/README.md#reproducing-the-computations) |

三个 Lean 工程各自使用包内的 `lean-toolchain` 和 `lake-manifest.json` 锁定版本。GitHub Actions 在 Ubuntu 上运行 [Lean 验证](.github/workflows/lean-verification.yml) 和 [Python 证据复跑](.github/workflows/python-evidence.yml)。带 `MANIFEST.sha256` 的研究包可以在其目录运行 `sha256sum -c MANIFEST.sha256` 或 `shasum -a 256 -c MANIFEST.sha256` 校验发布文件。

互补下界包的 `复跑.py` 还检查投稿字数。当前 GitHub 公式版正文为 20,841 个 UTF-16 单元，超过该脚本的 20,000 上限。历史标签 `p03-nivat-complementary-bounds/v1.0` 的正文为 19,846 个单元。上表的两个检查器可直接复跑当前包的数学证据。

## 版本、引用与许可

合并保留 16 个原仓库的提交历史、研究包文件和原有相对路径。引用特定稿件或证据时，请使用包内记录的版本和哈希。[原仓库、导入提交与历史标签索引](PROVENANCE.md)

许可证随各研究包保留，具体适用范围见包内文件。P03 互补下界包的原发布未附独立许可证，授权信息以原发布方为准。数学论证的输入、AI 协作披露、审阅范围和有限计算覆盖以各包说明为准。
