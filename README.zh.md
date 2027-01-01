# 由元素各自的次数上界推出和积增长

[English](README.md)

研究初稿 v1.0.0，2026 年 12 月 31 日 · [论文](manuscript/paper.pdf) · [TeX](manuscript/paper.tex) · [目标命题](lean/Targets.lean) · [Lean 核验入口](lean/Check.lean)

取许多个不同素数的平方根。每个平方根都满足一个二次方程，但要把它们全部放进同一个域，所需的扩张次数可能呈指数增长。能否利用这种自由度，让和集与积集都保持很小？答案是否定的。我们证明，对任意固定的项数，即使各元素来自不同的数域，也能得到接近最大的增长率。

对于实数上的反例，还有一个逆向结论。存在规模任意大的实数集，含有 $N$ 个元素，其和集大小至多为 $N^{1.9}$，积集大小也至多为 $N^{1.9}$。我们证明，这样的集合至多含有 $N^{0.9+o(1)}$ 个次数不超过 $d$ 的元素，其中 $d$ 可取任意固定值。利用一个已知的实数反例，我们构造出至少含有 $N^{0.9}/8$ 个整数的例子。

关键步骤是把 Alpöge、Anonymous 和 Claude 的三集合定理从三个集合共处同一数域的情形，推广到仅对其中一个集合的元素逐一限制次数、另两个集合不受限制的情形。[Bourgain 和 Chang](https://doi.org/10.1007/s11854-009-0033-0) 曾在积集较小的假设下研究元素各自的次数，也曾根据所要求的幂次选取运算项数，得到很大的增长率。这里的项数是预先给定的。

## 主要估计

在一个特征为零的域中，设 $A$ 含有 $N$ 个元素，$X$ 是它的任意一个子集，且其中每个元素在有理数域上的次数都至多为 $d$。对于固定的 $d\ge 1$、$h\ge 2$ 和 $\varepsilon>0$，本文证明对所有充分大的 $N$ 都有

$$
\max\{|hA|, |A^{(h)}|\} \ge N^{1-\varepsilon}|X|^{h-1}.
$$

两种运算均允许重复取项。$A$ 中的其他元素可以是超越元。在三集合定理中，只有求和与求积共用的那个集合需要满足逐个元素的次数上界。这里不要求高度满足任何条件。

若两个结果集的大小都至多为 $N^{h-\delta}$，由此得到的 $|X|$ 的上界指数为 $1-\delta/(h-1)+o(1)$。在以下两种情形下，我们构造的例子达到了该指数，误差仅为 $o(1)$。其一是 $0<\delta<0.101031$ 且 $h=2$，其二是 $0<\delta<0.101031(h-1)/2$ 且 $h\ge 3$。论文还给出了一个允许次数上界随规模变化的充分条件，其量级为连续取九次以 2 为底的对数。本文尚未确定其最优量级。

## Lean 证明核验了哪些内容

这些定理明确列出了所需的输入。源文件使用 Lean 4.33.1 和模块命名空间 `IDSP`。它们证明了归约、新的界以及最优性的传递，没有在本项目中构建主要的外部定理。即使一个蕴含命题的公理报告没有问题，仍须另外提供其前提。

| 论文中的结果 | 代码入口 | 输入 |
|---|---|---|
| 1、2 和 3 | `checked`、`two`、`many`、`three`、`joint`、`few` | [Common](lean/Targets.lean)，或通过 [Input](lean/Input.lean) 引入的两个显式版本中的任意一个 |
| 4 | `AAC`、`Sernau`、`fromAAC`、`fromSernau` | 外部结果，此处只证明阈值之间的转换 |
| 5 | [localize](lean/Localize.lean)、[partners](lean/Partners.lean) | 像集大小不满足要求，以及碰撞的封闭性 |
| 6–8 | [extract](lean/Extract.lean)、[fix_sum 和 fix_prod](lean/Rigidity.lean)、[unique_sum 和 project_prod](lean/Projection.lean) | 有限群假设和域的相关假设 |
| 9 | [count](lean/Count.lean)、[descent](lean/Transfer.lean)、[threeAt_of_field](lean/Three.lean) | 两个关于共同数域的估计和数值条件 |
| 10 | [sharpness](lean/Sharp.lean)、[fromYu](lean/Examples.lean) | 规模任意大、指数有固定降幅的实数例子 |
| 11 | [varying、growing、growingJoint、growingFew](lean/Uniform.lean) | 定理 4，或经 `aacOfSernau` 引入的 Sernau 的结果 |

在 [Growth](lean/Growth.lean) 和 [Applications](lean/Applications.lean) 中取 $k=h-1$，在 [Mix](lean/Mix.lean) 和 [Sharp](lean/Sharp.lean) 中取 $k=h-2$。最优性命题使用 $s=\delta/(h-1)$。Lean 中的计数下界针对次数至多为一的元素。构造选取的是自然数。论文中的数值示例以及与对数次数示例的比较均为纸面推导。Lean 中量化的域属于 `Type`。

## 输入结果的来源

* [Alpöge、Anonymous 和 Claude](https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/statements/ErdosSzemeredi.lean) 的三集合结论是本项目的一项输入。参见其[证明入口](https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/03-effective-mordell-skolem-ridout/src/Statements/ErdosSzemerediProved.lean)和 [Sutherland 对第 19 条命题的核验](https://math.mit.edu/~drew/alpoge-anon-claude/projects/03-effective-mordell-skolem-ridout/index.html#ErdosSzemerediProved)。单独的命题文件给出的是挑战题。
* [Sernau 的版本](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/Theorems/SumProduct.lean)给出的阈值更小，是对同一工作的改写。参见[核验记录](https://math.mit.edu/~drew/abc-lean/)。
* [Bloom、Sawin、Schildkraut 和 Zhelezov](https://arxiv.org/abs/2605.28781v1) 给出了定性的幂次改进。具体范围采用了 [Yu 的定理](https://github.com/spiderduckpig/real-sum-product-1898969/blob/eb2089e0feb21988d1a6eda163854896fd91997d/Solution.lean#L26-L31)中合取命题的第二项。参见 [Palomar 记录](https://data.palomar-registry.org/entries/PALOMAR-2026-12-19-000105-v1.json)。

## 复现

请使用 Linux 或 WSL、Git 和 Python 3.10 或更新版本。核验程序需要一份本地检出的 Mathlib。请使用提交 `819816b2e0a3bf405af45ae5c7af2491d8f5bee6` 对应的 Lean 4.33.1 和[指定修订版本的 Mathlib](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474)，依赖版本见[清单](lean/dependencies.txt)。本项目源码树所在的路径可以包含空格。

在解压后的根目录运行 `sha256sum -c SHA256SUMS` 核验归档清单。请将两个目录设为相应路径，在配置就绪、依赖已编译的 Mathlib 本地副本中执行以下命令。

~~~bash
project="$PWD"
cd "$MATHLIB"
lake env python3 -Bu "$project/lean/verify.py" --mathlib "$PWD" --fresh
~~~

若从尚未编译的指定版本 Mathlib 本地副本开始，请先获取与其匹配的构建缓存，例如运行 `lake exe cache get`。若 Lean 环境已配置好，且 `LEAN_PATH` 包含相同的已编译依赖，可直接调用 `python3 -Bu "$project/lean/verify.py" --mathlib "$MATHLIB" --fresh`。脚本本身从不下载依赖。它检查 Lean 版本、Mathlib 修订版本和目标文件的哈希值，不验证编译器或已编译依赖的来源真实性。

程序使用一个新建的空输出目录，按顺序编译全部 19 个项目模块。脚本会检查 31 份指定名称的公理报告，确认在要求多项定理类型时两项定理会如预期被拒绝，并使用 Lean 自身的内核逐个重放模块。故意触发的类型不匹配提示之后应出现通过消息。可选参数 `--fresh` 还会从空环境开始重放整个导入闭包。这一步使用同一个内核实现。成功运行的最后一行会显示通过消息，退出码为零。

PDF 的生成方法见[编译说明](manuscript/BUILD.md)。请按其中的说明另行获取锁定版本且未经修改的 JMLR 样式。生成标有日期的版本时使用 `SOURCE_DATE_EPOCH=1798675200`。脚本会检查样式文件的摘要值。跨平台比较时，除元数据外，还应检查可见内容和链接目标。

## 署名与条款

关于元素各自次数的问题和初步思路源于一次由用户主导的 AI 研究讨论。OpenAI Codex 完善了论证，撰写了证明和稿件，并在本地进行了核验。尚待独立的人工审阅。这里不表示已向期刊投稿或获得期刊认可。

* 原创 Lean 证明与核验代码采用 [MIT 许可证](LICENSE)。稿件编译工具和空白模板有[各自适用的 MIT 许可声明](manuscript/STYLE-LICENSE)。
* 在享有相应权利的范围内，原创文字、TeX 稿件和 PDF 采用 [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)。分享时请以上述标题和版本署名，附上[来源链接](https://github.com/Myles-Math-Research/individual-degree-sum-product)和许可链接，并标明改动。
* 第三方材料保留各自的条款。对于改写为输入的上游命题，请参见[署名说明](NOTICE.txt)和 [Apache 2.0](Apache-2.0.txt)。本归档不再分发 Lean、Mathlib、外部证明仓库或 JMLR 官方样式。
