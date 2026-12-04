# brick_pmath

伍鸿熙《数学家讲解小学数学》的中文 Lean4bricks 课程。教材题库沿用原书 42 章，共 577 关。已有整数竖式基础的学生从第一单元进入，用位值记录、等式和中文理由说明算法为什么成立。每次操作由后台的 Lean 检查，学生看到的是题目、提示和自己的解题本。

[逐关积木数与一题多解](逐关积木数与一题多解.md) · [概念与已解例题](概念与例题.md) · [课程计划](课程计划.md) · [从第一单元开始](https://ai4mathproject.github.io/brick_pmath/?path=unit1) · [章节和教材小节对照](章节索引.md) · [逐关题面与解法](全书逐关设计.md) · [分数的特例与一般证明](教学审计.md#分数的特例与一般证明) · [根、指数、对数与数的分类](教学审计.md#根指数对数与数的分类) · [教学审计](教学审计.md)

## 学生入口

[第一单元「记数与竖式的原理」](https://ai4mathproject.github.io/brick_pmath/?path=unit1) 共 29 关。第 1–4 关先学十进制怎样记录数量，由成十分组、零占位、十的幂走到[一般展开式](https://ai4mathproject.github.io/brick_pmath/?path=unit1&level=pm-01-35)。第 5 关才用 402 的退位记录解释换单位，第 9–15 关接到加减乘，第 16–21 关研究长除法，第 22–26 关证明标准记数的存在和唯一。第 27–29 关迁移到其他底数，最后独立完成[五进制的跨零减法](https://ai4mathproject.github.io/brick_pmath/?path=unit1&level=pm-11-13)。

选关页可以按第一单元的学习顺序走，也可以按教材章节找题。教材题号和旧链接继续对应原题。每题都可以撤销、重玩或翻看已解例子。

课程作者可以从独立的[教师工作台](https://ai4mathproject.github.io/brick_pmath/studio.html) 查看形式化命题、检查证明和编辑积木。两个入口使用各自的草稿。

## 按学习目的选题

教材题库覆盖全书五部分，配有包含定义和已解例题的概念卡。每张卡都来自章节 Lean 源文件，可以在对应游戏关卡中直接阅读。[概念与例题](概念与例题.md) 按主题列出定义、例题、性质、定理、反例和应用的试玩入口。例如先用具体因子认识幂，再证明同底数的指数律，然后用不同底数构造反例。

## 小学方程

从 [146B 写出第一条方程](https://ai4mathproject.github.io/brick_pmath/?lang=zh&level=pm-23-17) 开始，用天平和同价盒子找一个未知数。再到 [147A 自选两种装法](https://ai4mathproject.github.io/brick_pmath/?lang=zh&level=pm-23-21)，把一组答案写成一对袋数。随后按表找全解、加条件筛解，并把办法用于鸡兔和年龄题。学过负数后，[162C 的整数搭档](https://ai4mathproject.github.io/brick_pmath/?lang=zh&level=pm-26-7) 会说明允许负数时，为什么同一条和数关系可以一直延长。

## 方程组、辗转相除和质因数分解

[149A 鸡兔同笼](https://ai4mathproject.github.io/brick_pmath/?lang=zh&level=pm-23-29) 可以从全鸡或全兔出发，也能从头数行解出鸡数后代入腿数行。[151B 两张购物小票](https://ai4mathproject.github.io/brick_pmath/?lang=zh&level=pm-23-30) 把消元迁移到两行都含不同系数的题。

[225B 余数接力赛](https://ai4mathproject.github.io/brick_pmath/?lang=zh&level=pm-35-11) 逐行计算，228A 和 228B 证明为什么换行保持最大公约数、为什么一定停止。[229G 配质数卡](https://ai4mathproject.github.io/brick_pmath/?lang=zh&level=pm-36-43) 接到逐个质数取较小、较大重数的规则。最后可在 [229R](https://ai4mathproject.github.io/brick_pmath/?lang=zh&level=pm-36-54) 自选一对正数，把余数链、最大公约数、最小公倍数串起来验算。

## 找到某一关

[课程入口](Game/Course.lean) 按顺序导入 [42 个章节](Game/Chapters)。例如分数加法在 [C14.lean](Game/Chapters/C14.lean) 中。每关的 `challenge%` 给出实际数学命题和参考路线，旁边是积木、可选参数、错因提示和通关反馈。分数单元新增的练习和一般证明采用 95A、99A 等题号，紧跟它们所用的基础题。每关有稳定的 `pm-章号-章内关号`，所以可以分享特定关卡的试玩链接。

三种课程专用积木动作的 Lean 含义见 [Tools.lean](Game/Tools.lean)。

- `pm_step` 给一个数学量取值。Lean 验证它满足当前条件，把值记在局部上下文，并留下下一步要构造的量。例如公分母选 12 后，后面的分子要按十二分之一重新计算。
- `pm_finish` 填入最后一个量并核验全部剩余条件。题目要求最简分数时，会分别检查分子、正分母、互素和数值。
- `pm_rewrite` 把已选算式换成另一种等值写法。Lean 先验证两者相等，再改写当前目标。

证明关还使用 Lean 的等式改写、拆分目标、反证和归纳。第 36 章的素数无限性关直接沿用玩家在第 34 章证明的分解存在性。构建从各章的 Lean 源文件读取内容。

## 本地构建与验证

使用本项目 `lean-toolchain` 指定的 Lean、Lake、Python 3 和 Node.js 24 或更新版本。引擎目录中需要已有的 Lean4bricks Wasm 资源。从干净的仓库副本构建时，先准备本次发布使用的引擎和运行资源。

```sh
mkdir -p node_modules
git clone https://github.com/ai4mathproject/lean4bricks.git node_modules/lean4bricks
git -C node_modules/lean4bricks checkout --detach 0deab0dfb3a3caeeb2c0fb9332597382cff200b7
node node_modules/lean4bricks/scripts/fetch-runtime.mjs
node 构建.mjs
node 核验.mjs
npm ci --prefix tests
npm test --prefix tests
PORT=4189 node serve.mjs --dist
```

本地预览入口为[本机 4189 端口](http://127.0.0.1:4189/)。GitHub Pages 使用 `gh-pages` 分支的站点根目录。

构建会复用 `node_modules/lean4bricks` 或本机 `~/mycodes/lean4bricks`。也可以用 `LEAN4BRICKS_DIR` 指向已安装的引擎。构建时 Lake 导出关卡，生成器从导出的同一份课程写出讲义和原生 Lean 参考解，再由网页使用的 Wasm 编译器构建共享环境。[逐关积木表](逐关积木数与一题多解.md) 也随同一份课程重新生成。
