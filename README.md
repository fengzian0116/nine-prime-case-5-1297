# A Nine-Prime Totient Equation with Prescribed Factors 5, 1297

## 指定因子为 5、1297 的九素数欧拉函数方程

**Zian Feng**  
Department of Cardiology, The First Affiliated Hospital of USTC, Division of Life Sciences and Medicine, University of Science and Technology of China, Hefei, Anhui, China.

[English and Chinese PDF · 中英双语论文](paper.pdf) · [LaTeX](paper.tex) · [Lean 4](Proof.lean)

### Result

For nine distinct primes at least five, exclude $3\varphi(N)=2(N+1)$ when the prime support intersects $\{5,7,37,1297\}$ in exactly $\{5,1297\}$.

### 结论

设 $N$ 是九个互异且至少为五的素数之积。当其素因子集与 $\{5,7,37,1297\}$ 的交集恰为 $\{5,1297\}$ 时，排除 $3\varphi(N)=2(N+1)$。

## Formal proof · 形式化证明

The entry point is `main_result` in [Proof.lean](Proof.lean). The file ends with an axiom audit. The toolchain is Lean 4.36.0 and the dependency is [Mathlib v4.36.0](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842).

在仓库根目录执行下列命令。最后一行会检查定理，并列出形式化证明所依赖的公理。

```sh
lake update
lake exe cache get
lake env lean Proof.lean
```

## Integer check · 整数复算

Run `python audit.py` with Python 3.9 or later. The expected output is in [counts.txt](counts.txt). The program uses integer arithmetic and the standard library. Where applicable it checks the factor certificates in the Lean source. It performs a second enumeration, so its intermediate counts need not match the evaluation order in Lean.

使用 Python 3.9 或更高版本执行 `python audit.py`，将结果与 [counts.txt](counts.txt) 比较。程序只用标准库及整数运算。涉及因子证书时，程序会读取并核验 Lean 源文件中的证书。两种枚举的剪枝顺序可以不同。

## Typesetting · 论文排版

[English source](english.tex) · [中文正文](chinese.tex) · [Title metadata · 题名](metadata.tex)

Build the bilingual PDF with Tectonic, or run XeLaTeX twice with the Fandol and TeX Gyre fonts installed. Both language versions appear in one file, with links in the running headers.

使用 Tectonic 编译，或在安装 Fandol 和 TeX Gyre 字体的环境中运行两次 XeLaTeX。点击页眉可以在中英文之间切换。

```sh
tectonic -X compile paper.tex
```

## Citation · 引用

Zian Feng. *A Nine-Prime Totient Equation with Prescribed Factors 5, 1297*. Research note, December 2026. https://github.com/fengzian0116/nine-prime-case-5-1297
