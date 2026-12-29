# Lean ML-DSA Codec · ML-DSA 编解码

[LeanFactory](https://github.com/shencebebetterme/LeanFactory/blob/main/README.zh-CN.md)

[项目首页](../README.md) · [完整证明](../MlDsa/Neighborhood.lean) · [实验记录](sweep.md) · [源码对应表](correspondence.md)

用 Lean 4 验证 ML-DSA-44、65 和 87 签名字节的编解码。成功解码的字段重新编码后会逐字节还原原输入，包括填充区。证明范围限于编码格式。

[复验命令与证明](https://github.com/shencebebetterme/LeanFactory/blob/main/PROJECTS.md#lean-ml-dsa-codec)

## 核对一条公开签名编码

[三个样例](../examples)直接取自仓内锁定的 ACVP 样本。[命令行](../scripts/signature.py)接收一行
`signature LEVEL TEST_ID HEX`，级别为 44、65 或 87，字节数从 1 到 4,628。

```sh
lake build
out=$(mktemp -d)
python3 scripts/signature.py examples/signature44.txt --write "$out/Codec.lean"
python3 scripts/signature.py examples/signature44.txt --verify "$out/Codec.lean"
python3 scripts/signature.py examples/truncated.txt  # exit 1
```

Lean 求值器先给出判定，内核随后对完整字节独立复核。退出 0 还证明可以逐字节重新编码。退出 1 证明该字节串在对应 RustCrypto 模型中没有合法编码。退出 2 表示格式错误、读写失败、证书不匹配或工具故障。截短一字节的样本会触发拒绝。

验证时重建包含整份记录 SHA-256 的证书并逐字节比对，只运行重建的 Lean 源码。信任封装工具和十六进制解析。用例号仅作标签。格式通过无法证明签名真实性或数据出处。证书包含原始字节，请只使用公开样例。

## 分界点如何改变解析结果

ML-DSA-44 的提示区前 80 字节保存索引，最后 4 字节记录每行结束时累计用了多少个索引。把前两个索引固定为 7，其余全填零。只改一个分界点，会发生什么？

| 四个分界点（十六进制） | 四行各自的索引 | 解析结果 |
| --- | --- | --- |
| `01 02 02 02` | `[7] [7] [] []` | 接受基准样本 |
| `02 02 02 02` | `[7,7] [] [] []` | 第一行出现重复值，拒绝 |
| `01 01 02 02` | `[7] [] [7] []` | 第二行变空，接受 |
| `01 02 02 03` | `[7] [7] [] [0]` | 填充中的零变成有效索引，接受 |

**三组参数各有且只有 512 种单字节改动可以通过解析。** 这个数针对上述两行各有一个 7、后续行全空的构造。两个 7 各能替换成另外 255 种值，再加上表格最后两种分界点改动。Lean 证明了这个清单无重复、无遗漏，每一项都真的改变一个字节。任意通过长度、字节和响应范数检查的前缀都满足[这个定理](../MlDsa/Neighborhood.lean)。

[实际对照](../interop/src/sweep.rs)固定三条公开的 NIST 样本前缀，改变 228 个位置的每个字节，各尝试 255 种新值。58,140 次结果与两套 Lean 解析模型逐项一致。RustCrypto 对每个成功结果还重新编码并比较原字节。拒绝原因来自 Lean 模型，Rust 接口只给出成功或失败。通过解析不代表能通过消息验签。

## 接下来读哪三条证明

1. [`Rust.canonical`](../MlDsa/Rust.lean) 说明任何成功解码的输入都能逐字节重建。另一个方向 `Rust.roundtrip` 证明合法字段编码后能恢复。
2. [`Rust.decode_exact`](../MlDsa/Rust.lean) 把模域表示、128 位块和布尔标志组成的模型与有符号整数、小端字节流规格对齐，任意长度的失败输入也包括在内。[全零样例](../tests/Smoke.lean)展示 FIPS 204 算法 27 的格式解析与 RustCrypto 在接口处增加的范数检查之间的差别。
3. [`RustHint.access_bounds`](../MlDsa/HintAudit.lean) 覆盖最大值读取、尾部切片、行切片和二维写入的下标。即使某一行最终因重复而被拒绝，之前访问过的下标也有界。`first_bad_iff` 证明只比较相邻下标就能找出第一个违反严格递增要求的行。

## 从 Rust 源码到 Lean 定义

[提取器](../lift/src/main.rs) 用 `syn` 解析两个锁定 crate 的三份源码，检查循环、切片和赋值目标，将打包运算、掩码、截断、范数判断和[提示区检查](../lift/src/hint.rs)翻译成 [Lean 定义](../MlDsa/Source/Generated.lean)。[块级证明](../MlDsa/Source/Refinement.lean)将这些表达式接入实际运行的模型。[字节缓冲区](../MlDsa/Source/Memory.lean)的低位复制和高位补零也有独立证明。

14 项源码修改测试中，6 项被提取器拒绝，另外 8 项能生成 Lean 代码且会让指定证明失败。例如，行内的 `<` 换成 `≤` 就会改变对重复索引的处理。共用库的 [`#crypto_reject`](../vendor/lean-crypto-tactics/CryptoAutomation/Negative.lean) 只接受预期的证明失败，避免把超时或无关编译错误计作成功。

## 复现

在 Linux x86-64 安装 elan 后即可运行前两条。完整检查还需 rustup 和 Python 3.10 以上版本。首次全量运行会下载并校验固定版本的 ACVP 数据。

```bash
lake build
lake env lean tests/HintDemo.lean
scripts/check.sh --lean
scripts/check.sh
scripts/check.sh --all
```

`--lean` 审计公理依赖，运行内核重放并用 Nanoda 复核 38 个指定定理及其依赖。默认检查增加 60 条样本和单字节枚举。`--all` 覆盖 75 个公钥、75 个扩展私钥、75 个派生 w₁ 向量、360 个签名和 48 个边界用例。测试会输出密钥字段，请仅使用公开样本。

形式化结论覆盖生成的表达式和手写的循环、字段与内存模型。翻译器、Rust 类型对应、编译器和签名安全性均在证明范围之外。详见[信任边界](correspondence.md)。
