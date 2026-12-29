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

## 从 CSV 和 SQLite 拼回公开记录

22 个分片加起来恰好是 **10,356 字节**，拼回的每行内容还正确吗？[采集脚本](../scripts/capture_transfer.py)将上面的三份公开样例拆成分片，写入 CSV 后导入 SQLite，再记录查询返回的分组。偏移保存在 `TEXT` 列中，按文本排序时第 0 行的偏移顺序是 `0, 1024, 1536, 2048, 512`。

| [记录](../examples/transfer) | 行内排序 | 实测结果 |
| --- | --- | --- |
| [ordered](../examples/transfer/ordered.json) | 数值排序，每片至多 512 字节 | 22 片，三份文件都逐字节还原 |
| [alternate](../examples/transfer/alternate.json) | 数值排序，每片至多 997 字节，文件顺序倒转 | 12 片，按新的文件顺序还原 |
| [lexical](../examples/transfer/lexical.json) | 文本排序，每片至多 512 字节 | 22 片，第 0 行第 1 片的偏移应为 512，实际为 1024 |

以下命令可离线复采并核对三份记录。采集环境为 CPython 3.13.2 和 SQLite 3.47.1。[命令行](../scripts/transfer.py)只用 Python 标准库、Lake 和仓库锁定的 Lean 工具链。

```sh
lake build
out=$(mktemp -d)
python3 -S scripts/capture_transfer.py "$out/fresh"
for name in ordered alternate lexical; do
  cmp "examples/transfer/$name.json" "$out/fresh/$name.json"
done
python3 -S scripts/transfer.py "$out/fresh/ordered.json" --write "$out/Transfer.lean"
python3 -S scripts/transfer.py examples/transfer/ordered.json --verify "$out/Transfer.lean"
python3 -S scripts/transfer.py examples/transfer/ordered.json --restore "$out/received.txt"
cat examples/signature44.txt examples/signature65.txt examples/signature87.txt | cmp - "$out/received.txt"
for mode in --write --verify; do
  status=0
  python3 -S scripts/transfer.py examples/transfer/lexical.json "$mode" "$out/Refused.lean" || status=$?
  test "$status" -eq 1
done
```

[Lean 证明了检查通过与传输无损等价](../MlDsa/Transfer.lean)。`Transfer.sound` 保证原标签和所有字节按序恢复，并要求标签唯一、分片非空、偏移连续。`Transfer.slice` 给出任意分片在原始行中的位置和对应字节。`Transfer.byte_at` 进一步证明每个原始字节恰好落入一个分片，并能在相应的局部位置读回该字节。检查器同时比较小端整数和字节数，末尾丢失一个零也能发现。文本排序的拒绝证书还证明拼接后的字节确实不同。[独立反例](../tests/TransferEdit.lean.in)只改第一组的用例号，所有计数和字节都相同，仍可证明标签对应关系不成立。

* **输入**为 UTF-8 JSON 对象，只含格式标记 `format`（值为 `public-transfer-v1`）、源记录数组 `source` 和按接收顺序排列的分片组数组 `stream`。源记录有级别 `level`（44、65 或 87）、正整数用例号 `testId` 和成对十六进制字符 `hex`。分片另有从零起算的字节偏移 `offset`。整数限九位十进制非负数，JSON 最多 128 KiB，两侧各至多 16 行、16 KiB 解码数据，总计至多 128 片。
* **输出**中退出 0 表示通过，1 表示有证明的传输错误，2 表示输入格式、读写、工具或证书匹配错误。`--write` 和 `--verify` 对同一记录给出相同的 JSON 和退出码，拒绝证书亦然。`--restore` 只在通过后用接收的分片写出大写十六进制记录。输出路径须为新文件。
* **信任边界**包括采集、JSON 与十六进制转换、证明生成和文本写出。证书绑定完整输入的 SHA-256，包含类型化数据。验证先逐字节比对证书，只用 `lean --trust=0` 运行重新生成的代码。此路径仅核对公开字节和标签，不验证签名语法、出处、真实性或 SQLite 实现。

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
scripts/check.sh --transfer
scripts/check.sh --lean
scripts/check.sh
scripts/check.sh --all
```

`--transfer` 离线复采 SQLite 记录，检查命令行并用 Nanoda 复核 6 个传输定理及其依赖。`--lean` 还会审计公理依赖、运行内核重放并用 Nanoda 复核原有的 38 个指定定理及其依赖。默认检查增加 60 条样本和单字节枚举。`--all` 覆盖 75 个公钥、75 个扩展私钥、75 个派生 w₁ 向量、360 个签名和 48 个边界用例。测试会输出密钥字段，请仅使用公开样本。

形式化结论覆盖生成的表达式和手写的循环、字段与内存模型。翻译器、Rust 类型对应、编译器和签名安全性均在证明范围之外。详见[信任边界](correspondence.md)。
