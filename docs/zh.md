# 阅读路线

最值得先看的结论是 [Rust.canonical](../MlDsa/Rust.lean)。任意输入只要被模型成功解码，重新编码就会逐字节恢复原串。这个方向能排除同一组字段对应多种可接受字节表示的情况。另一个方向 [Rust.roundtrip](../MlDsa/Rust.lean) 说明每个合法值都能被正确恢复。

## 五分钟复现

在 Linux x86-64 上准备 elan 和 rustup，从仓库根目录运行以下命令。

```bash
scripts/check.sh --lean
scripts/check.sh
scripts/check.sh --all
```

第一条构建证明、审计所有库定理的公理依赖，并用 Nanoda 独立检查核心结论。第二条使用仓库内的公开测试样例和 Python 3.10 以上版本。第三条首次运行会校验并缓存 NIST 固定版本的数据。全量对照包括 75 组密钥、75 个派生 w₁ 向量、360 个签名字节串和 48 个边界用例。

[四类格式](../MlDsa/KeyFormats.lean)使用同一套[实现与规范的对应关系](../MlDsa/Implementation.lean)。[字段运算](../MlDsa/Scalar.lean)还验证了无符号 32 位减法、条件约减和最大值循环。

## 从 Rust 源码到 Lean 定义

[提取工具](../lift/src/main.rs) 用 `syn` 解析两份锁定版本的源码，检查循环和
切片形状，再把累加器写入、掩码、截断、字节复制与范数拒绝条件翻译成
[Lean 定义](../MlDsa/Source/Generated.lean)。[块级证明](../MlDsa/Source/Refinement.lean)
把它们接入实际执行的编解码模型。16 字节缓冲区的低位读写和高位补零
由[单独的证明](../MlDsa/Source/Memory.lean)覆盖。

在构建后执行 `python3 scripts/lift.py --check --proof-tests`，可以看到
六种源码改动的检查结果。三种超出翻译器支持范围，另三种会生成合法的
Lean 代码。共用库的 [`#crypto_reject`](../vendor/lean-crypto-automation/CryptoAutomation/Negative.lean)
要求原定理在预期位置留下未证目标，并排除超时和其他编译错误。例如，把 12 位专用分支改成
13 位后，解包等价性证明就无法通过。

## 三个设计问题

- 为什么往返测试不够？编码和解码可以同时写错位序。这里把简单的小端数学规格与 128 位移位模型分开，再对照 RustCrypto 解出的系数。
- 提示中的零是索引还是填充？累计计数确定每一行的范围，重复计数代表空行。最后一个计数之后的字节必须全为零。[解析证明](../MlDsa/Hint.lean)同时保留行边界和填充长度。[另一套实现](../MlDsa/RustHint.lean)先检查全部分界点和填充，再逐行切片、检查相邻下标并写入 256 个布尔标志。两套解析器对任意输入都给出一致结果。
- 标准与接口哪里有差别？[全零样例](../tests/Smoke.lean)能通过 FIPS 204 算法 27 的格式解析，RustCrypto 在返回签名对象之前还检查响应的无穷范数。

形式化结论覆盖生成的 Lean 表达式和手写的循环、提示与字段模型。翻译器本身属于待审查的边界。实际 Rust 由锁定版本的原始 crate 做互操作对照。项目没有证明 Rust 编译产物、签名有效性、侧信道性质或整个算法的安全性。[源码对应表](correspondence.md)列出了每一层的证据和边界。
