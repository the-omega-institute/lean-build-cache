# lean-build-cache

[English](README.md) · [路线图](https://github.com/the-omega-institute/lean-build-cache/issues/1)

## 编译缓存发布候选

[原包移植](compiler-cache/) 正在做 [宿主联验](https://github.com/the-omega-institute/lean-build-cache/issues/19)。
登记的严格 Verus 检查覆盖 Rust 发布与协调器的判断路径。操作系统、Git、GitHub 和 Lean/Lake 的 I/O
仍通过指定边界提供观察结果。把库的固定提交检出到 Lean 工作区之外。
由受信工作流在**构建时**把 `LEAN_CACHE_REPOSITORY` 固定为目标组织和仓名，
把 `LEAN_CACHE_BRANCH` 固定为受保护分支名。两者都不设时保留上游原配置，
只设一个会编译失败。运行时传入的同名变量无法改写这些值。

安装公开发行的双工具时，见[编译工具安装说明](compiler-cache/TOOLS.md)。

在已设置这两项的 Linux runner 上，从库根执行以下命令，将两个程序放在同一目录。

```sh
cd compiler-cache
cargo build --release --locked --target-dir "$RUNNER_TEMP/target" \
  --bin trureturing-compiler-publication --bin compiler-release-coordinator
PUBLISHER="$RUNNER_TEMP/target/release/trureturing-compiler-publication"
```

在已准备好的 Lake 根目录运行 `"$PUBLISHER" compiler-source-graph` 或
`"$PUBLISHER" compiler-source-keys`，默认读取声明的全部目标。可以追加多个模块名，
逐个参数传入。两者把 JSON 写到标准输出，使用前先检查退出码。

不依赖 Mathlib 的编译工作区使用普通 `lakefile.toml`，并在 `lake-manifest.json`
中明确列出 `packages` 数组。没有依赖声明且数组为空时沿用 `no-packages` 分区。
只有直接 Git 依赖时，每条声明都要按包名、Git 地址、作用域和请求的版本对应一条锁记录，
且每条记录都要有解析后的完整提交。此路径不接受传递依赖、包子目录、本地路径依赖或
可执行 Lake 配置。宿主仍要核对实际检出的依赖。编译器沿用完整锁摘要作为分区，
按包名排序锁记录，保留声明顺序。摘要变化会使该工作区所有模块的键失效。
含 Mathlib 的工作区沿用原有修订与发布命名规则。

同一仓库从多个 Lake 工作区发布时，为各个命名工作区选用固定的
`LEAN_COMPILER_WORKSPACE`。使用 1 至 48 个 ASCII 小写字母、数字或下划线。
从准备好的工作区运行各项操作，并在规划、编译、暂存、验收和晋升时传入同一个名称。
根工作区不设置变量，继续使用 `lean-modules-<source>`。命名工作区使用
`lean-modules-<source>-workspace-<name>`。要求传入标签时使用完整地址。
上传 pin 时，命名工作区使用 `generation-pin-<run-id>-workspace-<name>`，
根工作区使用 `generation-pin-<run-id>`。

宿主负责凭据、并发、检出固定源码、准备依赖和验证父任务仍然有效。
受保护工作流使用真实 Actions 环境和 `INPUT_KIND=compiler`，通过发布程序调用下列操作。

| 操作 | 交接内容 |
| --- | --- |
| `pin-compiler` | 读取步骤输出中的源码提交或跳过状态，保留固定源码的制品供重试使用。 |
| `module-plan` | 设置 `LEAN_MODULE_ACTIONS_CACHE=1`，先重放固定源码对应的计划。仅缺少 Release、缺少计划资产或遇到零字节 `starter` 时允许冷规划。此步可能写目录缓存和 Release 资产，替换 `$RUNNER_TEMP/module-plan.json` 前会再核对检出源码。 |
| `compiler-coordinate-prepare` | 读取计划和现有回执，保留临时目录下的 `compiler-resume/module-plan.json` 和 `compiler-resume/pending.json`。 |
| `compiler-coordinate` | 调用同目录协调器，派发未完成工作并核对结果。 |
| `compiler-coordinate-local` | 在受保护的父任务中一次执行一个就绪批次。验收通过后才选择下一批。 |
| `compiler-assigned` | 已核准的子任务按计划和分配执行，向父任务交回 `compiler-result/result.json`。 |
| `module-stage` | 受保护的父任务读取 `$RUNNER_TEMP/module-plan.json`，仅在暂存成功后把同目录的 `module-index.json.partial` 改名为 `module-index.json`。 |
| `module-shard-recovery restore compiler STAGED TAG targets-file FILE` | 在干净的检出中恢复。暂存索引用 `true`，正式索引用 `false`。缺少索引退出 3，恢复不全退出 1。 |
| `module-promote` | 提供 `INPUT_VERSION` 和独立验证得到的 `LEAN_COMPILER_VERIFIED_INDEX_SHA256`（64 位小写十六进制）。发布程序核对索引与分片，读回正式索引后确认验收标签。 |

小包可在同一准备步骤后改用 `compiler-coordinate-local`。发布器和协调器都须支持该命令，
v0.3.14 尚不支持。父任务要准备和子任务相同的固定源码、Lean 工具链、Actions 缓存运行环境和分片上传工具。
单机执行沿用原计划和批大小，一次只占一个执行槽，不派发子工作流。库存齐全时不启动编译任务。
执行或回执验收失败时，查看 `$RUNNER_TEMP/compiler-local-batches-<pid>/<批号>/`，重试前刷新库存。
只有结果文件还不能确认批次通过。暂存、独立验证和晋升步骤保持不变。

Release 中的 `compiler-plan-v2.json` 最多为 1 GiB（1,073,741,824 字节）。
本地 `module-plan.json` 末尾可额外附加一个换行符（LF）。
v1 计划、索引、布局、目录和分片清单仍受原有的 128 MiB 限制。
发布超过 128 MiB 的计划前须先升级所有读取端，旧版会拒绝这类计划。
长度或摘要出错时，重放失败，不会转为冷规划。

`LEAN_COMPILER_WORKERS` 影响新计划和物理分片分组，重放时沿用已保存的分组。
`COMPILER_MAX_ACTIVE` 单独限制同时派发的任务数。按[固定版本说明](SOURCES.md#compiler-publication-package)
准备外部工具。首次暂存可能没有摘要输出。精确恢复会跳过空目标文件。图校验通过后，显式请求的根若不在图中，
会在选择分片前报 `unknown Lean module: NAME` 并退出 1。统计包括请求的根及其传递依赖。
晋升前须复查暂存资产，在禁止补编的条件下用 Lake 核对全部预期目标，再采信独立验证的索引摘要。
只完成计划或派发仍不能确认正式索引已发布。

### 调整资源参数后读取旧索引

使用包含 [#99](https://github.com/the-omega-institute/lean-build-cache/pull/99)
的读者，按原正式索引恢复入口传入 `false` 和旧标签。仅当 Git 根工作区未命名、跨源码提交且当前键未覆盖请求时，
才尝试从本地 Git 历史读取旧 `lakefile.toml` 和锁，用当前源码和依赖图重算旧键。
所求模块及其全部传递依赖都匹配后，才按原分片检查安装到本地。
已发布的索引和键照旧。使用[与索引匹配的构建时键格式](compiler-cache/TOOLS.md#install-the-compiler-publication-tools)，
历史索引需要包版本时用 `include-package-version`。

解码后的锁和其他 TOML 设置必须相同。包级和每个 `[[lean_lib]]` 的 `weakLeanArgs`
须省略或只含一个资源参数 `-jN` 或 `--tstack=N`，数字为 1 至 9 位十进制且无前导零。
只允许在一处增删该字段，或原位置换同类参数的数值。
Git 输入必须可见，锁的 `packagesDir` 须为 `.lake/packages`，且无依赖覆盖。空锁须无依赖声明，非空锁须有相符的 Git 检出。
此回退适用于正式索引和普通 TOML 根工作区，暂存索引、命名工作区和可执行 Lake 配置不在此范围。

Lake [把弱参数传给 Lean，但不计入模块 trace 的输入哈希](https://github.com/leanprover/lean4/blob/eb6cafb7290e8bd5f2937522d8d804f58f02bafc/src/lake/Lake/Config/LeanConfig.lean#L172-L180)。
将弱参数用于资源限制。如果编译读取某个参数值来决定输出，应把该值声明为参与计键的构建输入。

[断网回放](https://github.com/the-omega-institute/lean-build-cache/pull/99)中，有两个 Git 依赖的小包仅增加包级
`-j4`，便从同一旧索引恢复了三个模块的 21 件原文件。Git、Lean 文件头探测和传输使用替身，
恢复结果由实际 Lake 4.35.0 禁补编验收。

## 本地检查

在已解析依赖、可以信任的 Lake 工作区运行 `lean-build-cache Probe.Basic`。
它用 `lake build --no-cache --no-build Probe.Basic` 检查单个目标，关闭标准输入，
超时为 300 秒。禁用构建缓存下载和补编。Lake 仍可执行项目配置并写入诊断记录，
因此不能据此断言已经断网或来源可信。

目标用点分隔，每段非空，允许 ASCII 字母、数字、下划线和单引号。
标准输出依次为状态、制表符和目标，非法输入会转义。Lake 诊断送到标准错误。

| 状态 | 退出码 | 含义 |
| --- | --- | --- |
| ready | 0 | Lake 确认该目标无需补编 |
| missing | 3 | 目标或依赖缺失或过期，需要重建 |
| invalid | 2 | 输入不合法，未调用 Lake |
| timeout | 124 | 等待 Lake 超时 |
| failed | 1 | I/O 错误、其他 Lake 错误或进程中断 |

Rust 调用方可用 `lean_build_cache::probe("Probe.Basic", &mut lean_build_cache::LocalLake)`。
[外部调用样例](tests/probe.rs) 用替身核对原始观测和结果。

安装 mise 后运行 `mise trust`、`mise run harness-setup`。
从 main 创建登记工作树，提交候选后执行 `mise run harness-check`。
检查回执见 `.chrono-harness/state/report.json` 的 `tests.executed`，
可执行文件位于 `.chrono-harness/state/cache-target/debug/`。
严格证明覆盖名称校验、命令构造、分派和结果判定。
操作系统调用、参数解码、输出及 Lake 答案属于外部边界。
[工具和维护说明](.chrono-harness/USAGE.md) · [文件登记](.chrono-harness/FILEMAP.json)
