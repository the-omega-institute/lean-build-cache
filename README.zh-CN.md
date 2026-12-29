# lean-build-cache

[English](README.md) · [路线图](https://github.com/the-omega-institute/lean-build-cache/issues/1)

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
