# FTQCLean

量子纠错与容错量子计算的 Lean 4 库。目前在设计阶段：仓库里只有设计文档，还没有 Lean 代码。

| 文件 | 内容 |
|---|---|
| [`docs/architecture.md`](docs/architecture.md) | 库是什么：定位、不变量、分层与导入规则、腰部声明、信任等级 |
| [`docs/definitions.md`](docs/definitions.md) | 全部规范定义（未编译的 Lean 草图） |
| [`docs/roadmap.md`](docs/roadmap.md) | 定理目标、构建顺序、规模、未核实事项 |
| [`docs/references.md`](docs/references.md) | 主文献（钉到确切的 arXiv 版本）、约定、声明到来源的对照 |

## Paper-gap protocol

形式化与所引来源不一致的地方（多出的假设、印错的常数或符号、只证了特例、被反例否定的印出陈述、换了证明路线），各写一份数学注记，放在 [`docs/paper-gaps/`](docs/paper-gaps/)。规则见 [`docs/paper-gaps/README.md`](docs/paper-gaps/README.md) 与 [`docs/paper-gaps/policy.tex`](docs/paper-gaps/policy.tex)，范本是 [`docs/paper-gaps/template.tex`](docs/paper-gaps/template.tex)。注记命名为 `<key>_<topic>.tex`，来源键登记在 [`texra-blueprint.toml`](texra-blueprint.toml) 的 `[paper_gaps.sources]`；每份注记在 `\maketitle` 下一行带 `\gapnote{kind}{status}`。检查：`texra-blueprint paper-gaps check`（工具 [texra-blueprint](https://github.com/LionSR/texra-blueprint) v0.3.8）。旧名注记改名用 [`tools/rename_gap_notes.py`](tools/rename_gap_notes.py)（先 `--dry-run`）。

## Site

项目网站 <https://sirui-lu.com/FTQCLean/>：主页源文件在 [`home_page/`](home_page/)（Jekyll），注记的 PDF 与索引由 `texra-blueprint paper-gaps build` 和 `paper-gaps site` 生成。工作流 [`.github/workflows/site.yml`](.github/workflows/site.yml) 构建主页和注记并上传 `site-home` 组件，[`.github/workflows/deploy-pages.yml`](.github/workflows/deploy-pages.yml) 用 [`scripts/fetch-latest-artifact.sh`](scripts/fetch-latest-artifact.sh) 取回组件、用 [`scripts/assemble-pages-site.sh`](scripts/assemble-pages-site.sh) 拼装后发布到 GitHub Pages；蓝图和 API 文档是预留的可选组件。这些工作流不构建 Lean。
