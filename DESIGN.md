---
name: 初等证明搜索器
description: 冷白纸面上的数学证明工作区
colors:
  ink: "#162f39"
  sub: "#526773"
  soft: "#617680"
  line: "#dbe4e7"
  rule: "#e9eeef"
  accent: "#007969"
  deep: "#006557"
  wash: "#e9f6f2"
  paper: "#fff"
  field: "#f4f7f8"
  warning: "#99551b"
  header: "#122e38"
  success-text: "#06624d"
  success-surface: "#dbf2e9"
  warning-surface: "#fff0da"
  busy-text: "#125c8a"
  busy-surface: "#dceff6"
  tree-path: "#078578"
  tree-link: "#36a99c"
  tree-excluded: "#c77020"
  tree-other: "#a4b7c0"
  running: "#a34127"
typography:
  display:
    fontFamily: "\"STIX Two Text\",\"Times New Roman\",serif"
    fontSize: "20px"
    fontWeight: 400
    lineHeight: 1.36
  headline:
    fontFamily: "-apple-system,BlinkMacSystemFont,\"PingFang SC\",\"Microsoft YaHei\",sans-serif"
    fontSize: "21px"
    fontWeight: 600
    lineHeight: 1.5
  title:
    fontFamily: "-apple-system,BlinkMacSystemFont,\"PingFang SC\",\"Microsoft YaHei\",sans-serif"
    fontSize: "15px"
    fontWeight: 600
    lineHeight: 1.55
  body:
    fontFamily: "-apple-system,BlinkMacSystemFont,\"PingFang SC\",\"Microsoft YaHei\",sans-serif"
    fontSize: "14px"
    fontWeight: 400
    lineHeight: 1.55
  label:
    fontFamily: "-apple-system,BlinkMacSystemFont,\"PingFang SC\",\"Microsoft YaHei\",sans-serif"
    fontSize: "12px"
    fontWeight: 400
    lineHeight: 1.55
  formula-input:
    fontFamily: "-apple-system,BlinkMacSystemFont,\"PingFang SC\",\"Microsoft YaHei\",sans-serif"
    fontSize: "16px"
    fontWeight: 400
    lineHeight: 1.6
rounded:
  compact: "4px"
  control: "8px"
  panel: "13px"
  pill: "20px"
spacing:
  xs: "4px"
  sm: "8px"
  md: "16px"
  lg: "24px"
components:
  button-primary:
    backgroundColor: "{colors.accent}"
    textColor: "{colors.paper}"
    rounded: "{rounded.control}"
    height: "38px"
    padding: "0 14px"
  button-primary-hover:
    backgroundColor: "{colors.deep}"
  button-outlined:
    backgroundColor: "{colors.paper}"
    rounded: "{rounded.control}"
    height: "40px"
    padding: "0 15px"
  equation-input:
    rounded: "{rounded.control}"
    height: "65px"
    padding: "10px 12px"
  status-success:
    backgroundColor: "{colors.success-surface}"
    textColor: "{colors.success-text}"
    rounded: "{rounded.pill}"
    padding: "4px 11px"
  workbench:
    backgroundColor: "{colors.paper}"
    rounded: "{rounded.panel}"
---

# Design System: 初等证明搜索器

## 概述

界面重视公式可读性、分支结构和操作反馈，色彩集中用于索引与状态。

以密度适中的表单、清晰的细线和大幅图面支持探索，完整证明则转为留白充足的文章排版。

**界面特征**

- 冷灰工作区与白色内容面交替，深墨色页眉明确导航边界。
- 数学公式使用衬线字，中文阅读和控件使用系统无衬线字，数字对齐。
- 蓝绿色承担主操作和证明索引，琥珀色与青灰色帮助辨认分支结局。

## 颜色

- 主色为索引蓝绿及其深色、浅色变体。用于开始搜索、链接、选项选中、核验状态与证明树。
- 琥珀棕用于警示及排除分支，红棕用于运行时的停止按钮。运行中的状态标签用蓝色。
- 深墨文字、冷灰背景、纸白、青灰辅助文字及细分隔线构成中性色。未选节点和普通分支以青灰呈现。

**核验状态** 已证明用绿色状态标签，反例和未找到证明用不同文字的琥珀色标签，搜索中使用蓝色状态标签。

## 排版

- 默认中文正文使用系统无衬线栈（14px，行高 1.55）。设置栏标题为 15px/600，页眉标题为 18px/600。
- 识别预览和上次提交的命题用衬线数学栈（16px 和 20px），变量斜体、指数上标。节点事实为 19px。
- 题目原文使用 16px 系统字体，统计值、深度和回放位置使用等宽数字。
- 完整证明标题为 21px/600，分节标题为 18px 和 17px，文章正文为 15px、行高 1.9。

## 布局

- 桌面采用 60px 页眉、宽度 clamp(262px, 21vw, 290px) 的白色设置栏及弹性工作区。左侧提供搜索参数，右侧宽编辑区放置题目、符号、搜索按钮和解析预览。
- 工作区内边距为 18px 24px 20px，区块间隔 12px。证明树、回放及节点详情共用白色工作区面板。
- 证明文章最大宽度 840px、居中，内边距 26px 42px 60px。
- 宽度 1100px 与 915px 分别收紧间距与允许标签栏换行，790px 时改为纵向布局。高度 820px 以下调节竖向间距。

## 层次

**浮层阴影** 常驻内容面用细边框和底色区分，菜单与对话框才使用浮层阴影。

图表通过浅色点阵与细边界获得层次。浮层使用柔和双层阴影，对话框有半透明深色遮罩。

## 形状

控件通常使用 8px 圆角，分隔框及小控件约 4–7px，工作区 13px。状态标签使用 20px 圆角，播放按钮及图节点采用圆形。图节点以环、实心点、勾、叉区分状态。

## 控件

- 主按钮高 38px，悬停加深，运行时切换红棕。次按钮为白底细边框，文本链接使用蓝绿。
- 变量范围高 40px。题目输入框随内容增长，桌面最小高度 65px，最高 210px。聚焦使用蓝绿边框和浅色焦点环。规则项为 16px 复选框，开关宽 34px。
- 标签栏使用细线图标与文字，当前项以蓝绿文字和 3px 底线提示。
- 证明树以 18px 浅色点阵为底，蓝绿路径、橙色排除节点和青灰未选节点共存。选中节点带外环。
- 交互状态通常过渡 0.14–0.16s，系统减少动效偏好下禁用过渡和动画。

## 设计建议

### 推荐

- 使用公式与正文的不同字体角色。
- 让核验状态和分支结果同时包含文字或形状与颜色。
- 以可聚焦的控件、细分隔线和有限的状态色组织界面。

### 避免

- 将未知结果或回溯标记成已核验。
- 为常驻工作区增加浮动阴影。
