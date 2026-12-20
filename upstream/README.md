# 原典の固定

2026-12-14 / v0.1。

manifest.jsonは原典のcommitと必要な8ファイルのSHA256を固定する。
`python3 scripts/fetch_source.py` がバイト列を検証し `.cache/upstream/<commit>/` に保存する。
`--offline` は既存cacheの検証だけを行う。

定理1.1の主張と証明経路は本repoのnotes/semantic-contract.mdとBlueprint.leanに整理する。
原典の本文は大量に複製しない。原典のコードに明示的なLICENSEは確認できていないため、
実装を再配布せず、固定版を参照・取得して有限検算する。

SHA256一致は入力同定であり数学の証明ではない。
探索コード・履歴は不要。元のcheckerを通すこととcheckerの健全性のLean証明は別である。
データをLeanへ移す際は丸めや添字順の変更を避け、元の係数・端点・向きとの対応を示す。
