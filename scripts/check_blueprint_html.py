#!/usr/bin/env python3
"""Check rendered chapters and manifest targets after the Verso build.

The pinned Verso renderer can map different Japanese titles to the same filename.
Compilation and `vbp check` do not detect the resulting overwritten chapters.
"""

import argparse
from html.parser import HTMLParser
import json
from pathlib import Path
import re
from urllib.parse import unquote, urlsplit


class Page(HTMLParser):
    def __init__(self, text: str):
        super().__init__()
        self.ids: set[str] = set()
        self.headings: list[str] = []
        self.heading_tag: str | None = None
        self.heading_text = ""
        self.feed(text)

    def handle_starttag(self, tag, attrs):
        self.ids.update(value for key, value in attrs if key == "id")
        if tag in {"h1", "h2", "h3", "h4", "h5", "h6"}:
            self.heading_tag = tag
            self.heading_text = ""

    def handle_data(self, data):
        if self.heading_tag:
            self.heading_text += data

    def handle_endtag(self, tag):
        if tag == self.heading_tag:
            self.headings.append(" ".join(self.heading_text.split()))
            self.heading_tag = None


def main():
    root = Path(__file__).resolve().parents[1]
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--site", type=Path, default=root / "_out/site/html-multi")
    args = parser.parse_args()
    source = (root / "Blueprint.lean").read_text()
    headings = re.findall(r"^# (.+)$", source, re.MULTILINE)
    sections = re.findall(r'^# ([^\n]+)\n%%%\n(.*?)\n%%%', source, re.MULTILINE | re.DOTALL)
    if len(sections) != len(headings):
        raise SystemExit("Every top-level chapter needs explicit metadata.")
    files: set[str] = set()
    tags: set[str] = set()
    pages: dict[str, Page] = {}
    for title, metadata in sections:
        filename = re.search(r'^file := "([a-z0-9-]+)"$', metadata, re.MULTILINE)
        tag = re.search(r'^tag := "([a-z0-9-]+)"$', metadata, re.MULTILINE)
        if filename is None or tag is None:
            raise SystemExit(f"Missing ASCII file/tag metadata: {title}")
        name = filename[1]
        if name in files or tag[1] in tags:
            raise SystemExit(f"Duplicate chapter file/tag: {title}")
        files.add(name)
        tags.add(tag[1])
        path = f"{name}/index.html"
        pages[path] = Page((args.site / path).read_text())
        if not any(title in actual for actual in pages[path].headings):
            raise SystemExit(f"Rendered chapter missing or overwritten: {title}")
    manifest = json.loads((args.site / "-verso-data/blueprint-manifest.json").read_text())
    checked = 0
    for entry in manifest["previews"]:
        if not entry.get("href"):
            continue
        target = urlsplit(entry["href"])
        if target.scheme or target.netloc:
            continue
        path = unquote(target.path).lstrip("/")
        if not path or path.endswith("/"):
            path += "index.html"
        if path not in pages:
            pages[path] = Page((args.site / path).read_text())
        if target.fragment and unquote(target.fragment) not in pages[path].ids:
            raise SystemExit(f"Missing rendered anchor for {entry['key']}: {entry['href']}")
        checked += 1
    print(f"PASS: {len(sections)} rendered chapters and {checked} manifest targets.")


if __name__ == "__main__":
    main()
