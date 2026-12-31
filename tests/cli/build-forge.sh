#!/usr/bin/env bash
# build-forge.sh DIR MODULE FILE: puts FILE in the place of MODULE's one part in the folder DIR of a
# `leanforth build`, and that part's length and sum into its record, for tests/cli/build.fs.
set -eu
part=$1/$2.olean record=$1/$2.json
old=$(sha256sum "$part" | cut -c1-64) size=$(stat -c %s "$part")
cp "$3" "$part"
sed -i "s/$old/$(sha256sum "$part" | cut -c1-64)/; s/\"bytes\":$size\\b/\"bytes\":$(stat -c %s "$part")/" "$record"
