#!/bin/sh
# Draws architecture.svg from architecture.tex (needs pdflatex and pdftocairo).
set -e
cd "$(dirname "$0")"
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
pdflatex -interaction=nonstopmode -halt-on-error -output-directory "$tmp" architecture.tex >"$tmp/out" || { tail -20 "$tmp/out"; exit 1; }
pdftocairo -svg "$tmp/architecture.pdf" architecture.svg
# a white page, so that it can be read in GitHub's dark mode
sed -i '0,/<svg [^>]*>/s//&\n<rect width="100%" height="100%" fill="white"\/>/' architecture.svg
[ -z "$1" ] || pdftocairo -png -singlefile -r 130 "$tmp/architecture.pdf" "$1"
