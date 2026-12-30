#!/usr/bin/env bash
# Build and install the pinned Gforth 1.0.2 from source into PREFIX.
#
# Usage: scripts/install-gforth.sh PREFIX      (README.md: .tools/gforth-1.0.2)
#
# Requires curl, a C compiler, make, m4, libtool-bin, libffi-dev, libltdl-dev
# and pkg-config (Ubuntu package names). The download is rejected unless its
# SHA-256 matches: that of the archive on ftp.gnu.org, whose signature was checked on
# 2026-12-29 (docs/development/INSTALLATION_LOG.md). Where gpg is installed the signature
# is checked again, with GNU's keyring in a temporary folder; only its author's key, named
# below, counts. Nothing is deleted: a Gforth in another folder, such as .tools/gforth
# (1.0.0, before 2026-12-29), stays and can still be used with GFORTH=.
# Emacs integration is installed under PREFIX, never into system directories.
set -euo pipefail

prefix=${1:?usage: install-gforth.sh PREFIX}
version=1.0.2
site=https://ftp.gnu.org/gnu
url=$site/gforth/gforth-$version.tar.xz
sha256=4e7573845cdf3af71df6103040ec9e54eddf71adbb744a51e75bc0d644ddbd7e
signer=E50D62D449FD0E193706C2358B820BB767007C30   # Bernd Paysan, the primary key

case $prefix in /*) ;; *) prefix=$PWD/$prefix ;; esac
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT

# Gforth's build prints several thousand lines, among them warnings and "Error" lines of
# optional parts (its manual, an Emacs start file in /etc) that do not matter here. They go
# to a log; this script prints its own steps and, last, a line that says whether it worked.
mkdir -p "$prefix"
log=$prefix/install-gforth.log
: > "$log"
step() { printf 'install-gforth: %s\n' "$1"; }
failed() {
  printf '\ninstall-gforth: FAILED while %s. The last lines of %s:\n' "$1" "$log" >&2
  tail -n 25 "$log" >&2
  exit 1
}
step "downloading Gforth $version"
curl -fsSL --retry 3 -o "$work/gforth.tar.xz" "$url" || failed "downloading $url"
printf '%s  %s\n' "$sha256" "$work/gforth.tar.xz" | sha256sum -c --quiet - || failed "checking the download's SHA-256"
signed_by_author() {
  curl -fsSL --retry 3 -o "$work/sig" "$url.sig" &&
    curl -fsSL --retry 3 -o "$work/keyring.gpg" "$site/gnu-keyring.gpg" && mkdir -m 700 "$work/gpg" &&
    gpg --homedir "$work/gpg" --no-default-keyring --keyring "$work/keyring.gpg" --status-fd 3 \
      --verify "$work/sig" "$work/gforth.tar.xz" 3> "$work/status" 2>> "$log" &&
    grep -q "^\[GNUPG:\] VALIDSIG .* $signer\$" "$work/status"
}
if command -v gpg > /dev/null 2>&1; then
  signed_by_author || failed "checking the download's signature"
  step "the SHA-256 and the author's signature are right"
else
  step "the SHA-256 is right; the signature was not checked (no gpg)"
fi
tar -xJf "$work/gforth.tar.xz" -C "$work"
cd "$work/gforth-$version"
step "configuring (the full output is in $log)"
./configure --prefix="$prefix" --with-lispdir="$prefix/share/emacs/site-lisp" >> "$log" 2>&1 || failed "configuring"
step "building, one to five minutes"
make -j"$(nproc)" >> "$log" 2>&1 || failed "building"
step "installing into $prefix"
make install >> "$log" 2>&1 || failed "installing"
found=$("$prefix/bin/gforth" --version 2>&1) || failed "running the installed gforth"
printf 'install-gforth: OK: %s is installed at %s\n' "$found" "$prefix/bin/gforth"
