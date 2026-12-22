#!/usr/bin/env bash
# Build the anonymised supplement archive from a commit, then scan the archive
# for text that identifies the authors.
#
#   ./scripts/make-anon-archive.sh [COMMIT] [OUTPUT_DIR]
#
# COMMIT defaults to HEAD, OUTPUT_DIR to a new directory under $TMPDIR. Files
# come from the commit and from the submodule commits it pins, never from the
# working tree. The script does not rewrite sources: a person fixes each hit.
#
# Exit status: 0 no hits, 1 hits found (the archive is still written), 2 error.
set -euo pipefail
trap 'exit 2' ERR

repo=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)
commit=$(git -C "$repo" rev-parse --verify "${1:-HEAD}^{commit}")
out=${2:-$(mktemp -d "${TMPDIR:-/tmp}/utp-anon-archive.XXXXXX")}
mkdir -p "$out"
out=$(cd -- "$out" && pwd)

name=supplement
work=$(mktemp -d "${TMPDIR:-/tmp}/utp-anon-work.XXXXXX")
trap 'rm -rf -- "$work"' EXIT
tree="$work/$name"
mkdir "$tree"

# --- Export ---------------------------------------------------------------

# An explicit list, so new top-level files stay out until someone adds them.
git -C "$repo" archive "$commit" -- \
  ROOT angelic-designs reactive-angelic-designs angelic-processes \
  deps/ROOT deps/ROOTS isabelle-profile \
  scripts/fullbuild.sh scripts/paperbuild.sh | tar -xf - -C "$tree"

git -C "$repo" ls-tree "$commit" deps/ | awk '$2 == "commit" {print $3, $4}' > "$work/submodules"
while read -r sha path; do
  # Without its own .git, `git -C` would silently use the parent repository.
  if [[ ! -e "$repo/$path/.git" ]] || ! git -C "$repo/$path" cat-file -e "$sha^{commit}"; then
    printf 'Submodule %s lacks commit %s; run git submodule update --init.\n' "$path" "$sha" >&2
    exit 2
  fi
  mkdir -p "$tree/$path"
  git -C "$repo/$path" archive "$sha" | tar -xf - -C "$tree/$path"
done < "$work/submodules"

find "$tree" \( -name .git -o -name .github -o -name .gitignore -o -name .gitmodules \
  -o -name .gitattributes \) -prune -exec rm -rf -- {} +

cat > "$tree/README.md" <<'EOF'
# Supplementary material

Isabelle/UTP theories for the submission. The sessions build on each other:

| Directory | Session | Contents |
| --- | --- | --- |
| `angelic-designs/` | `UTP-Angelic-Designs` | Angelic designs (AD) and their parallel operator |
| `reactive-angelic-designs/` | `UTP-Reactive-Angelic-Designs` | Reactive angelic designs (RAD) and their parallel operator |
| `angelic-processes/` | `UTP-Angelic-CSP` | Angelic processes (AP) and their parallel operator |
| `deps/` | see `deps/ROOT` and `deps/ROOTS` | The Isabelle/UTP libraries, at the versions used |

`angelic-processes/utp_ap.thy` is the entry point.

## Isabelle version

The theories need Isabelle2026 (revision `096842708b28`) with the upstream
kernel fixes of commit `7a258483fd3b501a7c365487dc0e06b7078af01f`. An unpatched
Isabelle2026 is not sufficient. In a separate copy of Isabelle2026:

1. Apply the changes of that commit to `src/Pure/thm.ML`, `src/Pure/unify.ML`
   and `src/ZF/UNITY/Follows.thy`.
2. Move the distributed `heaps` directory aside, so that Pure and HOL are
   rebuilt from the patched sources.

## Build

From this directory, with `ISABELLE` set to the patched `bin/isabelle`:

```bash
export PROJECT_DIR="$PWD"
export ISABELLE=/path/to/patched/Isabelle2026/bin/isabelle
export UTP_PROFILE=utp-supplement
mkdir -p "$HOME/.isabelle/$UTP_PROFILE/etc"
cp isabelle-profile/ROOTS "$HOME/.isabelle/$UTP_PROFILE/ROOTS"
cp isabelle-profile/settings "$HOME/.isabelle/$UTP_PROFILE/etc/settings"
./scripts/fullbuild.sh -v -o quick_and_dirty=false
```

The first build also builds Pure and HOL. `scripts/paperbuild.sh` builds the
theories without the parallel operators.
EOF

# --- Pack -----------------------------------------------------------------

# Fixed owner, mode and time: tar headers otherwise record the local user.
archive="$out/$name.tar.gz"
python3 - "$tree" "$archive" <<'PY'
import gzip, os, sys, tarfile

tree, archive = sys.argv[1:]
base = os.path.dirname(tree)

def clean(info):
    info.uid = info.gid = 0
    info.uname = info.gname = ""
    info.mtime = 0
    info.mode = 0o755 if info.isdir() or info.mode & 0o100 else 0o644
    return info

paths = [tree]
for root, dirs, files in os.walk(tree):
    paths += [os.path.join(root, entry) for entry in dirs + files]
with open(archive, "wb") as raw, \
     gzip.GzipFile(filename="", mode="wb", fileobj=raw, mtime=0) as packed, \
     tarfile.open(fileobj=packed, mode="w", format=tarfile.GNU_FORMAT) as tar:
    for path in sorted(paths):
        tar.add(path, os.path.relpath(path, base), recursive=False, filter=clean)
PY

# --- Scan -----------------------------------------------------------------

# Author names come from git, so that this script names nobody. Names of the
# main repository's authors are also searched word by word.
{
  git -C "$repo" log --format=%an "$commit"
  git -C "$repo" log --format=%an "$commit" | tr ' ' '\n'
  id -un
} | awk 'length($0) >= 3' | sort -u > "$work/authors"
while read -r sha path; do
  git -C "$repo/$path" log --format=%an "$sha"
done < "$work/submodules" | awk 'length($0) >= 3' | sort -u | grep -Fvx -f "$work/authors" \
  > "$work/contributors" || true
{
  git -C "$repo" config --blob "$commit:.gitmodules" --get-regexp '\.url$' | awk '{print $2}'
  git -C "$repo" config --get-regexp '^remote\..*\.url$' | awk '{print $2}'
} | sed -nE 's#.*github\.com[:/]([^/]+)/.*#\1#p' | sort -u > "$work/owners"

cd "$tree"
report="$out/scan.txt"
: > "$report"
total=0

# scan TITLE GREP_OPTION...: report matches in file contents and in file paths.
scan() {
  local title=$1 count
  shift
  {
    grep -rnI "$@" . || true
    find . | grep -n "$@" | sed 's/^[0-9]*:/path: /' || true
  } | cut -c1-200 > "$work/hits"
  count=$(wc -l < "$work/hits" | tr -d ' ')
  total=$((total + count))
  { printf '== %s: %s\n' "$title" "$count"; cat "$work/hits"; printf '\n'; } >> "$report"
}

scan 'Author names' -iwF -f "$work/authors"
scan 'GitHub user names' -iwF -f "$work/owners"
if [[ -s "$work/contributors" ]]; then
  scan 'Library contributor names' -iwF -f "$work/contributors"
fi
scan 'Email addresses' -E '[A-Za-z0-9._%+-]+@[A-Za-z0-9-]+(\.[A-Za-z0-9-]+)*\.[A-Za-z]{2,}'
scan 'Repository URLs' -iE '(github|gitlab|bitbucket)\.(com|io|org)'
scan 'Absolute local paths' -E '/(Users|home)/[A-Za-z]|/private/(tmp|var)/'

# grep -I skips binary files, so a person has to open them.
find . -type f -size +0c -print | sort | while IFS= read -r file; do
  grep -qI '' "$file" || printf '%s\n' "$file"
done > "$work/hits"
count=$(wc -l < "$work/hits" | tr -d ' ')
total=$((total + count))
{ printf '== Binary files to check by hand: %s\n' "$count"; cat "$work/hits"; } >> "$report"

cat "$report"
printf '\nCommit:  %s\nArchive: %s\nReport:  %s\n' "$commit" "$archive" "$report"
if [[ $total -gt 0 ]]; then
  printf 'Found %s hits. Fix them in the sources before submitting the archive.\n' "$total" >&2
  exit 1
fi
printf 'No hits.\n'
