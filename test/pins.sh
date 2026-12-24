#!/bin/sh
# The submodules are checked out at the commits pinned here, and agda-nn
# was checked against the agda-reals pinned here (`make pins`).
cd "$(dirname "$0")/.." || exit 1
fail=0
# A git hook sets these for this repository; they would mislead git in a
# submodule.
sub() { d=$1; shift; env -u GIT_DIR -u GIT_INDEX_FILE -u GIT_WORK_TREE -u GIT_PREFIX git -C "$d" "$@"; }

for d in lib/agda-reals lib/agda-nn; do
  if [ ! -e "$d/.git" ]; then
    echo "FAIL: $d is not checked out: git submodule update --init"; exit 1
  fi
  pin=$(git rev-parse ":$d") || exit 1
  head=$(sub "$d" rev-parse HEAD) || exit 1
  if [ "$pin" != "$head" ]; then
    echo "FAIL: $d is at $head, but the pin is $pin"; fail=1
  fi
done

ours=$(git rev-parse :lib/agda-reals)
theirs=$(sub lib/agda-nn rev-parse HEAD:lib/agda-reals) || exit 1
if [ "$ours" != "$theirs" ]; then
  echo "FAIL: agda-reals is pinned at $ours here, but agda-nn was checked against $theirs"; fail=1
fi
[ $fail = 0 ] && echo "ok: the submodules are at their pins, with one agda-reals (${ours%"${ours#???????}"})"
exit $fail
