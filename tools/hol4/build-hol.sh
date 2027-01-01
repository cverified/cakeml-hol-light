#!/bin/sh
# HOL4 at the commit that CakeML v3479 names, one job at a time and
# no process over 4 GB of address space
cd /home/freek/claude/hol-light/cakeml/hol4-build/HOL || exit 1
ulimit -v 4194304
date
[ -x bin/build ] || nice -n 5 poly --script tools/smart-configure.sml < /dev/null || exit 1
nice -n 5 bin/build -j1
echo "build exit $?"
date
