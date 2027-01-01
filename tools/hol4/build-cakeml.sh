#!/bin/sh
# build-cakeml.sh <directory>/<theory> ... : build theories of the
# CakeML clone in hol4-build/cakeml, and what they need, with every
# tactic proof faked (Holmake --fast), two jobs at a time and no
# process over 4 GB of address space.  A target that fails is said
# and the next one is tried.
C=/home/freek/claude/hol-light/cakeml/hol4-build
ulimit -v 4194304
for t in "$@"; do
  cd $C/cakeml/${t%/*} || { echo "FAILED $t"; continue; }
  echo "== $t $(date +%T)"
  nice -n 5 $C/HOL/bin/Holmake --fast -j2 ${t##*/}Theory ||
    echo "FAILED $t"
done
echo "== done $(date +%T)"
