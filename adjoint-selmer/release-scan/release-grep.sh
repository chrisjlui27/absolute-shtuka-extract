#!/bin/sh
# Term counts (files containing term) in the three Lean corpora scanned by release-scan.
# Usage: release-grep.sh <alpoge-anon-claude dir> <openai math/lean dir> <mathlib4 dir>
A=$1; O=$2; M=$3
for t in Selmer adjoint Deformation deformationRing CongruenceNumber congruenceNumber modularDegree ModularDegree Petersson Bloch Kato 'R = T' SymmetricSquare 'Sym²' Frey GaloisRep Newform HeckeOperator ContinuousCohomology TateModule; do
  a=$(grep -rl --include='*.lean' -- "$t" $A/projects | wc -l)
  o=$(grep -rl --include='*.lean' -- "$t" $O/OAI | wc -l)
  m=$(grep -rl --include='*.lean' -- "$t" $M/Mathlib | wc -l)
  printf "%-22s release=%-6s openai=%-6s mathlib=%s\n" "$t" $a $o $m
done
