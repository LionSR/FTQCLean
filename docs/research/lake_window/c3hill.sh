#!/bin/bash
# Adversarial hill-climb on 100*chain3 + lateX + Xratio, 200-250 edges.
for v in 3 4 6; do for N in 120 200 250; do
  best=-1; bl=""
  for seed in $(seq 1 12); do for dens in 0.3 0.45; do
    line=$(./nlc3 $v $N $((4*N)) 4000 $seed $dens hc2 | grep '^hill')
    val=$(echo "$line" | sed 's/.*best=\([0-9.]*\).*/\1/')
    if awk "BEGIN{exit !($val > $best)}"; then best=$val; bl="$line"; fi
  done; done
  echo "hill v=$v N=$N best score=$best (score >= 100 means a length-3 chain) :: ${bl:0:400}"
done; done
