#!/bin/bash
# Hill-climb the number of world-line switches along one chain (score 10*switches + chain events + Xratio).
for v in 3 4 6; do for N in 120 250; do
  best=-1; bl=""
  for seed in $(seq 1 8); do for dens in 0.3 0.45; do
    line=$(./nlc9 $v $N $((4*N)) 5000 $seed $dens hc6 | grep '^hill')
    val=$(echo "$line" | sed 's/.*best=\([0-9.]*\).*/\1/')
    if awk "BEGIN{exit !($val > $best)}"; then best=$val; bl="$line"; fi
  done; done
  echo "v=$v N=$N :: ${bl:0:110}"
done; done
