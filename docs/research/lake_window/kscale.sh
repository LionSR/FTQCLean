#!/bin/bash
# Hill-climb kappa (Xratio) and report it with the island span at tau (from xev.py), per N.
v=$1
for N in 60 120 200 250; do
  best=0; bs=""
  for seed in $(seq 1 10); do for dens in 0.3 0.45; do
    line=$(./nlc3 $v $N $((4*N)) 6000 $seed $dens hc0 | grep '^hill')
    val=$(echo "$line" | sed 's/.*best=\([0-9.]*\).*/\1/'); set_=$(echo "$line" | sed 's/.*set=//')
    if awk "BEGIN{exit !($val > $best)}"; then best=$val; bs=$set_; fi
  done; done
  echo "v=$v N=$N best kappa=$best; xev: $(python3 xev.py $bs $v | sort -t= -k8 -n | tail -1)"
done
