#!/bin/bash
# Exhaustive C3 test (lateX = late X-events, chain3 = late X-events with a late Lemma R partner).
for N in 22 24 26; do for v in 3 4 6; do echo "exhaustive v=$v N=$N: $(./nl $v $N $((5*N)) | grep -o 'lateX=[0-9]* chain3=[0-9]* ex3=[-0-9]*')"; done; done
