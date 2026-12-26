from capped import lock, search
import sys
for v in [3, 6]:
    for rule in ['sat', 'reset']:
        row = []
        for mmax in [16, 32, 64, 128]:
            lk = max(lock(v, mmax, rule, N) or 999 for N in [mmax // 4, mmax // 2, mmax])
            row.append((mmax, lk))
        print(f"v={v} {rule}: (m_max, lock clears by) {row}", flush=True)
