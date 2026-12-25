from capped import search, lock
for rule in ['sat', 'reset']:
    for W in [3, 4, 6]:
        print(f"v=3 m_max=24 {rule} W={W}: random+hill-climb max clearing time",
              search(3, 24, rule, W, 6, 1)[0],
              "| clipped lock", max(lock(3, 24, rule, N) for N in [6, 12, 24]), flush=True)
