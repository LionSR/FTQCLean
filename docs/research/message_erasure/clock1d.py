# Algorithm 1 of arXiv:2609.11457 (Selub, Bhardwaj, Lake), message dynamics with no defects.
# Synchronized clocks: every finite message set is erased within about 2W steps (q = 3).
# A clock phase gradient c(x, t) = (t - x) mod q (not reachable in the paper's model) makes a
# message run translate forever.
import random
def step(m, c, q):
    n = len(m); m2 = [0]*n
    for x in range(n):
        left = m[x-1] if x > 0 else 0
        if m[x] == 0 and c[x] == 0 and left == 1: m2[x] = 1
        elif m[x] == 1: m2[x] = left
    return m2, [(ci + 1) % q for ci in c]
def life(m, c, q, T=2000):
    for t in range(T):
        if not any(m): return t
        m, c = step(m, c, q)
    return None
if __name__ == '__main__':
    q = 3; n = 400; worst = 0; rng = random.Random(1)
    for _ in range(3000):
        W = rng.randint(1, 30); m = [0]*n; s = 50
        for x in range(s, s+W): m[x] = rng.random() < 0.6
        m[s] = 1
        worst = max(worst, life(m, [rng.randrange(q)]*n, q)/W)
    print('synchronized clocks: max lifetime/W =', round(worst, 2))
    m = [0]*n
    for x in range(50, 60): m[x] = 1
    print('phase-gradient clocks, run of 10 ones: lifetime =', life(m, [(-x) % q for x in range(n)], q, T=300))
