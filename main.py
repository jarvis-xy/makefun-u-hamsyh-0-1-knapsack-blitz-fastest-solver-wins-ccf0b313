import posix as P

def _mitm(it, W, ub, lb):
  od = sorted(it); h = len(od) >> 1; S = ub.bit_length(); vm = (1 << S) - 1; wm = ~vm
  def gen(s):
    a = [0]
    for w, v in s:
      t = W - w + 1 << S; d = w << S | v
      a += [x + d for x in a if x < t]; a.sort()
    return a
  L = gen(od[:h]); R = gen(od[h:]); WS = W + 1 << S; L.append(WS << 1)
  i = lv = 0; li = L[0]
  for rx in reversed(R):
    lim = WS - (rx & wm)
    while li < lim:
      if (v := li & vm) > lv: lv = v
      i += 1; li = L[i]
    if (c := (rx & vm) + lv) > lb: lb = c
  return lb

def solve(ws, vs, W):
  if not W: return 0
  n = len(ws)
  if n <= W and sum(ws) <= W: return sum(vs)
  if W <= 512 and n > W + W:
    bk = [[] for _ in range(W + 1)]; ba = [b.append for b in bk]
    for w, v in zip(ws, vs):
      if w <= W and v: ba[w](v)
    it = [(w, v) for w, b in enumerate(bk) if b for v in sorted(b, reverse=True)[:W // w]]
  else:
    it = [(w, v) for w, v in zip(ws, vs) if w <= W and v]
  sw = sv = 0
  for w, v in it: sw += w; sv += v
  if sw <= W: return sv
  fv = lb = 0; ub = sv
  if len(it) > 12:
    it.sort(key=lambda t: t[1] / t[0], reverse=True)
    cw = cv = bi = 0
    for w, v in it:
      if cw + w <= W: cw += w; cv += v; bi += 1
      else: break
    wb, vb = it[bi]; lb = vb
    for dw, dv in it[max(0, bi - 2):bi] + [(0, 0)]:
      r = W - cw + dw; a = cv - dv
      for w, v in it[bi:]:
        if w <= r: r -= w; a += v
      if a > lb: lb = a
    us = W * vb + sum(d for w, v in it if (d := v * wb - w * vb) > 0) if W > 1 << 20 else cv * wb + (W - cw) * vb
    gap = us - (lb + 1) * wb
    if gap < 0: return lb
    fw = 0; c = []
    for w, v in it:
      if (d := v * wb - w * vb) > gap: fw += w; fv += v
      elif d >= -gap: c.append((w, v))
    if fw > W: return lb
    W -= fw; it = [t for t in c if t[0] <= W]
    ub = us // wb - fv; sw = sv = 0
    for w, v in it: sw += w; sv += v
    if sw <= W: return max(lb, fv + sv)
  n = len(it); m = min(W, sv)
  if n * m > 2000000 or (n <= 24 and m > 2048): r = _mitm(it, W, min(ub, sv), max(0, lb - fv))
  elif W <= sv:
    B = sv.bit_length() + 1; mk = (1 << B) - 1; o = ((1 << B * (W + 1)) - 1) // mk; H = o << B - 1; d = 0
    for w, v in it:
      if g := (x := (((d + v * o) >> w * B) | H) - d) & H: d += x & g - (g >> B - 1)
    r = d & mk
  else:
    d = [0]
    for w, v in it:
      o = len(d); d += [W + 1] * v
      for j in range(o - 1, -1, -1):
        if (t := d[j] + w) < d[j + v]: d[j + v] = t
      while d[-1] > W: d.pop()
    r = len(d) - 1
  return max(lb, fv + r)

def main():
  fn = P.listdir("/input")[0]
  fd = P.open("/input/" + fn, P.O_RDONLY); raw = b""
  while c := P.read(fd, 1 << 21): raw += c
  P.close(fd)
  a = list(map(int, raw.split())); o = []; p = 1
  for _ in range(a[0]):
    e = p + 2 + a[p] * 2
    o.append(str(solve(a[p + 2:e:2], a[p + 3:e:2], a[p + 1]))); p = e
  fd = P.open("/output/" + fn[:-3] + ".out", P.O_WRONLY | P.O_CREAT | P.O_TRUNC, 0o644)
  b = ("\n".join(o) + "\n").encode()
  while b: b = b[P.write(fd, b):]
  P.close(fd)

if __name__ == "__main__": main()
