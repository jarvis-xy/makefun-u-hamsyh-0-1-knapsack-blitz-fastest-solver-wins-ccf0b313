import os

def _swar(ws, vs, W, ub):
  sv = sum(vs); mv = max(vs)
  B = (sv if sv < ub + mv else ub + mv).bit_length() + 1
  o = ((1 << (B * (W + 1))) - 1) // ((1 << B) - 1)
  H = o << (B - 1); b1 = B - 1; dp = 0; rw = sum(ws); li = len(ws) - 1
  for i in range(li):
    w = ws[i]; rw -= w
    d = (((dp + vs[i] * o) >> (w * B)) | H) - dp; g = d & H
    if g: dp += d & (g - (g >> b1))
    if rw < W:
      W = rw
      if not W: return dp & ((1 << B) - 1)
      mk = (1 << (B * (W + 1))) - 1; dp &= mk; o &= mk; H &= mk
  lm = (1 << B) - 1; a = dp & lm; wl = ws[li]
  return max(a, ((dp >> (wl * B)) & lm) + vs[li]) if wl <= W else a

def _vdp(ws, vs, W):
  inf = W + 1; dp = [0]
  for w, v in zip(ws, vs):
    o = len(dp); dp.extend([inf] * v)
    for j in range(o - 1, -1, -1):
      nw = dp[j] + w
      if nw < dp[j + v]: dp[j + v] = nw
    while dp[-1] > W: dp.pop()
  return len(dp) - 1

def _mitm(ws, vs, W, ub, lb):
  from _bisect import bisect_left as bl, bisect_right as br
  n = len(ws); od = sorted(range(n), key=ws.__getitem__)
  ows = [ws[i] for i in od]; ovs = [vs[i] for i in od]; mid = n >> 1
  sv = sum(vs); S = (sv if sv < ub else ub).bit_length() or 1
  S2 = S + 2; th = 1 << (S + 1); vm = th - 1
  L = [0]; ML = None
  for i in range(mid):
    w = ows[i]; cap = ((W - w) << S2) | vm; it = (w << S2) | (ovs[i] << 1)
    k = len(L) if L[-1] <= cap else br(L, cap)
    if k:
      m = [x + it for x in (L if k == len(L) else L[:k])]
      if i == mid - 1: ML = m
      else: L.extend(m); L.sort()
  R = [(W << S2) | th | 1]; MR = None
  for i in range(mid, n):
    w = ows[i]; thr = (w << S2) | th; dl = (w << S2) - (ovs[i] << 1)
    k = 0 if R[0] >= thr else bl(R, thr)
    if k < len(R):
      m = [x - dl for x in (R[k:] if k else R)]
      if i == n - 1: MR = m
      else: R.extend(m); R.sort()
  if ML: L.extend(ML)
  L.extend(R)
  if MR: L.extend(MR)
  L.sort()
  best = (lb << 1) | 1; lv = 0
  for x in L:
    if x & 1:
      c = (x & vm) + lv
      if c > best: best = c
    else:
      v = x & vm
      if v > lv: lv = v
  return best >> 1

def _solve_f(ws, vs, W, sw, sv):
  n = len(ws)
  if not n: return 0
  if sw <= W: return sv
  if n <= 2: return vs[0] if n == 1 or vs[0] >= vs[1] else vs[1]
  fv = lb = 0; ub = sv
  if n > 12:
    it = [(v / w, w, v) for w, v in zip(ws, vs)]; it.sort(reverse=True)
    ws = [t[1] for t in it]; vs = [t[2] for t in it]
    if max(ws) * max(vs) >= 4503599627370496:
      for i in range(1, n):
        wi = ws[i]; vi = vs[i]; j = i
        while j and vi * ws[j - 1] > vs[j - 1] * wi: ws[j] = ws[j - 1]; vs[j] = vs[j - 1]; j -= 1
        if j != i: ws[j] = wi; vs[j] = vi
    cw = cv = bi = 0
    for k in range(n):
      w = ws[k]
      if cw + w <= W: cw += w; cv += vs[k]
      else: bi = k; break
    wb = ws[bi]; vb = vs[bi]; rem = W - cw; lb = cv; r = rem
    for k in range(bi + 1, n):
      w = ws[k]
      if w <= r:
        r -= w; lb += vs[k]
        if not r: break
    if vb > lb: lb = vb
    for d in range(bi - 1, bi - 3 if bi > 2 else -1, -1):
      r = rem + ws[d]; a = cv - vs[d]
      for k in range(bi, n):
        w = ws[k]
        if w <= r:
          r -= w; a += vs[k]
          if not r: break
      if a > lb: lb = a
    us = cv * wb + rem * vb; gap = us - (lb + 1) * wb
    if gap < 0: return lb
    fw = csw = csv = 0; cws = []; cvs = []
    for i in range(bi):
      w = ws[i]; v = vs[i]
      if v * wb - w * vb > gap: fw += w; fv += v
      else: cws.append(w); cvs.append(v); csw += w; csv += v
    cws.append(wb); cvs.append(vb); csw += wb; csv += vb
    for i in range(bi + 1, n):
      w = ws[i]; v = vs[i]
      if w * vb - v * wb <= gap: cws.append(w); cvs.append(v); csw += w; csv += v
    W -= fw
    if len(cws) < n:
      ws = []; vs = []; sw = sv = 0
      for w, v in zip(cws, cvs):
        if w <= W: ws.append(w); vs.append(v); sw += w; sv += v
    else: ws, vs, sw, sv = cws, cvs, csw, csv
    n = len(ws); ub = (us // wb) - fv
    if not n or not W: return fv if fv > lb else lb
    if sw <= W: return max(lb, fv + sv)
    if n <= 2: return max(lb, fv + (vs[0] if n == 1 or vs[0] >= vs[1] else vs[1]))
  cw = n * W; vw = n * sv; slb = lb - fv if lb > fv else 0
  if n <= 30 and (W > 2000 or cw > 2000000) and (sv > 2000 or vw > 2000000): res = _mitm(ws, vs, W, ub, slb)
  elif W <= sv and cw <= 2000000: res = _mitm(ws, vs, W, ub, slb) if n <= 16 and W > (1 << (n >> 1)) * 4 else _swar(ws, vs, W, ub)
  elif vw <= 2000000: res = _mitm(ws, vs, W, ub, slb) if n <= 16 and sv > (1 << (n >> 1)) * 4 else _vdp(ws, vs, W)
  elif cw <= 2000000: res = _swar(ws, vs, W, ub)
  else: res = _mitm(ws, vs, W, ub, slb)
  return max(lb, fv + res)

def _solve_g(ws, vs, W):
  n = len(ws)
  if W <= 512 and n > (W << 1):
    h = W >> 1; bh = [0] * (W + 1); bk = [[] for _ in range(h + 1)]
    for w, v in zip(ws, vs):
      if w <= W:
        if w > h:
          if v > bh[w]: bh[w] = v
        else: bk[w].append(v)
    fws = []; fvs = []; sw = sv = 0
    for w in range(1, h + 1):
      b = bk[w]
      if b:
        lm = W // w
        if len(b) > lm: b.sort(reverse=True); b = b[:lm]
        for v in b:
          if v: fws.append(w); fvs.append(v); sw += w; sv += v
    for w in range(h + 1, W + 1):
      v = bh[w]
      if v: fws.append(w); fvs.append(v); sw += w; sv += v
    return _solve_f(fws, fvs, W, sw, sv)
  if n <= W and sum(ws) <= W: return sum(vs)
  fws = []; fvs = []; sw = sv = 0
  for w, v in zip(ws, vs):
    if w <= W and v: fws.append(w); fvs.append(v); sw += w; sv += v
  return _solve_f(fws, fvs, W, sw, sv)

def main():
  fn = os.listdir("/input")[0]
  fd = os.open("/input/" + fn, os.O_RDONLY); ch = []
  while c := os.read(fd, 1048576): ch.append(c)
  os.close(fd)
  raw = ch[0] if len(ch) == 1 else b"".join(ch)
  out = []; ap = out.append
  if len(raw) > 280000:
    tk = raw.split(); p = 1
    for _ in range(int(tk[0])):
      n = int(tk[p]); wt = tk[p + 1]; W = int(wt); p += 2; e = p + (n << 1)
      if not n or not W: ap("0")
      elif W >= n * 1000000000000: ap(str(sum(map(int, tk[p + 1:e:2]))))
      elif n > W and 512 < W < 1000000:
        lw = len(wt); fws = []; fvs = []; sw = sv = 0
        for i in range(p, e, 2):
          t = tk[i]; l = len(t)
          if l < lw or (l == lw and t <= wt):
            vt = tk[i + 1]
            if vt != b"0": w = int(t); v = int(vt); fws.append(w); fvs.append(v); sw += w; sv += v
        ap(str(_solve_f(fws, fvs, W, sw, sv)))
      else:
        ws = list(map(int, tk[p:e:2]))
        if n <= W and sum(ws) <= W: ap(str(sum(map(int, tk[p + 1:e:2]))))
        else: ap(str(_solve_g(ws, list(map(int, tk[p + 1:e:2])), W)))
      p = e
  else:
    nm = list(map(int, raw.split())); p = 1; o12 = h12 = 0
    for _ in range(nm[0]):
      n = nm[p]; W = nm[p + 1]; p += 2; e = p + (n << 1)
      if not n or not W: ap("0"); p = e; continue
      if n <= 16 and W <= 64:
        sw = sv = cn = mv = li = 0
        for i in range(p, e, 2):
          w = nm[i]
          if w <= W:
            v = nm[i + 1]
            if v:
              sw += w; sv += v; cn += 1; li = i
              if v > mv: mv = v
        if sw <= W: ap(str(sv)); p = e; continue
        if cn <= 2: ap(str(mv)); p = e; continue
        if sv < 2048:
          if not o12: o12 = ((1 << 780) - 1) // 4095; h12 = o12 << 11
          sh = (64 - W) * 12; o = o12 >> sh; H = h12 >> sh; dp = 0
          for i in range(p, li, 2):
            w = nm[i]
            if w <= W:
              v = nm[i + 1]
              if v:
                d = (((dp + v * o) >> (w * 12)) | H) - dp; g = d & H
                if g: dp += d & (g - (g >> 11))
          a = dp & 4095; b = ((dp >> (nm[li] * 12)) & 4095) + nm[li + 1]
          ap(str(b if b > a else a)); p = e; continue
      ap(str(_solve_g(nm[p:e:2], nm[p + 1:e:2], W))); p = e
  on = fn[:-3] + ".out" if fn.endswith(".in") else fn + ".out"
  fd = os.open("/output/" + on, os.O_WRONLY | os.O_CREAT | os.O_TRUNC, 0o644)
  b = ("\n".join(out) + "\n").encode()
  while b: b = b[os.write(fd, b):]
  os.close(fd)

if __name__ == "__main__": main()
