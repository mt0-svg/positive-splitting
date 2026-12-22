\\ The numbers of Table 1 of the paper: bounds on the least number of stages s of a splitting
\\ method of order N with every coefficient in the sector |arg z| <= theta, eps = tan(theta).
\\   from below (every N >= 3, every number of operators k >= 2):
\\     (L1)  s >= sqrt(1 + eps^2)/(2 eps) = 1/(2 sin theta)                     Theorem 6.1(i)
\\     (L2)  s >= 1/2 + 1.29713 (1 - 13.2727 K eps - 4.1144 eps^2)/(K eps),
\\           K = eps + sqrt(1 + eps^2)   Theorem 6.1(ii)
\\   from above, N = 3, k = 2:
\\     (U)   s <= 82 n for every integer n >= 3 with 1.536129812/(82 n) <= eps  Theorem 7.1(i)
\\   published methods (cited in the paper, not proved there): the largest |arg| of their
\\   coefficients, computed from the printed digits, and their order residuals in the free algebra.
\\ Usage: gp -q table.gp > table.out
default(realprecision, 60);

L1(e) = sqrt(1 + e^2)/(2*e);
L2(e) = {my(K = e + sqrt(1 + e^2)); 1/2 + 129713/100000*(1 - 132727/10000*K*e - 41144/10000*e^2)/(K*e)};
\\ least n >= 3 with 1.536129812/(82 n) <= e
nU(e) = max(3, ceil(1536129812/10^9/(82*e)));
\\ least integer >= x; a value within 1e-40 of an integer is that integer (1/(2 sin 30 deg) = 1)
iceil(x) = {if(abs(x - round(x)) < 1e-40, round(x), ceil(x))};

\\ the truncated free algebra on X0, X1 up to degree N: the word b_1 ... b_L (letters as bits)
\\ has index 2^L + (b_1 ... b_L in binary), from 1 (the empty word) to 2^(N+1) - 1
wlen(i) = #binary(i) - 1;
mul(u, v, N) = {
  my(w = vector(2^(N+1) - 1));
  for(i = 1, #u, if(u[i] == 0, next); my(li = wlen(i));
    for(j = 1, #v, if(v[j] == 0, next); my(lj = wlen(j));
      if(li + lj > N, next);
      w[(i - 2^li)*2^lj + (j - 2^lj) + 2^(li + lj)] += u[i]*v[j]));
  w;
}
\\ exp(c X_letter) up to degree N
expl(c, letter, N) = {
  my(w = vector(2^(N+1) - 1), idx = 0);
  for(n = 0, N, w[2^n + idx] = c^n/n!; idx = 2*idx + letter);
  w;
}
\\ the largest |coefficient of w - 1/|w|!| over the words w of prod_i exp(a_i X0) exp(b_i X1)
residual(a, b, N) = {
  my(P = vector(2^(N+1) - 1)); P[1] = 1;
  for(i = 1, #a, P = mul(P, expl(a[i], 0, N), N); P = mul(P, expl(b[i], 1, N), N));
  vecmax(vector(#P, i, abs(P[i] - 1/wlen(i)!)));
}
maxarg(v) = vecmax(apply(z -> abs(arg(z)), v))*180/Pi;

\\ published methods: Auzinger, Hofstaetter, Ketcheson, Koch, BIT 57 (2017), palindromic schemes
\\ b_j = a_{s+1-j}; coefficients as printed on O. Koch's website
a3 = [0.201639688260407656 + 0.105972321241365172*I, 0.410612900985895537 - 0.206043441934939727*I, 0.387747410753696807 + 0.100071120693574555*I];
b3 = vector(3, j, a3[4 - j]);
a4 = [0.109525706 - 0.046046877*I, 0.229070098 + 0.011052076*I, 0.207808170 + 0.001935040*I, 0.225474404 + 0.143352673*I, 0.228121623 - 0.110292913*I];
b4 = vector(5, j, a4[6 - j]);
th3 = maxarg(concat(a3, b3));
th4 = maxarg(concat(a4, b4));
print("Published methods (printed digits):");
printf("  order 3, s = 3 (Emb 3/2 A c): largest |arg| %.10f deg; order 3 residual %.2e, order 4 residual %.2e\n", th3, residual(a3, b3, 3), residual(a3, b3, 4));
printf("  order 4, s = 5 (Emb 4/3 A c): largest |arg| %.10f deg; order 4 residual %.2e, order 5 residual %.2e\n", th4, residual(a4, b4, 4), residual(a4, b4, 5));
print();
print("Bounds on s at angle theta (degrees); eps = tan(theta)");
print("theta | 1/(2 sin) | (L2) | from below | from above, N = 3: 82 n | AHKK, N = 3 | AHKK, N = 4 (five stages, every coefficient nonzero)");
{
foreach(["45", "35", "30", "20", "10", "5", "2", "1", "0.5", "0.1", "0.01"], ts, my(t = eval(ts));
  my(th = t*Pi/180, e = tan(th), l1 = L1(e), l2 = L2(e), lo, n = nU(e));
  lo = max(iceil(l1), if(l2 > 0, iceil(l2), 1));
  if(1536129812/10^9/(82*n) > e, error("n"));
  printf("%5s | %9.3f | %9.3f | %6d | %6d (n = %d) | %s | %s\n", ts, l1, l2, lo, 82*n, n,
    if(t >= th3, "3", "-"), if(t >= th4, "5", "-")));
}
print();
print("As theta -> 0: theta s >= kappa - o(1), kappa = 1/sqrt(6 sqrt 2 - 8) (Theorem 1.1(ii)); theta s <= 1.436745 + o(1) (Theorem 1.1(iv)); s <= 1.536129812/eps + 246 (Theorem 7.1(ii))");
printf("(L2) exceeds (L1) for theta below %.4f deg\n", solve(t = 0.5, 10, L2(tan(t*Pi/180)) - L1(tan(t*Pi/180))));
printf("from above at N = 3: 246 stages for every theta >= %.6f deg (tan theta >= 1.536129812/246)\n", atan(1536129812/10^9/246)*180/Pi);
print();
print("Rows of the table of the paper (order 3, two operators; from below: every N >= 3; - : none published)");
{
my(row(N, ts) = my(t = eval(ts), e = tan(t*Pi/180), lo = max(iceil(L1(e)), if(L2(e) > 0, iceil(L2(e)), 1)),
   pub = if(N == 3, if(t >= th3, 3, 0), if(t >= th4, 5, 0)),
   up = if(N == 3, min(82*nU(e), if(pub, pub, 10^9)), if(pub, pub, 0)));
   printf("order %d, %s deg | %d | %s | %s\n", N, ts, lo, if(up, Str(up), "C/theta"), if(pub, Str(pub), "-")));
foreach(["30", "10", "1", "0.1", "0.01"], ts, row(3, ts));
\\ theta -> 0: lower kappa = 1/sqrt(6 sqrt 2 - 8) (Theorem 1.1(ii)), upper 1.436745 (Theorem 1.1(iv)), rounded outward to three decimals
printf("order 3, theta -> 0 | %.3f/theta | %.3f/theta | -\n", floor(1000/sqrt(6*sqrt(2) - 8))/1000., ceil(1436745/1000)/1000*1.);
}
quit
