\\ The fourth order method of Prosen and Pizorn (J. Phys. A 39 (2006), arXiv quant-ph/0602074, eq. (coef)
\\ and the display after it): U = e^{p1 A} e^{p2 B} e^{p3 A} e^{p4 B} e^{p5 A}, its conjugate Ubar, and the
\\ product Ubar U, of time 2. Checked here: Ubar U, at half step, has order 4 and largest argument 30 degrees,
\\ and it is the composition S(gbar) S(g) S(g) S(gbar) of four Strang steps S(h) = e^{hA/2} e^{hB} e^{hA/2},
\\ g = 1/4 + i sqrt(3)/12 (Castella, Chartier, Descombes, Vilmart, BIT 49 (2009), Section 2.2.2, and Hansen,
\\ Ostermann, BIT 49 (2009), eq. (2.9) with k = 1).
\\ Usage: gp -q prosen.gp > prosen.out
default(realprecision, 80);
wlen(i) = #binary(i) - 1;
mul(u, v, N) = {
  my(w = vector(2^(N+1) - 1));
  for(i = 1, #u, if(u[i] == 0, next); my(li = wlen(i));
    for(j = 1, #v, if(v[j] == 0, next); my(lj = wlen(j));
      if(li + lj > N, next);
      w[(i - 2^li)*2^lj + (j - 2^lj) + 2^(li + lj)] += u[i]*v[j]));
  w;
}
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
maxarg(v) = vecmax(apply(z -> if(z == 0, 0, abs(arg(z))), v))*180/Pi;

p1 = 1/4 + sqrt(3)/12*I; p2 = 1/2 + sqrt(3)/6*I; p3 = 1/2; p4 = conj(p2); p5 = conj(p1);
print("Prosen-Pizorn coefficients: p1 = conj p5 = 1/4 + i sqrt(3)/12, p2 = conj p4 = 1/2 + i sqrt(3)/6, p3 = 1/2");
printf("  U alone (A, B coefficients p1 .. p5): order 3 residual %.2e, order 4 residual %.2e\n", residual([p1, p3, p5], [p2, p4, 0], 3), residual([p1, p3, p5], [p2, p4, 0], 4));
\\ Ubar U: Ubar = e^{p5 A} e^{p4 B} e^{p3 A} e^{p2 B} e^{p1 A}, then U; the two middle A factors merge; time 2
a = [p5, p3, 2*p1, p3, p5]/2; b = [p4, p2, p2, p4, 0]/2;
printf("  Ubar U at half step, s = 5 with b_5 = 0: order 4 residual %.2e, order 5 residual %.2e\n", residual(a, b, 4), residual(a, b, 5));
printf("  largest |arg| of its nonzero coefficients: %.10f deg\n", maxarg(concat(a, b)));
\\ four Strang steps with weights g1 .. g4
g = p1; gs = [conj(g), g, g, conj(g)];
as = [gs[1]/2, (gs[1] + gs[2])/2, (gs[2] + gs[3])/2, (gs[3] + gs[4])/2, gs[4]/2]; bs = concat(gs, [0]);
printf("  S(gbar) S(g) S(g) S(gbar), g = 1/4 + i sqrt(3)/12: same coefficients as Ubar U: %d\n", vecmax(apply(abs, concat(as - a, bs - b))) < 1e-70);
printf("  Hansen-Ostermann sigma_{1,1} = 1/4 + i sin(pi/3)/(4 + 4 cos(pi/3)) - g = %.2e\n", abs(1/4 + I*sin(Pi/3)/(4 + 4*cos(Pi/3)) - g));
quit
