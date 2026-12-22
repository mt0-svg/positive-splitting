\\ Section 9 of the paper (the constant at order 3): checks of every formula and number it prints.
\\ Reads k3-tex.gp, the polynomials of Lemmas 9.2 and 7.3 as printed in main.tex (k3-tex.pl).
\\ Run: perl k3-tex.pl ../../paper/main.tex > k3-tex.gp; gp -q k3.gp < /dev/null > k3.out
default(realprecision, 60);
read("k3-tex.gp");
\\ The closed forms of the formalization (PositiveSplitting/Stages/K3/Family.lean, famI and famQ), with J = J1, M = J2.
famI = (6*J1 + (-2*J2 - 23/4))*y^2 + ((4*J1 + (4*J2 - 3/2))*w + (4*J1^2 + (8*J2 - 2)*J1 + (-4*J2^2 - 10*J2 - 3/2)))*y + ((-2*J1 + (-2*J2 + 1/4))*w^2 + (4*J1^2 + (8*J2 - 2)*J1 + (4*J2^2 - 2*J2 + 1/2))*w + 1/4);
famQ = (12*J1^2 + (-8*J2 - 22)*J1 + (4*J2^2 + 10*J2 + 41/4))*y^3 + ((20*J1^2 + (8*J2 - 26)*J1 + (-12*J2^2 - 18*J2 + 23/4))*w + (16/3*J1^3 + (16*J2 - 4)*J1^2 + (-16*J2^2 - 40*J2 - 19/3)*J1 + (16/3*J2^3 + 20*J2^2 + 77/3*J2 + 23/4)))*y^2 + ((4*J1^2 + (8*J2 - 2)*J1 + (12*J2^2 + 6*J2 + 3/4))*w^2 + (32/3*J1^3 + (32*J2 - 8)*J1^2 + (-48*J2 - 14/3)*J1 + (-32/3*J2^3 - 16*J2^2 + 26/3*J2 + 3/2))*w + 3/4)*y + ((-4*J1^2 + (-8*J2 + 2)*J1 + (-4*J2^2 + 2*J2 - 1/12))*w^3 + (16/3*J1^3 + (16*J2 - 4)*J1^2 + (16*J2^2 - 8*J2 + 5/3)*J1 + (16/3*J2^3 - 4*J2^2 + 5/3*J2 - 1/4))*w^2 - 1/4*w + (1/3*J1 + (1/3*J2 - 1/12)));
print("Lemma 9.2: I_2 as printed equals famI: ", E2tex == famI, ", I_3 as printed equals famQ: ", E3tex == famQ);

\\ every monomial J1^a J2^b y^c w^d has a + b <= c + d + 1
\\ the monomials of P in the variables v, as [exponents, coefficient]
mons(P, v) = {
  if (#v == 0, return([[[], P]]));
  my(res = List());
  for (k = 0, poldegree(P, v[1]),
    my(c = polcoef(P, k, v[1]));
    if (c, foreach(mons(c, v[2..#v]), x, listput(res, [concat([k], x[1]), x[2]]))));
  Vec(res)
};
okdeg(P) = { my(ok = 1); foreach(mons(P, [J1, J2, y, w]), x, my(d = x[1]); if (d[1] + d[2] > d[3] + d[4] + 1, ok = 0)); ok };
print("degree condition a + b <= c + d + 1: I_2 ", okdeg(E2tex), ", I_3 ", okdeg(E3tex));

\\ G_i(Y, W, e) = e E_i(r/e, m/e, eY, eW), m = q/2 - r
G(P) = { my(t = e * substvec(P, [J1, J2, y, w], [r/e, (q/2 - r)/e, e*Y, e*W])); t = simplify(t); t };
G2 = G(E2tex); G3 = G(E3tex);
\\ no negative power of e: every coefficient of G_i in (q, r, Y, W) is a polynomial in e
okneg(P) = { my(ok = 1); foreach(mons(P, [q, r, Y, W]), x, if (type(x[2]) == "t_RFRAC", ok = 0)); ok };
print("G_2, G_3 polynomials in (Y, W, e): ", okneg(G2), " ", okneg(G3));
rho = (q^2 - 8*q*r + 8*r^2)/q^2;
G20 = subst(G2, e, 0); G30 = subst(G3, e, 0);
print("G_2(Y, W, 0) = q^2 (W - rho Y): ", G20 == q^2*(W - rho*Y));
cA = 2/3*q^3 - 8*q^2*r + 32*q*r^2 - 32*r^3; cB = -4/3*q^3 + 8*q^2*r - 32/3*r^3; cC = 2/3*q^3;
print("G_3(Y, W, 0) = q/6 + a_Y Y^2 + a_YW Y W + a_W W^2: ", G30 == q/6 + cA*Y^2 + cB*Y*W + cC*W^2);
print("at (r, m) = (12, 29): G_2 equals Lemma 7.3: ", substvec(G2, [q, r], [82, 12]) == G2tex, ", G_3 equals Lemma 7.3: ", substvec(G3, [q, r], [82, 12]) == G3tex);

\\ Lemma 9.3
k2 = 32/3*r^2*(q - 2*r)^3/q^2;
print("a_Y + a_YW rho + a_W rho^2 = k2: ", cA + cB*rho + cC*rho^2 == k2);
print("G_3(Y, rho Y, 0) = q/6 + k2 Y^2: ", subst(G30, W, rho*Y) == q/6 + k2*Y^2);
detJ = deriv(G20, Y)*deriv(G30, W) - deriv(G20, W)*deriv(G30, Y);
print("Jacobian determinant on W = rho Y: -2 q^2 k2 Y: ", subst(detJ, W, rho*Y) == -2*q^2*k2*Y);
print("q^2 eta^2 = q^3/(6 k2) = 1/(64 alpha^2 (1 - 2 alpha)^3): ", q^3/(6*k2) == 1/(64*(r/q)^2*(1 - 2*r/q)^3));

\\ Lemma 9.5 and the values after it
\\ H(alpha), the constant of a design (Lemma 9.3)
kap(al) = (1 + abs(1 - 8*al + 8*al^2))/(8*al*(1 - 2*al)^(3/2));
kappa = 1/sqrt(6*sqrt(2) - 8);
w2 = quadgen(8); as = (2 - w2)/4;
print("alpha_*: alpha^2 - alpha + 1/8 = ", as^2 - as + 1/8, ", 1 - 8 alpha + 8 alpha^2 = ", 1 - 8*as + 8*as^2, ", 64 alpha^2 (1 - 2 alpha)^3 = 6 sqrt 2 - 8: ", 64*as^2*(1 - 2*as)^3 == 6*w2 - 8);
printf("H(alpha_*) = %.12f, kappa = %.12f, rounded to four decimals %.4f\n", kap((2 - sqrt(2))/4), kappa, kappa);
{
  my(a0 = (2 - sqrt(2))/4, h = 1e-25, L = log(kap(a0)));
  printf("one-sided derivatives of log H at alpha_*: right %.10f (5 sqrt 2 - 4 = %.10f), left %.10f (-(3 sqrt 2 + 4) = %.10f)\n",
    (log(kap(a0 + h)) - L)/h, 5*sqrt(2) - 4, (L - log(kap(a0 - h)))/h, -(3*sqrt(2) + 4));
}
{
  foreach([[1, 2], [2, 5], [5, 12], [12, 29], [29, 70], [70, 169]], d,
    my(rr = d[1], mm = d[2], qq = 2*(rr + mm));
    printf("design (%d, %d): q = %d, alpha = %d/%d, H(alpha) = %.10f, six decimals %.6f\n", rr, mm, qq, rr, qq, kap(rr/qq), kap(rr/qq)));
  printf("H(12/82) = %.10f <= 1.436745: %d\n", kap(12/82), kap(12/82) <= 1.436745);
}
\\ every rational k/l in (0, 1/2) is r/(2(r + m)) with r = 2k, m = l - 2k >= 1
print("r = 2k, m = l - 2k gives r/(2(r + m)) = k/l: ", (2*k)/(2*(2*k + l - 2*k)) == k/l);
