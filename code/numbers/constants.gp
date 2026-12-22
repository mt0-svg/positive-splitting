\\ The constants the paper prints in Sections 6, 7 and 10, from their definitions; the exact
\\ rationals of Section 7 are the point y_h and the radius r printed before Lemma 7.4, and the
\\ bound 246 T_3 is that of the proof of Lemma 7.5(d).
\\ Usage: gp -q constants.gp > constants.out
default(realprecision, 60);
print("Section 6, the Rayleigh bound and Theorem 6.1(ii), y = yR = 4.493392:");
y = 4493392/1000000;
y1 = solve(t = 4.4, 4.6, tan(t) - t);
printf("  y1 (tan y1 = y1, pi < y1 < 3 pi/2) = %.10f; yR < y1: %d; pi < yR < 3 pi/2: %d\n", y1, y < y1, Pi < y && y < 3*Pi/2);
S = sin(y) - y*cos(y); A = cos(y/3) - cos(y); B = sin(y/3) - sin(y)/3;
printf("  cos yR = %.6f, sin yR = %.6f, S = %.4e, A = %.6f, B = %.6f\n", cos(y), sin(y), S, A, B);
printf("  delta = 3 pi/2 - yR = %.10f\n", 3*Pi/2 - y);
printf("  int phi0 = 2S/y = %.6e; int xi phi1 = 2S/y^2 - 2 sin(y)/3 = %.6f\n", 2*S/y, 2*S/y^2 - 2*sin(y)/3);
c0 = sqrt(8/3)/y + sqrt(16/15); c1 = sqrt(8/5)/y + sqrt(16/105);
Ca = 3/4*sqrt(2)*c0 + 15/4*(sqrt(2) + 2*sqrt(8/3))*c1; Cb = 15/4*sqrt(8/3)*c1;
printf("  C_a' = %.8f (<= 13.2727: %d), C_b' = %.8f (<= 4.1144: %d), 3 Ca + Cb = %.4f\n", Ca, Ca <= 132727/10000, Cb, Cb <= 41144/10000, 3*132727/10000 + 41144/10000);
printf("  yR/(2 sqrt 3) = %.10f (>= 1.29713: %d); yR/sqrt 3 = %.4f\n", y/(2*sqrt(3)), y/(2*sqrt(3)) >= 129713/100000, y/sqrt(3));
printf("  1.29713 * (43.93 + 2) = %.4f\n", 129713/100000*(4393/100 + 2));
print();
print("Section 7, the certificate (the rationals printed before Lemma 7.4):");
yh = 115685830946237362200687799201546166961/6606517887158686584608827419955442912972;
wh = 115685830946237362200687799201546166961/11105556568313752148727438892945099536705932;
rad = 68359331573/125000000000000;
printf("  yh = %.12f, wh = %.12e, yh/wh = %s, rad = %.12e\n", yh, wh, Str(yh/wh), rad);
k0k2 = 68921/224769024;
printf("  sqrt(k0/k2) = %.12f, |yh - sqrt(k0/k2)| = %.2e\n", sqrt(k0k2), abs(yh - sqrt(k0k2)));
rb = 2*rad; ib = yh + wh + 2*rad; KU = 3*(yh + rad) + wh + rad;
Tb(n) = {my(t1 = (ib/n)/(1 - rb/n), x = KU/(2*n*(82*n - 1/2)), t2 = x/(1 - x^2)); (t1 + t2)/(1 - t1*t2)};
printf("  246 Tb(3) = %.15f (exact rational <= 1.536129812: %d)\n", 246*Tb(3), 246*Tb(3) <= 1536129812/10^9);
printf("  82 n Tb(n) at n = 3, 4, 10, 100, 10^6: %s\n", vector(5, i, my(n = [3, 4, 10, 100, 10^6][i]); round(82*n*Tb(n)*10^9)/10^9*1.));
print();
print("Section 6, Lemma 6.6 and Theorem 6.7, and Section 10, the constant kappa at order 3:");
M1 = (3*sqrt(2) - 4)/24;
printf("  M1 = (3 sqrt 2 - 4)/24 = %.10f, kappa = 1/sqrt(48 M1) = 1/sqrt(6 sqrt 2 - 8) = %.10f\n", M1, 1/sqrt(6*sqrt(2) - 8));
printf("  (2 - sqrt 2)/4 = %.6f, 12/82 = %.6f\n", (2 - sqrt(2))/4, 12/82.);
\\ The even profile on [0, 1]: slopes 1, -1, 1, -1, switches at a = (2 - sqrt 2)/4, 1/2, 1 - a, g(0) = 0;
\\ exact integrals of a piecewise linear function, in the field Q(sqrt 2) through quadgen(8).
w = quadgen(8); a = (2 - w)/4; sw = [0, a, 1/2, 1 - a, 1]; sl = [1, -1, 1, -1];
g0 = 0; I0 = 0; I1 = 0; I2 = 0;
for (k = 1, 4, x0 = sw[k]; x1 = sw[k+1]; s = sl[k]; c = g0 - s*x0; \
  I0 += c*(x1 - x0) + s*(x1^2 - x0^2)/2; \
  I1 += c*(x1^2 - x0^2)/2 + s*(x1^3 - x0^3)/3; \
  I2 += c^2*(x1 - x0) + c*s*(x1^2 - x0^2) + s^2*(x1^3 - x0^3)/3; \
  g0 = c + s*x1);
print("  profile: g(1) = ", g0, ", int g = ", I0, ", int t g = ", I1, ", int g^2 = ", I2, " (w = sqrt 2)");
print("  int g^2 = (3 sqrt 2 - 4)/24: ", I2 == (3*w - 4)/24);
printf("  82 * 10^8 T_{10^8} = 1.4367449737 (Section 7) minus kappa = %.6f\n", 1.4367449737 - 1/sqrt(6*sqrt(2) - 8));
\\ The profile with four switches of the proof of Lemma 6.6: slopes 1, -1, 1, -1, 1, switches
\\ (3 -+ sqrt 5)/8, (5 -+ sqrt 5)/8, exact in Q(sqrt 5) through quadgen(20).
v = quadgen(20); sw = [0, (3 - v)/8, (5 - v)/8, (3 + v)/8, (5 + v)/8, 1]; sl = [1, -1, 1, -1, 1];
g0 = 0; I0 = 0; I1 = 0; I2 = 0;
for (k = 1, 5, x0 = sw[k]; x1 = sw[k+1]; s = sl[k]; c = g0 - s*x0; \
  I0 += c*(x1 - x0) + s*(x1^2 - x0^2)/2; \
  I1 += c*(x1^2 - x0^2)/2 + s*(x1^3 - x0^3)/3; \
  I2 += c^2*(x1 - x0) + c*s*(x1^2 - x0^2) + s^2*(x1^3 - x0^3)/3; \
  g0 = c + s*x1);
print("  four switches: g(1) = ", g0, ", int g = ", I0, ", int t g = ", I1, ", int g^2 = ", I2, " (gp prints the generator of quadgen(20) as w, here w = sqrt 5)");
print("  int g^2 = 7/48 - sqrt 5/16: ", I2 == 7/48 - v/16);
printf("  values: three switches %.7f, four switches %.7f, 1/144 = %.7f\n", (3*sqrt(2) - 4)/24, 7/48 - sqrt(5)/16, 1/144.);
printf("  6 sqrt 2 + 3 sqrt 5 = %.4f (> 15: %d); 625/36 = %.4f (< 18: %d)\n", 6*sqrt(2) + 3*sqrt(5), 6*sqrt(2) + 3*sqrt(5) > 15, 625/36., 625/36 < 18);
\\ Theorem 6.7: c = sqrt(sqrt 2 - 4/3), kappa = 1/(sqrt 6 c), and the coefficients of b <= c eps + 19 eps a + 6 eps^2 b
c = sqrt(sqrt(2) - 4/3);
printf("  c = %.6f (<= 2/7 = %.6f: %d), 1/(sqrt 6 c) = %.10f\n", c, 2/7., c <= 2/7, 1/(sqrt(6)*c));
A0 = 3/2*c + 3/4*sqrt(16/15); A1 = 15/2*c + 15/4*sqrt(16/105);
printf("  3c/2 + (3/4) sqrt(16/15) = %.5f (<= 1.21: %d), 15c/2 + (15/4) sqrt(16/105) = %.5f (<= 3.61: %d)\n", A0, A0 <= 121/100, A1, A1 <= 361/100);
printf("  coefficient of eps a: %.5f (<= 19: %d), of eps^2 b: %.5f (<= 6: %d)\n", A0*sqrt(2) + A1*(sqrt(2) + 2*sqrt(8/3)), A0*sqrt(2) + A1*(sqrt(2) + 2*sqrt(8/3)) <= 19, A1*sqrt(8/3), A1*sqrt(8/3) <= 6);
printf("  kappa = %.10f (<= 3/2: %d); table, theta -> 0: kappa rounded down to three decimals %.3f\n", 1/sqrt(6*sqrt(2) - 8), 1/sqrt(6*sqrt(2) - 8) <= 3/2, floor(1000/sqrt(6*sqrt(2) - 8))/1000.);
quit
