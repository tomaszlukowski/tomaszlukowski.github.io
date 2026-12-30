(* ::Package:: *)
(* SPDX-License-Identifier: MIT -- Copyright (c) 2026 Tomasz Lukowski *)

(* =====================================================================
   Checks for arXiv:1410.4717
   L. F. Alday, A. Bissi, T. Lukowski,
   "Lessons from crossing symmetry at large N"

   Command line:  wolframscript -file check_1410.4717.wl
                  wolframscript -file check_1410.4717.wl 10
   Notebook:      Get["check_1410.4717.wl"]
                  maxOrder = 10; Get["check_1410.4717.wl"]

   maxOrder (6, 8 or 10, default 6) is the depth of the expansion: operators with n + l up to maxOrder + 13 are compared.
   ===================================================================== *)

Global`runAsScript = Length[$ScriptCommandLine] > 0 &&
  StringEndsQ[First[$ScriptCommandLine], "check_1410.4717.wl"];
If[Global`runAsScript && Length[$ScriptCommandLine] > 1,
  Global`maxOrder = If[StringMatchQ[$ScriptCommandLine[[2]], DigitCharacter ..],
    ToExpression[$ScriptCommandLine[[2]]], $Failed]];
If[! ValueQ[Global`maxOrder], Global`maxOrder = 6];

Begin["Check14104717`"];

nmax = Global`maxOrder;
If[! MemberQ[{6, 8, 10}, nmax], Print["maxOrder must be 6, 8 or 10."];
  If[Global`runAsScript, Exit[2], Abort[]]];
start = AbsoluteTime[];
passed = 0; failed = 0;
section[t_] := Print["\n", t];
report[name_, ok_, detail_: ""] := (
  If[TrueQ[ok], passed++, failed++];
  Print[If[TrueQ[ok], "  PASS  ", "  FAIL  "], name];
  If[detail =!= "", Print["          ", detail]]);
Print["arXiv:1410.4717  -  checks"];

closeQ[a_, b_, eps_] := Abs[a/b - 1] < eps;

(* ---- shared definitions ---- *)
order = nmax + 16;        (* all double series in z, zb are kept up to z^order zb^order *)
a0[n_, l_] := 2^(-7 - l - 4 n) Pi (1 + l) (6 + l + 2 n) Gamma[3 + n] Gamma[4 + l + n]/(Gamma[5/2 + n] Gamma[7/2 + l + n]);
da0[n_, l_] := da0[n, l] = Module[{x}, FunctionExpand[D[a0[x, l], x] /. x -> n] // Simplify];     (* d a0 / d n, exact *)
gammaSugra[n_, l_] := -4 (1 + n) (2 + n) (3 + n) (4 + n)/((1 + l) (6 + l + 2 n));
h1h2[n_, l_] := {n + l + 4, n + 3};
(* K_h(z) = z^(h-1) 2F1(h,h,2h,z): coefficients, and the derivative with respect to h without the log z *)
kc[h_, j_] := If[j < 0, 0, Pochhammer[h, j]^2/Pochhammer[2 h, j]/j!];
dkc[h_, j_] := If[j < 0, 0, kc[h, j] (2 (HarmonicNumber[h + j - 1] - HarmonicNumber[h - 1]) - 2 (HarmonicNumber[2 h + j - 1] - HarmonicNumber[2 h - 1]))];
kMat = Table[kc[h, a - (h - 1)], {h, 1, order + 1}, {a, 0, order}]; dkMat = Table[dkc[h, a - (h - 1)], {h, 1, order + 1}, {a, 0, order}];
kInv = Inverse[kMat];
(* (z - zb) G/((1-z)^2 (1-zb)^2) is a sum of K_h1(z) K_h2(zb) - (z <-> zb); decompose[c] gives the coefficients of K_h1(z) K_h2(zb) *)
decompose[c_] := Transpose[kInv] . c . kInv;
timesZ[c_] := Prepend[Most[c], 0 First[c]];                  (* multiplication by z *)
timesZmZb[c_] := timesZ[c] - Transpose[timesZ[Transpose[c]]];
(* coefficients of u^k (1-v)^j in powers of z and zb *)
oneMinusV[a_, b_, j_] := With[{i = a + b - j}, If[i < 0 || i > Min[a, b], 0, (-1)^i j!/((a - i)! (b - i)! i!)]];
ovTab = Table[oneMinusV[a, b, j], {a, 0, order}, {b, 0, order}, {j, 0, 2 order}];
uvSeries[f_] := Table[Sum[ovTab[[a - k + 1, b - k + 1]] . PadRight[f[[k + 1]], 2 order + 1], {k, 0, Min[a, b, Length[f] - 1]}], {a, 0, order}, {b, 0, order}];

(* contact solutions: A = Int Gamma^2(x+2) Gamma^2(y+2) Gamma^2(-x-y) P(x,y) u^-x v^-y, evaluated on the poles x = -2-k *)
theta[f_] := Table[(j) f[[j + 1]] - (j - 1) f[[j]], {j, 1, Length[f] - 1}];      (* (1-w) d/dw on a list of w-coefficients *)
applyY[pol_, f_] := Module[{c = If[pol === 0, {0}, CoefficientList[pol /. yy -> -2 + t, t]], g = f, r}, r = c[[1]] f;
   Do[g = theta[g]; r = Take[r, Length[g]] + c[[i]] g, {i, 2, Length[c]}]; Take[r, 2 order + 1]];
contact[pol_] := contact[pol] = Module[{lg = {}, rg = {}, len = 2 order + 1 + Exponent[pol, yy]},
   Do[Module[{a = 4 + k, norm, f, df, p, dp, i0, i1}, norm = Gamma[a]^4/Gamma[2 a]/k!^2; f = Table[kc[a, j], {j, 0, len - 1}]; df = Table[dkc[a, j], {j, 0, len - 1}];
      p = Expand[pol /. xx -> -2 - k]; dp = Expand[D[pol, xx] /. xx -> -2 - k]; i0 = applyY[p, f];
      i1 = applyY[dp + 0 yy, Take[f, len]] - applyY[p, df] + (2 HarmonicNumber[k] - 4 HarmonicNumber[k + 3] + 2 HarmonicNumber[2 k + 7]) i0;
      AppendTo[lg, -norm i0]; AppendTo[rg, norm i1]], {k, 0, order - 2}];
   decompose[timesZmZb[uvSeries[Join[{{0}, {0}}, #]]]] & /@ {lg, rg}];
(* supergravity: the same with P = 16/((x+1)(y+1)(1+x+y)); the simple pole at x = -1 gives a term of order u *)
sugraPieces := sugraPieces = Module[{lg = {{0}, {0}}, rg = {{0}}, coef, dlog},
   coef[x_, j_] := Pochhammer[2 - x, j] Pochhammer[1 - x, j]/Pochhammer[2 - 2 x, j]/j!;
   AppendTo[rg, Table[-16/3 coef[-1, j], {j, 0, 2 order}]];
   dlog[k_, j_] := 2 HarmonicNumber[k] - HarmonicNumber[3 + k + j] - HarmonicNumber[2 + k + j] + 2 HarmonicNumber[5 + 2 k + j] - HarmonicNumber[2 + k] - HarmonicNumber[1 + k] + 1/(1 + k);
   Do[With[{f = Table[16/(1 + k)/k!^2 Gamma[4 + k] Gamma[3 + k]^2 Gamma[2 + k]/Gamma[6 + 2 k] coef[-2 - k, j], {j, 0, 2 order}]},
      AppendTo[lg, -f]; AppendTo[rg, Table[dlog[k, j], {j, 0, 2 order}] f]], {k, 0, order - 2}];
   decompose[timesZmZb[uvSeries[#]]] & /@ {lg, rg}];
(* from the coefficient matrix of log u: gamma, and the list of all other entries *)
entry[c_, n_, l_] := c[[n + l + 4, n + 3]] (-2)^l;
inRange = Join @@ Table[{n, l}, {n, 0, order - 3}, {l, 0, order - 3 - n, 2}];
gammaOf[c_, n_, l_] := 2 entry[c, n, l]/a0[n, l];
onlyDoubleTwists[c_] := Module[{d = c}, Do[d[[p[[1]] + p[[2]] + 4, p[[1]] + 3]] = 0; d[[p[[1]] + 3, p[[1]] + p[[2]] + 4]] = 0, {p, inRange}]; Union[Flatten[d]] === {0} && c === -Transpose[c]];
(* a^(1) from the part without log u, after subtracting a0 gamma/2 d/dn of the blocks *)
aOne[{lg_, rg_}] := rg - decompose[Transpose[dkMat] . lg . kMat + Transpose[kMat] . lg . dkMat];
dGamma[f_, n_, l_] := D[f[x, l], x] /. x -> n;
sigma2 = (xx + 2/3)^2 + (yy + 2/3)^2 + (xx + yy + 4/3)^2; sigma3 = (xx + 2/3)^3 + (yy + 2/3)^3 - (xx + yy + 4/3)^3;

(* G_short of the appendix: (z - zb) G/((1-z)^2 (1-zb)^2) as a double series *)
rR[0, 1] = 4 (z^3 (zb - 6) (zb - 1)^2 - 8 z^2 (zb - 1)^2 zb + z (zb (zb (13 zb - 8) - 46) + 36) - 6 (zb^3 - 6 zb + 4))/(z zb);
rR[0, 2] = 8 (z - 1)^2 (2 z zb^4 - z zb^3 + 4 z zb^2 - 18 z zb + 12 z - 3 zb^4 + 18 zb^2 - 12 zb)/(z^2 zb (zb - z));
rR[0, 3] = -96 (z - 1)^2 (zb - 1)^2/(z^2 zb^2);
rR[1, 1] = -4 (z - 1) (zb - 1) (17 z zb - 18 z - 18 zb + 36)/(z zb);
rR[1, 2] = 8 (z - 1)^2 (zb - 1) (4 z zb^2 + 9 z zb - 18 z - 9 zb^2 + 18 zb)/(z^2 zb (zb - z));
rR[1, 3] = -144 (z - 1)^2 (zb - 1)^2/(z^2 zb^2);
swap[e_] := e /. {z -> zb, zb -> z};
inv2 = Table[j + 1, {j, 0, order + 2}]; lgs = Table[-Sum[(j - i + 1)/i, {i, 1, j}], {j, 0, order + 2}];      (* 1/(1-z)^2 and log(1-z)/(1-z)^2 *)
product2[e_, f_, g_] := Module[{c = CoefficientList[Expand[Cancel[Together[e z^2 zb^2 (z - zb)]]], {z, zb}], m = order + 3},
   Table[Sum[c[[i, j]] f[[a - i + 1]] g[[b - j + 1]], {i, Min[a, Length[c]]}, {j, Min[b, Length[c[[1]]]]}], {a, m}, {b, m}]];
gShort[i_] := gShort[i] = product2[rR[i, 1], inv2, inv2] + product2[rR[i, 2], lgs, inv2] + product2[swap[rR[i, 2]], inv2, lgs] + product2[rR[i, 3], lgs, lgs];

section["1. Order N^0"];
report["G_short^(0) is regular at z = 0 and zb = 0", Union[Flatten[gShort[0][[;; 2]]]] === {0}];
c0 = decompose[gShort[0][[3 ;;, 3 ;;]]];
report["it contains exactly the double-trace operators n >= 0, l = 0, 2, 4, ...", onlyDoubleTwists[c0]];
report["the coefficients are the printed a^(0)_(n,l)", And @@ (entry[c0, Sequence @@ #] == a0 @@ # & /@ inRange), ToString[Length[inRange]] <> " operators"];

section["2. The supergravity solution"];
c1 = 4 gShort[1][[3 ;;, 3 ;;]];       (* 1/c = 4/N^2 + ... *)
smallU = 16 (1 - v^2 + 2 v Log[v])/(1 - v)^3/v /. v -> 1 - w;
report["the term 16 u v (1 - v^2 + 2 v log v)/(1-v)^3 of G_short^(1)", Module[{s = CoefficientList[Normal[Series[smallU, {w, 0, order + 1}]], w]},
    timesZmZb[uvSeries[{{0}, s}]][[;; , 2]] === c1[[;; , 2]] && Union[c1[[;; , 1]]] === {0}], "coefficient of 1/N^2: G_short^(1) here is 4 times the 1/c term of the appendix"];
{lgS, rgS} = sugraPieces; rgS = rgS + decompose[c1];
report["-16 u^2 v^2 Dbar_2422 + G_short^(1) contains only double-trace operators", onlyDoubleTwists[lgS] && onlyDoubleTwists[aOne[{lgS, rgS}]]];
report["the anomalous dimensions are the printed gamma^sugra", And @@ (gammaOf[lgS, Sequence @@ #] == gammaSugra @@ # & /@ inRange)];
report["a^(1) = 1/2 d/dn (a^(0) gamma) for supergravity", Module[{c = aOne[{lgS, rgS}]},
    And @@ (Simplify[entry[c, Sequence @@ #] - (da0 @@ # gammaSugra @@ # + a0 @@ # dGamma[gammaSugra, Sequence @@ #])/2] === 0 & /@ inRange)]];
report["gamma = -16, -4, -48/25 for n = 0, l = 0, 2, 4", gammaSugra[0, #] & /@ {0, 2, 4} === {-16, -4, -48/25}];
report["limits: -2 n^3/(l+1) for n >> l, and -4 n^4/l^2 for l >> n >> 1", Limit[gammaSugra[n, l]/n^3, n -> Infinity] === -2/(l + 1) && Limit[Limit[gammaSugra[n, l] l^2, l -> Infinity]/n^4, n -> Infinity] === -4];

section["3. The truncated solutions"];
spinRange[c_] := Max[Prepend[Last /@ Select[inRange, entry[c, Sequence @@ #] =!= 0 &], -1]];
gammaL0[n_] := -(1 + n)^2 (2 + n)^2 (3 + n)^3 (4 + n)^2 (5 + n)^2/(960 (5 + 2 n) (7 + 2 n));
report["u^2 v^2 Dbar_4444 contains only spin 0", onlyDoubleTwists[contact[1][[1]]] && spinRange[contact[1][[1]]] === 0];
norm0 = gammaOf[contact[1][[1]], 0, 0]/gammaL0[0];
report["its anomalous dimensions are proportional to the printed gamma_(n,0)", And @@ Table[gammaOf[contact[1][[1]], n, 0] == norm0 gammaL0[n], {n, 0, order - 3}], "factor " <> ToString[norm0, InputForm]];
solutions = {1, sigma2, sigma3, sigma2^2, sigma2 sigma3, sigma3^2}; spins = {0, 2, 2, 4, 4, 4};
report["sigma_2^p sigma_3^q contains the spins 0, 2, ..., 2(p+q)", And @@ MapThread[onlyDoubleTwists[contact[#1][[1]]] && spinRange[contact[#1][[1]]] === #2 &, {solutions, spins}]];
(* closed forms: gamma Product_i (4 N^2 - (2i+1)^2) / N is a polynomial in N^2, with N = n + 3 + l/2 *)
closed[p_, l_] := closed[p, l] = Module[{f, den, pts, k = 5}, den[nn_] := Product[4 nn^2 - (2 i + 1)^2, {i, 0, k - 1}]/nn;
    pts = Table[With[{nn = n + 3 + l/2}, {nn^2, gammaOf[contact[p][[1]], n, l] den[nn]}], {n, 0, order - 3 - l}];
    f = Expand[InterpolatingPolynomial[pts, nsq]]; {Factor[(f/den[Sqrt[nsq]] // PowerExpand) /. nsq -> (var + 3 + l/2)^2 // PowerExpand], Exponent[f, nsq] < Length[pts] - 2}];
growth[f_] := Exponent[Numerator[Together[f]], var] - Exponent[Denominator[Together[f]], var];
report["gamma_(n,l) is a rational function of n for each solution", And @@ Flatten@MapThread[Table[closed[#1, l][[2]], {l, 0, #2, 2}] &, {solutions[[;; 4]], spins[[;; 4]]}],
  "sigma_2, l = 2: " <> ToString[closed[sigma2, 2][[1]] /. var -> Global`n, InputForm]];
report["a^(1) = 1/2 d/dn (a^(0) gamma) for all of them", And @@ MapThread[Function[{p, s}, Module[{c = aOne[contact[p]]}, onlyDoubleTwists[c] &&
      And @@ Flatten@Table[Simplify[entry[c, n, l] - (da0[n, l] closed[p, l][[1]] + a0[n, l] D[closed[p, l][[1]], var] /. var -> n)/2] === 0, {l, 0, s, 2}, {n, 0, order - 3 - l}]]], {solutions[[;; 4]], spins[[;; 4]]}]];
report["large n: gamma ~ n^(4p+6q+9)", Table[growth[closed[p, 0][[1]]], {p, solutions[[;; 4]]}] === {9, 13, 15, 17}];
report["leading twist: gamma_(0,0) = -16 - 9/7 alpha_00 - 16/7 alpha_10, gamma_(0,2) = -4 - 20/11 alpha_10",
  Table[gammaOf[contact[p][[1]], 0, l], {p, {1, sigma2}}, {l, {0, 2}}] == {{-9/7, 0}, {-16/7, -20/11}}, ToString[Table[gammaOf[contact[p][[1]], 0, l], {p, {1, sigma2}}, {l, {0, 2}}], InputForm]];

section["4. The equations for the anomalous dimensions"];
residueI[m_, mp_] := residueI[m, mp] = If[mp < 2, 0, -Gamma[2 m]/Gamma[m]^2 Sum[(-1)^i Binomial[m - 3, i] Pochhammer[m, j]^2/j!^2 Pochhammer[-mp, mp - 2 - i - j]^2/Pochhammer[-2 mp, mp - 2 - i - j]/(mp - 2 - i - j)!, {i, 0, mp - 2}, {j, 0, mp - 2 - i}]];
equation[p_, q_, f_, lMax_] := Sum[If[p - 3 - l >= 0, 2^-l f[p - 3 - l, l] residueI[p - l, q], 0] - If[p >= 2, 2^-l f[p - 2, l] residueI[p + l + 2, q], 0]
     + If[q >= 2, 2^-l f[q - 2, l] residueI[q + l + 2, p], 0] - If[q - 3 - l >= 0, 2^-l f[q - 3 - l, l] residueI[q - l, p], 0], {l, 0, lMax, 2}];
report["the solutions satisfy the printed equations with the contour integrals I(m,m')", And @@ MapThread[Function[{s, lMax}, And @@ Flatten@Table[
      equation[p, q, (a0[#1, #2] closed[s, #2][[1]] /. var -> #1) &, lMax] == 0, {p, 1, 7}, {q, 1, p}]], {solutions[[;; 4]], spins[[;; 4]]}]];
countSolutions[lMax_] := Module[{pm = 9 + lMax, vars, eqs}, vars = Join @@ Table[xi[n, l], {n, 0, pm - 2}, {l, 0, lMax, 2}];
   eqs = Join @@ Table[equation[p, q, If[#1 <= pm - 2, xi[##], 0] &, lMax], {p, 1, pm}, {q, 1, p - 1}]; Length[vars] - MatrixRank[Normal[CoefficientArrays[eqs, vars][[2]]]]];
report["the number of solutions up to spin L is (L+2)(L+4)/8", And @@ Table[countSolutions[lm] === (lm + 2) (lm + 4)/8, {lm, 0, If[nmax > 8, 6, 4], 2}]];

section["5. Mellin amplitudes"];
m0[x_, y_] := x^2 (1 + x)^2 y^2 (1 + y)^2/((1 - x - y)^2 (x + y)^2);
gammas[x_, y_] := Gamma[x]^2 Gamma[y]^2 Gamma[2 - x - y]^2;
base[x_, y_] := {x + 2, x + 2, y + 2, y + 2, -x - y, -x - y};
(* Dbar_(d1 d2 d3 d4) = double integral of the product of these six Gamma functions with u^-x v^-y *)
dArgs[{d1_, d2_, d3_, d4_}, x_, y_] := {x, x + (d3 + d4 - d1 - d2)/2, y, y + (d1 + d4 - d2 - d3)/2, d2 - x - y, (d1 + d2 + d3 - d4)/2 - x - y};
ratio[a_, b_] := With[{k = Expand[a - b]}, If[k >= 0, Pochhammer[b, k], 1/Pochhammer[b + k, -k]]];
poly[d_, a_, b_] := Factor[Times @@ MapThread[ratio, {dArgs[d, xx + a, yy + b], base[xx, yy]}]];      (* u^a v^b Dbar_d relative to u^2 v^2 Dbar_4444 *)
report["Dbar_2222 has Mellin amplitude 1, and u^2 v^2 Dbar_4444 has the printed M^(0)", poly[{4, 4, 4, 4}, 2, 2] === 1 &&
   dArgs[{2, 2, 2, 2}, xx, yy] === {xx, xx, yy, yy, 2 - xx - yy, 2 - xx - yy} && FullSimplify[(Times @@ Gamma[base[x, y]])/gammas[x, y] - m0[x, y]] === 0];
quadrature[f_, cx_, cy_] := With[{h = 1/16, r = 6}, h^2/(2 Pi)^2 Total[f[N[cx] + I #1, N[cy] + I #2] & @@@ Tuples[N[Range[-r, r, h]], 2]]];
mellin[d_, u_, v_, cx_, cy_] := Re@quadrature[(Times @@ Gamma[dArgs[d, #1, #2]]) u^-#1 v^-#2 &, cx, cy];
(* the integral over t_1, ..., t_4 with the printed prefactors, for four points in the plane; the overall scale and t_1 are integrated exactly,
   the other two by the trapezoidal rule in log t *)
pos = {{0, 0}, {13, 2}/10, {21, 14}/10, {4, 17}/10}; xsq[i_, j_] := N@Total[(pos[[i]] - pos[[j]])^2];
uP = xsq[1, 2] xsq[3, 4]/xsq[1, 3]/xsq[2, 4]; vP = xsq[1, 4] xsq[2, 3]/xsq[1, 3]/xsq[2, 4];
direct[d_] := Module[{sg = Total[d]/2, qa, qb, int, h = 1/4, t2, t3}, {t2, t3} = Transpose[Exp[N[Tuples[Range[-24, 24, h], 2]]]];
   qa = t2 t3 xsq[2, 3] + t2 xsq[2, 4] + t3 xsq[3, 4]; qb = t2 xsq[1, 2] + t3 xsq[1, 3] + xsq[1, 4];
   int = Gamma[sg]/2 Beta[d[[1]], sg - d[[1]]] h^2 Total[t2^d[[2]] t3^d[[3]] qb^-d[[1]] qa^(d[[1]] - sg)];
   2 int xsq[1, 3]^d[[1]] xsq[2, 4]^d[[2]] (xsq[1, 4]/xsq[1, 3]/xsq[3, 4])^((d[[1]] - d[[3]])/2) (xsq[1, 3]/xsq[1, 4]/xsq[3, 4])^((d[[2]] - d[[4]])/2)];
report["the definition of Dbar as an integral agrees with its Mellin form", And @@ (closeQ[direct[#[[1]]], mellin[#[[1]], uP, vP, #[[2]], #[[3]]], 10^-7] & /@ {{{2, 2, 2, 2}, .6, .6}, {{4, 4, 4, 4}, 1.2, 1.2}, {{2, 4, 2, 2}, 1.3, 1.3}, {{5, 6, 5, 6}, 1.5, 1.5}})];
zP = z /. First@NSolve[{z zb == uP, (1 - z) (1 - zb) == vP}, {z, zb}]; zbP = Conjugate[zP];
report["Dbar_1111 is the printed box function", closeQ[mellin[{1, 1, 1, 1}, uP, vP, .3, .3], (2 PolyLog[2, zP] - 2 PolyLog[2, zbP] + Log[zP zbP] Log[(1 - zP)/(1 - zbP)])/(zP - zbP), 10^-7]];
report["the two symmetries of Dbar, for general Delta_i", Module[{d = {d1, d2, d3, d4}, sum = (d1 + d2 + d3 + d4)/2, s}, s[l_] := Sort[Expand[l]];
    s[dArgs[d, x, y]] === s[dArgs[d[[{3, 2, 1, 4}]], y, x]] && s[dArgs[d, x, y]] === s[dArgs[d[[{2, 1, 3, 4}]], x, sum - d4 - x - y]]]];
report["-16 u^2 v^2 Dbar_2422 has the printed P^(sugra), also in the variables s, t, u", Module[{p = 16/((xx + 1) (yy + 1) (1 + xx + yy))},
    Together[-16 poly[{2, 4, 2, 2}, 2, 2] - p] === 0 && Together[p + 16/((s + 1/3) (t + 1/3) (r + 1/3)) /. {s -> xx + 2/3, t -> -4/3 - xx - yy, r -> yy + 2/3}] === 0]];
fit[p_] := Module[{sol = SolveAlways[p == f1 + f2 sigma2 + f3 sigma3, {xx, yy}]}, If[sol === {}, $Failed, {f1, f2, f3} /. First[sol]]];
fits = {fit[poly[{5, 5, 5, 5}, 2, 2] + poly[{5, 5, 5, 5}, 3, 2] + poly[{5, 5, 5, 5}, 2, 3]],
   fit[poly[{5, 6, 5, 6}, 2, 2] + poly[{6, 5, 6, 5}, 2, 2] + poly[{6, 6, 5, 5}, 4, 2] + poly[{5, 5, 6, 6}, 3, 2] + poly[{5, 6, 6, 5}, 2, 4] + poly[{6, 5, 5, 6}, 2, 3]]};
report["A^(2)_0 and A^(2)_2 are independent combinations of 1, sigma_2 and sigma_3", FreeQ[fits, $Failed] && MatrixRank[Append[fits, {1, 0, 0}]] === 3, "coefficients " <> ToString[fits, InputForm]];
sym2Factor = Gamma[-2 - x - y]^2 Gamma[4 + y]^2/(Gamma[y]^2 Gamma[2 - x - y]^2);
report["both symmetries of the Mellin amplitudes", And @@ Table[Module[{mm}, mm[a_, b_] := m0[a, b] (p /. {xx -> a, yy -> b}); Simplify[mm[x, y] - mm[y, x]] === 0 && FullSimplify[sym2Factor mm[x, -2 - x - y] - mm[x, y]] === 0],
    {p, Append[solutions[[;; 4]], 16/((xx + 1) (yy + 1) (1 + xx + yy))]}]];
symmetricCount[l_] := Module[{mons = Join @@ Table[xx^i yy^j, {i, 0, l}, {j, 0, l}], conditions},      (* p(x,y) - p(y,x) = 0 and p(x,y) - p(x,-2-x-y) = 0 *)
   conditions[m_] := Flatten[PadRight[CoefficientList[#, {xx, yy}, {2 l + 1, l + 1}], {2 l + 1, l + 1}] & /@ {m - (m /. {xx -> yy, yy -> xx}), Expand[m - (m /. yy -> -2 - xx - yy)]}];
   Length[mons] - MatrixRank[conditions /@ mons]];
report["symmetric polynomials of degree L in y at fixed x: (L+2)(L+4)/8 of them", symmetricCount /@ {0, 2, 4} === {1, 3, 6} && Exponent[sigma3, yy] === 2 && Exponent[sigma3 /. {xx -> r xx, yy -> r yy}, r] === 3, "sigma_3 has total degree 3 but contributes at spin 2"];
report["the contour must have Re(x+y) < 0 for these amplitudes", Module[{f = m0[#1, #2] gammas[#1, #2] uP^-#1 vP^-#2 &, ref = uP^2 vP^2 mellin[{4, 4, 4, 4}, uP, vP, 1.2, 1.2]},
    closeQ[Re@quadrature[f, -.7, -.7], ref, 10^-6] && ! closeQ[Re@quadrature[f, .2, .2], ref, 10^-1]], "with small positive real parts, as the paper says, the pole at x + y = 0 is on the wrong side"];
(* superconformal blocks at the leading pole x = -tau/2 *)
blockPoly[l_, tau_] := Module[{a = 2 + tau/2, len = 14, q, f, g, lhs, eq}, q[t_] := Sum[qq[i] t^i, {i, 0, l}];
   f = Table[kc[a, j], {j, 0, len}]; g = f; lhs = qq[0] f; Do[g = theta[g]; lhs = Take[lhs, Length[g]] + qq[i] g, {i, l}];
   eq = lhs - Table[kc[a + l, j - l], {j, 0, Length[lhs] - 1}]; Sum[qq[i] tt^i, {i, 0, l}] /. First[Solve[Thread[eq == 0], Array[qq, l + 1, 0]]]];
report["Mellin form of the superconformal blocks: the factor, and P taken at (x, y+2)", And @@ Flatten@Table[Module[{p = blockPoly[l, tau], x0 = -tau/2, q}, (* p(theta), theta <-> y for the ordinary block and y + 2 for v^2 times it *)
      q = p /. tt -> yy + 2; Expand[q - (q /. yy -> -2 - x0 - yy)] === 0 && (Expand[p - (p /. tt -> -2 - x0 - tt)] =!= 0)], {l, {2, 4}}, {tau, {4, 5, 6}}] &&
   FullSimplify[(Gamma[y + 2] Gamma[-x - y])^2/(Gamma[y] Gamma[2 - x - y])^2 - y^2 (1 + y)^2/((x + y - 1)^2 (x + y)^2)] === 0, "with P(x, y) as printed, the symmetry y -> -2-x-y would fail for l = 2, 4"];

section["6. Large n, the gap scale and flat space"];
report["Mellin amplitudes scale with rho^(4+2p+3q), so gamma ~ n^(2s+1)", And @@ Flatten@Table[Module[{lead = Limit[m0[r x, r y] ((sigma2^p sigma3^q) /. {xx -> r x, yy -> r y})/r^(4 + 2 p + 3 q), r -> Infinity]},
      FreeQ[Simplify[lead/(x^4 y^4/(x + y)^4 (x^2 + x y + y^2)^p (x y (x + y))^q)], x | y] && 2 (4 + 2 p + 3 q) + 1 === 4 p + 6 q + 9], {p, 0, 2}, {q, 0, 2}]];
logA0[n_, l_] := (-7 - l) Log[2] + Log[Pi (1 + l) (6 + l + 2 n)] + LogGamma[3 + n] + LogGamma[4 + l + n] - LogGamma[5/2 + n] - LogGamma[7/2 + l + n];     (* log(16^n a^(0)) *)
report["a^(0) ~ (1+l)/2^l n^2/16^n, and a^(1),sugra ~ n^5/(2^l 16^n)", Module[{big = N[10^7, 50], r0, r1}, r0[l_] := Exp[N[logA0[big, l] - 2 Log[big], 40]] 2^l/(1 + l);
    r1[l_] := With[{ld = N[(logA0[big + 1, l] - logA0[big - 1, l])/2 - Log[16], 40]}, r0[l] (1 + l) (ld gammaSugra[big, l] + dGamma[gammaSugra, big, l])/2/big^3];
    closeQ[r0[0], r0[4], 10^-5] && closeQ[r0[0], Pi/64, 10^-5] && closeQ[r1[0], r1[4], 10^-5]], "a^(0) tends to Pi/64 times this, a^(1) to a positive constant times this"];
report["powers of the gap: 1/gap^6 and 1/gap^10, gap < N^(1/(4+2p+3q)), instantons give N^(1/4)", {9 - 3, 13 - 3} === {growth[closed[1, 0][[1]]], growth[closed[sigma2, 0][[1]]]} - growth[gammaSugra[var, 0]] &&
   And @@ MapThread[2/(growth[closed[#1, 0][[1]]] - 1) === 1/(4 + #2) &, {solutions[[;; 4]], {0, 2, 3, 4}}] && (g /. First[Solve[-2 - 6 g == -7/2, g]]) === 1/4];
report["the forward limit 16/(s^2 t) + alpha_00 + 2 alpha_10 s^2", Module[{amp = -16/(s t r) + al00 + al10 (s^2 + t^2 + r^2) + al01 (s^3 + t^3 + r^3) /. r -> -s - t},
    Simplify[Normal[Series[amp, {t, 0, 0}]] - 16/(s^2 t) + 16/s^3 - al00 - 2 al10 s^2] === 0], "the finite part also contains -16/s^3 from the exchange term"];

Print["\nSummary: ", passed, " passed, ", failed, " failed   (", Round[AbsoluteTime[] - start], " s)"];
End[];
If[Global`runAsScript, Exit[If[Check14104717`failed == 0, 0, 1]]];
