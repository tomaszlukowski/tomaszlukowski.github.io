(* ::Package:: *)
(* SPDX-License-Identifier: MIT -- Copyright (c) 2026 Tomasz Lukowski *)

(* =====================================================================
   Checks for arXiv:1502.07707
   L. F. Alday, A. Bissi, T. Lukowski,
   "Large spin systematics in CFT"

   Command line:  wolframscript -file check_1502.07707.wl
                  wolframscript -file check_1502.07707.wl 20
   Notebook:      Get["check_1502.07707.wl"]
                  maxOrder = 20; Get["check_1502.07707.wl"]

   maxOrder (8, 12, 20 or 30, default 12) is the order in 1 - v to which sums over spin are compared.
   ===================================================================== *)

Global`runAsScript = Length[$ScriptCommandLine] > 0 &&
  StringEndsQ[First[$ScriptCommandLine], "check_1502.07707.wl"];
If[Global`runAsScript && Length[$ScriptCommandLine] > 1,
  Global`maxOrder = If[StringMatchQ[$ScriptCommandLine[[2]], DigitCharacter ..],
    ToExpression[$ScriptCommandLine[[2]]], $Failed]];
If[! ValueQ[Global`maxOrder], Global`maxOrder = 12];

Begin["Check150207707`"];

nmax = Global`maxOrder;
If[! MemberQ[{8, 12, 20, 30}, nmax], Print["maxOrder must be 8, 12, 20 or 30."];
  If[Global`runAsScript, Exit[2], Abort[]]];
start = AbsoluteTime[];
passed = 0; failed = 0;
section[t_] := Print["\n", t];
report[name_, ok_, detail_: ""] := (
  If[TrueQ[ok], passed++, failed++];
  Print[If[TrueQ[ok], "  PASS  ", "  FAIL  "], name];
  If[detail =!= "", Print["          ", detail]]);
Print["arXiv:1502.07707  -  checks"];

closeQ[a_, b_, eps_] := Abs[a/b - 1] < eps;
blockF[h_, w_] := Hypergeometric2F1[h, h, 2 h, w];
section["1. Conformal blocks and the Casimir operator"];
(* the Casimir equation of four-dimensional blocks for equal external dimensions, in z and zb *)
casimir4[f_] := Module[{dz}, dz[g_, z_] := z^2 (1 - z) D[g, z, z] - z^2 D[g, z];
   dz[f, z] + dz[f, zb] + 2 z zb/(z - zb) ((1 - z) D[f, z] - (1 - zb) D[f, zb])];
kPrinted[beta_, z_] := z^(beta/2 + 1) blockF[beta/2, z];
gPrinted[delta_, l_] := (-1)^l/(z - zb) (kPrinted[delta + l, z] kPrinted[delta - l - 2, zb] - kPrinted[delta + l, zb] kPrinted[delta - l - 2, z]);
residual[f_, delta_, l_] := Module[{pt = {z -> 13/100, zb -> 31/100}, e = (delta (delta - 4) + l (l + 2))/2}, Abs[N[casimir4[f]/f /. pt, 30]/e - 1]];
report["the 4d blocks solve the Casimir equation, if u^((Delta-l)/2) is counted once", And @@ (residual[gPrinted @@ #, Sequence @@ #] < 10^-20 && residual[(z zb)^((#[[1]] - #[[2]])/2) gPrinted @@ #, Sequence @@ #] > 10^-3 & /@ {{23/5, 2}, {7, 4}, {31/10, 0}}),
  "the printed k_beta already contains this factor"];
dOp[f_] := (1 - v)^2 D[f, v] - u (1 - v) D[f, u] + v (1 - v)^2 D[f, v, v] + v u^2 D[f, u, u] - 2 u v (1 - v) D[f, u, v];
collinear[l_, tw_] := u^(tw/2) (1 - v)^l blockF[l + tw/2, 1 - v];      (* tw = tau_0 + gamma *)
report["D f = J^2 f with J^2 = (2l+tau_0+gamma)(2l+tau_0+gamma-2)/4", And @@ Table[Abs[N[dOp[collinear @@ p]/collinear @@ p /. {u -> 2/7, v -> 3/8}, 30] - (2 p[[1]] + p[[2]]) (2 p[[1]] + p[[2]] - 2)/4] < 10^-20, {p, {{0, 23/10}, {3, 2}, {4, 17/5}, {7, 41/10}}}]];
report["the hypergeometric function as the printed integral over t", And @@ Table[closeQ[Gamma[2 h]/Gamma[h]^2 NIntegrate[(t (1 - t))^(h - 1)/(1 - t (1 - v))^h /. v -> 1/7, {t, 0, 1}, WorkingPrecision -> 25], blockF[h, 6/7], 10^-12], {h, {23/10, 5}}]];
(* all sums over spin as power series in w = 1 - v *)
ord = nmax;
fc[h_, j_] := Pochhammer[h, j]^2/Pochhammer[2 h, j]/j!;
spinSum[a_, h_, step_: 2] := Table[Sum[a[l] fc[h[l], m - l], {l, 0, m, step}], {m, 0, ord}];
series[f_] := CoefficientList[Normal[Series[f /. v -> 1 - w, {w, 0, ord}]] + w^(ord + 1), w][[;; ord + 1]];
aTree[l_, t0_] := 2 Gamma[l + t0/2]^2 Gamma[l + t0 - 1]/(Gamma[l + 1] Gamma[t0/2]^2 Gamma[2 l + t0 - 1]);
report["the tree-level coefficients sum to v^(-tau_0/2) + 1", And @@ Table[spinSum[aTree[#, t0] &, # + t0/2 &] === series[v^(-t0/2) + 1], {t0, {2, 4, 6}}], "tau_0 = 2, 4, 6, through order " <> ToString[ord] <> " in 1 - v"];

section["2. Reciprocity from the small v expansion"];
(* numerical sum with gamma = g log J^2; good = True uses a-hat = 1/(1 - sqrt(1+4J^2)/(4J) gamma'(J)), False uses a-hat = 1 *)
prefactor[l_, t0_] := Exp[Log[2] + 2 LogGamma[l + t0/2] + LogGamma[l + t0 - 1] - LogGamma[l + 1] - 2 LogGamma[t0/2] - LogGamma[2 l + t0 - 1]];
hypLarge[h_, v_] := Block[{q = Sqrt[v]}, (4/(1 + q)^2)^h Hypergeometric2F1[1/2, h, h + 1/2, ((1 - q)/(1 + q))^2]];     (* quadratic transformation of 2F1(h,h,2h,1-v) *)
report["quadratic transformation used in the sums", closeQ[hypLarge[N[37/5, 30], 1/50], blockF[37/5, N[49/50, 30]], 10^-20]];
reciprocitySum[v_, uu_, g_, t0_, good_, shift_] := Module[{tot = 0., l = 0, gam, jj, term = 1., s = shift/2, lmax = 16/Sqrt[v]},
   Do[gam = 0.; Do[jj = (l + s + gam/2) (l + s - 1 + gam/2); gam = g Log[jj], {12}];
     term = prefactor[l + gam/2, t0] If[good, 1/(1 - Sqrt[1 + 4 jj]/(4 Sqrt[jj]) 2 g/Sqrt[jj]), 1] uu^(gam/2) (1 - v)^l hypLarge[l + t0/2 + gam/2, v]; tot += term, {l, 2, lmax, 2}]; v^(t0/2) tot];
limitValue[v_, uu_, g_, t0_] := v^(-g Log[uu]/2) Gamma[(t0 + g Log[uu])/2]^2/Gamma[t0/2]^2;      (* 4/Gamma^2 Integral u^(gamma/2) j^(tau_0-1) K_0(2j) *)
report["the K_0 integral of the leading term", closeQ[NIntegrate[4 j^(3 + 2/5) BesselK[0, 2 j], {j, 0, Infinity}], Gamma[(4 + 2/5)/2]^2, 10^-7]];
(* fit v^(tau_0/2) h = limit + c Sqrt[v] + v (...) + ...; returns c divided by the size -(g/Gamma^2) Gamma((tau_0-1+g log u)/2)^2 predicted for a-hat = 1 *)
Off[General::munfl];
halfPower[uu_, g_, t0_, good_, shift_] := Module[{vs = N[4^-Range[2, 6, 1/2]], p = g Log[uu], data, basis},
   data = (reciprocitySum[#, uu, g, t0, good, shift] - limitValue[#, uu, g, t0]) #^(p/2) & /@ vs;
   basis = Join[{Sqrt[#], #, #^(3/2)}, #^(t0/2) {1, Log[#], Log[#]^2, #^(p/2)}] & /@ vs; basis = Transpose[DeleteDuplicates[Transpose[basis]]];
   First[LeastSquares[basis, data]]/(-g Gamma[(t0 - 1 + p)/2]^2/Gamma[t0/2]^2)];

cases = {{0.5, 0.2, 2}, {0.5, 0.2, 4}};
report["with the rescaled OPE coefficients of the paper no half-integer power of v appears", And @@ (Abs[halfPower[Sequence @@ #, True, #[[3]]]] < 0.04 & /@ cases), "gamma = 0.2 log J^2, u = 1/2, tau_0 = 2 and 4, sums over spin fitted numerically"];
report["for a-hat = 1 it appears with the coefficient of the printed second term", Abs[halfPower[0.5, 0.2, 2, False, 2] - 1] < 0.04];
report["the Casimir must be (l+tau_0/2+gamma/2)(l+tau_0/2-1+gamma/2) for tau_0 = 4", Abs[halfPower[0.5, 0.2, 4, True, 2]] > 0.3, "the change of variables printed with (l+gamma/2)(l+1+gamma/2) is the case tau_0 = 2"];
(* the constraints: gamma(J) = p0 + p2/J^2 + ..., a-hat = q0 + q1/J + ..., p' = d p/d log J, y = 1/J *)
gammaJ = p0[lj] + p2[lj] y^2 + p4[lj] y^4; dJ[f_] := y D[f, lj] - y^2 D[f, y];
evenJ = e0[lj] + e2[lj] y^2 + e4[lj] y^4;
aHatJ = Normal[Series[evenJ/(1 - Sqrt[1 + 4/y^2] y/4 dJ[gammaJ]), {y, 0, 4}, Assumptions -> y > 0]];
qs = Table[Coefficient[aHatJ, y, i], {i, 0, 3}];
report["p_1 = p_3 = 0, q_1 = q_0 p_0'/2 and the printed q_3 follow from the two statements", Simplify[qs[[2]] - qs[[1]] p0'[lj]/2] === 0 &&
   Simplify[qs[[4]] - (-p2[lj] qs[[1]] + (qs[[1]] + 8 qs[[3]]) p0'[lj]/16 + qs[[1]] p2'[lj]/2)] === 0, "the primes are derivatives with respect to log J"];
report["1 - sqrt(1+4J^2)/(4J) gamma'(J) = 2/(2 + gamma'(l))", Module[{jj, gl, g1, dgdJ}, jj = Sqrt[(l + gl/2) (l + 1 + gl/2)]; dgdJ = g1/((D[jj, l] + D[jj, gl] g1)); Simplify[1 - Sqrt[1 + 4 jj^2]/(4 jj) dgdJ - 2/(2 + g1), l > 0 && gl > 0] === 0]];

(* formal series in x = 1/M, M = l + 1/2, and lg = log M + EulerGamma, for even l *)
xOrd = 16; prec = 110;
cut[e_] := Module[{p = Expand[e]}, Sum[Expand[Coefficient[p, x, i]] x^i, {i, 0, xOrd}]];
mul[a_, b_] := cut[a b];
back[e_] := back[e] = cut[Normal[Series[e /. {x -> x/(1 - x), lg -> lg + Log[1 - x]}, {x, 0, xOrd}]]];
dM[e_] := cut[-x^2 D[e, x] + x D[e, lg]];
invPow[a_] := cut[Normal[Series[(x/(1 - x/2))^a, {x, 0, xOrd}]]];     (* 1/l^a *)
harmonic[l_, {a_}] := Sum[Sign[a]^m/m^Abs[a], {m, l}];
harmonicValue[a_List, l0_] := Module[{s = ConstantArray[N[1, prec], l0]}, Do[s = Accumulate[Table[N[Sign[b]^m/m^Abs[b], prec], {m, l0}] s], {b, Reverse[a]}]; s[[-1]]];
asym[{}] = 1;
asym[a_List] := asym[a] = Module[{alt = Times @@ Sign[a] < 0, sgn, rhs, deg, basis, cs, ans, eqs, sol, c0, l0 = 600},
   rhs = mul[invPow[Abs[a[[1]]]], asym[Rest[a]]]; sgn = If[a[[1]] < 0, 1, -1]; deg = If[a[[1]] == 1, 1, 0] + Exponent[asym[Rest[a]], lg] /. -Infinity -> 0;
   (* f(l) = const + (+-1)^l g(l), with g(l) - (+-1) g(l-1) = rhs *)
   basis = DeleteCases[Flatten[Table[lg^i x^j, {i, 0, deg}, {j, 0, xOrd - 1}]], If[sgn == -1, 1, Null]];
   cs = Array[cc, Length[basis]]; ans = cs . basis;
   eqs = Flatten[CoefficientList[cut[ans + sgn back1[ans, basis, cs] - rhs] + 0, {x, lg}, {xOrd, deg + 2}]];
   sol = LinearSolve @@ ({#[[2]], -#[[1]]} &[CoefficientArrays[eqs, cs]] // Normal); ans = basis . sol;
   c0 = harmonicValue[a, l0] - (ans /. {x -> 1/(l0 + N[1/2, prec]), lg -> Log[l0 + N[1/2, prec]] + EulerGamma}); ans + c0];
back1[ans_, basis_, cs_] := cs . (back /@ basis);

section["3. N = 4 SYM to two loops"];
report["asymptotic series of the harmonic sums against direct sums at l = 200", And @@ Table[Abs[(asym[a] /. {x -> 2/401, lg -> Log[N[401/2, prec]] + EulerGamma}) - harmonicValue[a, 200]] < 10^-24, {a, {{1}, {2}, {3}, {4}, {-2}, {-3}, {-4}, {-2, 1}, {-3, 1}, {-2, 2}, {1, 3}}}]];
s[a__] := asym[{a}]; z2 = N[Zeta[2], prec]; z3 = N[Zeta[3], prec];
twoLoopGamma[c_] := cut[-c s[-3] - 2 s[-2] s[1] - 2 s[1] s[2] - s[3] + 2 s[-2, 1]];        (* c = 2 as printed, c = 1 is the known result *)
gam1 = 2 s[1]; gam2 = twoLoopGamma[1];
ah1 = -s[2]; ah2 = cut[5/2 s[-4] + s[-2]^2 + 2 s[-3] s[1] + z2 s[1]^2 + s[-2] s[2] + s[2]^2 + 2 s[1] s[3] + 5/2 s[4] - 2 s[-3, 1] - s[-2, 2] - 2 s[1, 3] + 3 z3 s[1]];
oddPart[e_, max_: 8] := Max[Abs[N[Flatten[Table[CoefficientList[Coefficient[e, x, i], lg], {i, 1, max, 2}]]]]];     (* even in M is the same as even in J, since J^2 = M^2 - 1/4 *)
f1 = gam1; f2[g2_] := cut[g2 - gam1 dM[gam1]/2];
report["gamma as a function of l + gamma/2 has only even powers of 1/J, one and two loops", oddPart[f1] < 10^-20 && oddPart[f2[gam2]] < 10^-20, "with S_(-3) once in gamma_2; largest odd coefficient " <> ToString[N[oddPart[f2[gam2]], 3], InputForm]];
report["with -2 S_(-3) as printed the relation fails", oddPart[f2[twoLoopGamma[2]]] > 0.1];
ratio1 = cut[ah1 - dM[gam1]/2]; ratio2[a2_] := cut[a2 - ah1 dM[gam1]/2 - dM[gam2]/2 + dM[gam1]^2/4 - gam1 dM[ratio1]/2];
report["a-hat/(2 + gamma'(l)) has only even powers of 1/J, one and two loops", oddPart[ratio1] < 10^-20 && oddPart[ratio2[ah2]] < 10^-20, "largest odd coefficient through 1/J^7: " <> ToString[N[oddPart[ratio2[ah2]], 3], InputForm]];
report["a-hat alone does not have this property", oddPart[ah1] > 0.1];
val[l_][a__] := Module[{r = ConstantArray[1, l]}, Do[r = Accumulate[Table[Sign[b]^m/m^Abs[b], {m, l}] r], {b, Reverse[{a}]}]; r[[-1]]];
gammaAt[l_, c_] := With[{h = val[l]}, {2 h[1], -c h[-3] - 2 h[-2] h[1] - 2 h[1] h[2] - h[3] + 2 h[-2, 1]}];
aAt[l_] := With[{h = val[l]}, {-h[2], 5/2 h[-4] + h[-2]^2 + 2 h[-3] h[1] + Zeta[2] h[1]^2 + h[-2] h[2] + h[2]^2 + 2 h[1] h[3] + 5/2 h[4] - 2 h[-3, 1] - h[-2, 2] - 2 h[1, 3] + 3 Zeta[3] h[1]}];
report["Konishi multiplet (l = 2): gamma = 3 lambda - 3 lambda^2", gammaAt[2, 1] === {3, -3}, "with -2 S_(-3): " <> ToString[gammaAt[2, 2], InputForm]];
opeSeries[l_] := Module[{gs = gammaAt[l, 1], as = aAt[l], g}, g = lam gs[[1]] + lam^2 gs[[2]];
   FullSimplify[CoefficientList[Normal[Series[2 Gamma[l + 1 + g/2]^2/Gamma[2 l + 1 + g] (1 + lam as[[1]] + lam^2 as[[2]]), {lam, 0, 2}]], lam]]];
report["its OPE coefficient is 1/3 - lambda + (7 + 3 zeta_3)/2 lambda^2", FullSimplify[opeSeries[2] - {1/3, -1, (7 + 3 Zeta[3])/2}] === {0, 0, 0}];
(* one loop: the sum over all spins is fixed by the small-u limit of the box function (log u log v + 2 Li2(1-v))/(1-v) *)
oneLoopLog = spinSum[aTree[#, 2] val[Max[#, 1]][1] Boole[# > 0] &, # + 1 &];                      (* coefficient of log u: a gamma_1/2 *)
dhc[h_, j_] := fc[h, j] (2 (HarmonicNumber[h + j - 1] - HarmonicNumber[h - 1]) - 2 (HarmonicNumber[2 h + j - 1] - HarmonicNumber[2 h - 1]));
oneLoopRest = Table[Sum[If[l == 0, 0, Module[{h1 = HarmonicNumber[l], h2 = HarmonicNumber[l, 2]}, aTree[l, 2] (h1 dhc[l + 1, m - l] + fc[l + 1, m - l] (-h2 + h1 (2 HarmonicNumber[l] - 2 HarmonicNumber[2 l])))]], {l, 0, m, 2}], {m, 0, ord}];
quotient = Module[{lo = series[Log[v]/(1 - v)], c}, Normal[Series[(oneLoopLog . w^Range[0, ord])/(lo . w^Range[0, ord]), {w, 0, ord - 1}]]];
report["one loop, all spins: gamma_1 and a-hat_1 reproduce the box function", Module[{li = series[2 PolyLog[2, 1 - v]/(1 - v)]}, 
    CoefficientList[Normal[Series[quotient (li . w^Range[0, ord]), {w, 0, ord - 1}]], w] === Take[oneLoopRest, ord]]];
(* two loops: the same sum from the two-loop correlator, 2 Sum(ladders) + (1+u+v)/2 box^2; ladder functions of Usyukina and Davydychev *)
ladder[k_, a_, b_] := Module[{lm = Sqrt[(1 - a - b)^2 - 4 a b], rho}, rho = 2/(1 - a - b + lm);
   -1/(k! lm) Sum[(-1)^j j! Log[b/a]^(2 k - j)/((j - k)! (2 k - j)!) (PolyLog[j, -1/(rho a)] - PolyLog[j, -rho b]), {j, k, 2 k}]];
twoLoopCorrelator[uu_, vv_] := Re[2 (ladder[2, uu, vv] + ladder[2, 1/uu, vv/uu]/uu + ladder[2, uu/vv, 1/vv]/vv) + (1 + uu + vv)/2 ladder[1, uu, vv]^2]/8 (1 - vv)^2/vv;
logFit[vv_] := Module[{us = N[10^-{30, 32, 34}, 60]}, LinearSolve[Table[{1, Log[q], Log[q]^2}, {q, us}], twoLoopCorrelator[#, vv] & /@ us]];
twoLoopSpinSum[c_, vv_] := Module[{f, h = 10^-10, f0, f1, f2, gs, as}, f[l_, e_] := N[2 Gamma[l + 1 + e]^2/Gamma[2 l + 1 + 2 e], 50] Hypergeometric2F1[l + 1 + e, l + 1 + e, 2 l + 2 + 2 e, N[1 - vv, 50]];
   Sum[gs = N[gammaAt[l, c], 50]; as = N[aAt[l], 50]; f0 = f[l, 0]; f1 = (f[l, h] - f[l, -h])/(2 h); f2 = (f[l, h] - 2 f0 + f[l, -h])/h^2;
     (1 - vv)^l {f0 as[[2]] + f1 (gs[[2]] + as[[1]] gs[[1]])/2 + f2 gs[[1]]^2/8, f0 (gs[[2]] + as[[1]] gs[[1]])/2 + f1 gs[[1]]^2/4, f0 gs[[1]]^2/8}, {l, 2, 40, 2}]];
report["two loops, all spins: gamma_2 and a-hat_2 reproduce the two-loop correlator", Module[{d = logFit[N[2/3, 60]]}, Max[Abs[twoLoopSpinSum[1, 2/3] - d]] < 10^-14 && Abs[(twoLoopSpinSum[2, 2/3] - d)[[2]]] > 10^-3],
  "terms with log^2 u, log u and 1; the printed -2 S_(-3) fails here too"];
report["the superconformal shift Delta -> Delta + 4 and l -> l + 2 change J^2 in the same way", Expand[((2 l + g) (2 l + 2 + g)/4 /. l -> l + 2) - (2 l + 4 + g) (2 l + 6 + g)/4] === 0];
(* twist three: gamma = 4 S_1 g^2 - 2 (S_3 + 2 S_1 S_2) g^4 with argument l/2; J^2 = (l+3/2+gamma/2)(l+1/2+gamma/2), so M = l + 1 = 2 (l/2 + 1/2) *)
report["twist three, two loops: only even powers of 1/J", oddPart[4 s[1]] < 10^-20 && oddPart[cut[-2 s[3] - 4 s[1] s[2] - 4 s[1] dM[4 s[1]]/4]] < 10^-20 && Expand[(2 l + 3 + g) (2 l + 1 + g)/4 - (l + 3/2 + g/2) (l + 1/2 + g/2)] === 0,
  "gamma_1 = 4 S_1(l/2), gamma_2 = -2 S_3(l/2) - 4 S_1(l/2) S_2(l/2) from the literature"];

section["4. Large-N gravity duals and O(N) models"];
j02[l_, d_] := (l + d) (l + d - 1);
report["2-2 dilaton scattering: 1/((l+1)(l+6)) = 1/(J_0^2 - 6)", Expand[j02[l, 4] - 6 - (l + 1) (l + 6)] === 0];
report["O(N) at order epsilon^2: 1/(l(l+1)) = 1/J_0^2, and the stress tensor has gamma = 0", Expand[j02[l, 1] - l (l + 1)] === 0 &&
   Simplify[2 (n + 2)/(4 (n + 8)^2) - 3 (n + 2)/(n + 8)^2/6] === 0, "with gamma_sigma = epsilon^2 (N+2)/(4 (N+8)^2)"];
report["large N, symmetric traceless: (d+2l-4)(d+2l-2) = 4 J_0^2", Expand[(d + 2 l - 4) (d + 2 l - 2) - 4 j02[l, (d - 2)/2]] === 0];
singlet[c_, l_, d_] := 8/((d + 2 l - 4) (d + 2 l - 2)) ((d + l - 2) (l - 1) - Gamma[d + 1] Gamma[l + 1]/(c (d - 1) Gamma[d + l - 3]));      (* in units of gamma_sigma; the paper has c = 4 *)
report["large N, singlet: conservation of the stress tensor needs 2(d-1) in the denominator", FullSimplify[singlet[2, 2, d]] === 0 && FullSimplify[singlet[4, 2, d]] =!= 0, "the paper prints 4(d-1), which gives gamma = " <> ToString[FullSimplify[singlet[4, 2, d]], InputForm] <> " gamma_sigma for l = 2"];
report["it then agrees with the epsilon expansion at large N", FullSimplify[singlet[2, l, 4] - 2 + 12/(l (l + 1))] === 0 && Limit[3 (n + 2)/(n + 8)^2/((n + 2)/(4 (n + 8)^2)), n -> Infinity] === 12];
firstSeries = Series[8 (d + l - 2) (l - 1)/((d + 2 l - 4) (d + 2 l - 2)) - 2 /. l -> 1/y, {y, 0, 5}];
report["the first series in 1/l", Simplify[Normal[firstSeries] - d (2 - d)/2 (y^2 + (3 - d) y^3 + (7 + 3/4 d (d - 6)) y^4 + (3 - d) (d^2 - 6 d + 10)/2 y^5)] === 0, "the paper prints (d-3)(d^2-6d+10) for 1/l^5, without the factor -1/2"];
report["it is proportional to 1/J_0^2", Simplify[8 (d + l - 2) (l - 1)/((d + 2 l - 4) (d + 2 l - 2)) - 2 - d (2 - d)/2/j02[l, (d - 2)/2]] === 0];
report["the second series: 1/l^(d-2) (1 - (d-3)(d-2)/(2l) + ...)", And @@ Table[Module[{q = Series[1/y^(dd - 2) 4/((dd + 2/y - 4) (dd + 2/y - 2)) Gamma[1/y + 1]/Gamma[dd + 1/y - 3], {y, 0, 1}, Assumptions -> y > 0]}, Simplify[Normal[q] - (1 - (dd - 3) (dd - 2)/2 y)] === 0], {dd, {3, 5, 6, 7}}],
  "normalised to 1; its coefficient is -Gamma(d+1)/(d-1), twice the printed one"];
report["in terms of J_0 it is 1/J_0^(d-2) times even powers", Module[{m = Sqrt[1 + 4 jj]/2}, FullSimplify[(m /. jj -> j02[l, (d - 2)/2]) - (l + (d - 3)/2), l > 0 && d > 3] === 0 &&
     FullSimplify[{(2 m + 5 - d)/2, (2 m - 3 + d)/2} /. jj -> (l + (d - 3)/2)^2 - 1/4, l > 0 && d > 3] === {l + 1, l + d - 3}] &&
   And @@ Table[With[{q = Function[mm, N[mm^(dd - 4) Exp[LogGamma[mm + (5 - dd)/2] - LogGamma[mm + (dd - 3)/2]], 60]]}, (* even in M: f(M) has no 1/M, 1/M^3 term *)
       Max[Abs[Module[{ms = 400 Range[8], c}, c = LinearSolve[Table[N[mm^-i, 60], {mm, ms}, {i, 0, 7}], q /@ ms]; {c[[2]]/10^-15, c[[4]]/10^-8}]]] < 1], {dd, {7/2, 5, 23/5}}]];

section["5. Appendices: fermions, vectors, a complex scalar"];
scalar = u (1/v + 1); fermion = u (1/v^2 - 1/v - 1 + v); vector = u (1/v^3 - 2/v^2 + 1/v + 1 - 2 v + v^2);
dFermion = Expand[Simplify[dOp[scalar]]]; dVector = Expand[Simplify[dOp[dOp[scalar]]/4 - dOp[scalar]/2]];
report["D (u h_0^scalar) = u h_0^fermion", Simplify[dFermion - fermion] === 0];
report["(D^2/4 - D/2) (u h_0^scalar) = u (1/v^3 - 2/v^2 + 1/v + 1 - 2 v + v^2)", Simplify[dVector - vector] === 0, "the paper prints u (1/v^3 - 2/v^2 - 1/v - 1 + v) for h_0^vector"];
aS[l_] := 2 Gamma[l + 1]^2 Gamma[l + 1]/(Gamma[l + 1] Gamma[2 l + 1]); aF[l_] := Gamma[l + 1] Gamma[l + 2]/Gamma[2 l]; aV[l_] := (l - 1) Gamma[l + 1] Gamma[l + 3]/(4 Gamma[2 l]);
report["the printed fermion and vector coefficients are J^2 and J^4/4 - J^2/2 times the scalar ones", FullSimplify[aF[l]/aS[l] - l (l + 1)] === 0 && FullSimplify[aV[l]/aS[l] - (l^2 (l + 1)^2/4 - l (l + 1)/2)] === 0];
report["and they sum to these functions of v", spinSum[If[# == 0, 0, aF[#]] &, # + 1 &] === series[dFermion/u] && spinSum[If[# == 0, 0, aV[#]] &, # + 1 &] === series[dVector/u]];
report["complex scalar: a_l = (-1)^l (l!)^2/(2l)! gives u/v", spinSum[#!^2/(2 #)! &, # + 1 &, 1] === series[1/v]];
report["gluodynamics: psi(l+3) + psi(l-1) is even in 1/J", FullSimplify[(PolyGamma[mm + 5/2] + PolyGamma[mm - 3/2] - 2 PolyGamma[mm + 1/2]) - (-1/(mm^2 - 1/4) - 3/(mm^2 - 9/4))] === 0, "psi(l+3) + psi(l-1) = 2 psi(l+1) - 1/J^2 - 3/(J^2-2)"];

Print["\nSummary: ", passed, " passed, ", failed, " failed   (", Round[AbsoluteTime[] - start], " s)"];
End[];
If[Global`runAsScript, Exit[If[Check150207707`failed == 0, 0, 1]]];
