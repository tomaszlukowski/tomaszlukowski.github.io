(* ::Package:: *)
(* SPDX-License-Identifier: MIT -- Copyright (c) 2026 Tomasz Lukowski *)

(* =====================================================================
   Checks for arXiv:0708.2208
   R. A. Janik, T. Lukowski,
   "Wrapping interactions at strong coupling: the giant magnon"

   Command line:  wolframscript -file check_0708.2208.wl
                  wolframscript -file check_0708.2208.wl 1.3     (another p)
   Notebook:      Get["check_0708.2208.wl"]
                  pValue = 13/10; Get["check_0708.2208.wl"]

   The momentum p must satisfy 0 < p < Pi. Default: p = 11/10.
   Conventions follow the paper: g^2 = lambda/(8 Pi^2), gB = g/Sqrt[2].
   ===================================================================== *)

(* True only when started with "wolframscript -file" *)
Global`runAsScript = Length[$ScriptCommandLine] > 0 &&
  StringEndsQ[First[$ScriptCommandLine], "check_0708.2208.wl"];
If[Global`runAsScript && Length[$ScriptCommandLine] > 1,
  Global`pValue = If[StringMatchQ[$ScriptCommandLine[[2]], NumberString],
    ToExpression[$ScriptCommandLine[[2]]], $Failed]];
If[! ValueQ[Global`pValue], Global`pValue = 11/10];

Begin["Check07082208`"];

prec = 60;
p0 = SetPrecision[Rationalize[Global`pValue, 0], prec];
If[! TrueQ[0 < p0 < Pi], Print["p must be a number with 0 < p < Pi."]; If[Global`runAsScript, Exit[2], Abort[]]];

passed = 0; failed = 0;
section[t_] := Print["\n", t];
report[name_, ok_, detail_: ""] := (
  If[TrueQ[ok], passed++, failed++];
  Print[If[TrueQ[ok], "  PASS  ", "  FAIL  "], name];
  If[detail =!= "", Print["          ", detail]]);
num[x_] := Which[x == 0, "0",
  10^-4 < Abs[x] < 10^7, ToString[NumberForm[x, 10], OutputForm],
  True, ToString[NumberForm[x/10.^Floor[Log10[Abs[x]]], 4], OutputForm] <>
    "e" <> ToString[Floor[Log10[Abs[x]]]]];
show[z_] := Module[{w = N[z], re, im},
  re = Chop[Re[w], 10^-8 Abs[w]]; im = Chop[Im[w], 10^-8 Abs[w]];
  Which[im == 0, num[re], re == 0, num[im] <> " I",
    True, num[re] <> If[im < 0, " - ", " + "] <> num[Abs[im]] <> " I"]];
(* numerical comparison, relative to the size of the expected value *)
compare[name_, val_, exp_, tol_] := report[name,
  TrueQ[Abs[val - exp] <= tol Max[Abs[exp], 10^-30]],
  "computed " <> show[val] <> "   paper " <> show[exp]];
symbolic[name_, diff_] := report[name, TrueQ[diff === 0]];

(* ---------- exact kinematics at finite g ---------- *)
eps[g_, p_] := Sqrt[1 + 8 g^2 Sin[p/2]^2];
xpm[g_, p_, sgn_] := (1 + eps[g, p])/(Sqrt[8] g Sin[p/2]) Exp[sgn I p/2];
(* bound-state pole: xq^- = xp^+, and xq^+ solves the constraint,
   choosing the root that stays close to xp^+ *)
pole[g_, p_] := Module[{xpp, xpmn, c, roots},
  xpp = xpm[g, p, 1]; xpmn = xpm[g, p, -1];
  c = xpp + 1/xpp + I Sqrt[2]/g;
  roots = {(c + Sqrt[c^2 - 4])/2, (c - Sqrt[c^2 - 4])/2};
  <|"pp" -> xpp, "pm" -> xpmn, "qm" -> xpp,
    "qp" -> First[SortBy[roots, N[Abs[# - xpp (1 + 1/(Sqrt[2] g Sin[p/2]))]] &]]|>];

gBig = SetPrecision[10^14, prec];       (* "strong coupling" for closed forms *)
k0 = pole[gBig, p0]; s0 = Sin[p0/2];
qs0 = -I Log[k0["qp"]/k0["qm"]];

Print["arXiv:0708.2208  -  checks at p = ", show[p0]];

(* ===================================================================== *)
section["1. Kinematics at the bound-state pole"];

symbolic["x^+ and x^- solve the constraint equation",
  Simplify[(xpm[g, p, 1] + 1/xpm[g, p, 1] - xpm[g, p, -1] - 1/xpm[g, p, -1] -
      I Sqrt[2]/g) /. Sin[p/2] -> (Exp[I p/2] - Exp[-I p/2])/(2 I), g > 0]];
symbolic["E = Sqrt[2] g i (x^- - x^+) - 1 reproduces the dispersion relation",
  Simplify[(Sqrt[2] g I (xpm[g, p, -1] - xpm[g, p, 1]) - 1 - eps[g, p]) /.
      Sin[p/2] -> (Exp[I p/2] - Exp[-I p/2])/(2 I), g > 0]];
compare["x_q^+ = e^(ip/2) (1 + 3/(Sqrt[8] g sin(p/2)) + ...)",
  Sqrt[8] gBig s0 (k0["qp"] Exp[-I p0/2] - 1), 3, 10^-10];
compare["pole momentum q* = -i/(Sqrt[2] g sin(p/2)), times g",
  gBig qs0, -I/(Sqrt[2] s0), 10^-10];
epsq = Sqrt[2] gBig I (k0["qm"] - k0["qp"]) - 1;
compare["energy at the pole: -i cot(p/2)", epsq, -I Cot[p0/2], 10^-10];
dE[g_, p_, e_] := 2 g^2 Sin[p]/e;
compare["kinematic factor 1 - eps'(p)/eps'(q*) = sin^2(p/2)",
  1 - dE[gBig, p0, eps[gBig, p0]]/dE[gBig, qs0, epsq], s0^2, 10^-10];
split = pc /. FindRoot[
   eps[10^8, p0] - eps[10^8, pc] + Sqrt[1 + 8 10^16 Sin[(p0 - pc)/2]^2],
   {pc, p0 + (1 + 1/50) I/(Sqrt[2] 10^8 s0)}, WorkingPrecision -> 50];
compare["on-shell splitting p_c = p + 2 Pi i/(Sqrt[lambda] sin(p/2)), Im part times g",
  10^8 Im[split], 1/(Sqrt[2] s0), 10^-6];
(* implicit differentiation of the constraint and of E(x^+,x^-), with q = i E *)
dxm = With[{ratio = (1 - 1/k0["qm"]^2)/(1 - 1/k0["qp"]^2)},
   1/(I Sqrt[2] gBig I (1 - ratio))];
compare["Appendix A: dx_q^-/dq = (i/4) e^(-ip/2) (1 - e^(ip))^2",
  dxm, I/4 Exp[-I p0/2] (1 - Exp[I p0])^2, 10^-10];

(* ===================================================================== *)
section["2. Generalised F-term: relativistic limit"];
(* eps(p) = Sqrt[1+p^2]; at the pole q = Sinh[th], qs = i Cosh[th], eps(qs) = i Sinh[th] *)
symbolic["measure and prefactor reduce to cosh(th - th_p)/cosh(th_p)",
  Simplify[TrigExpand[
    Cosh[th] (1 - Tanh[tp]/(I Cosh[th]/(I Sinh[th]))) - Cosh[th - tp]/Cosh[tp]]]];

(* ===================================================================== *)
section["3. Residue of the S-matrix at the pole (without dressing factor)"];
{xqp, xqm, xpp, xpmn} = {k0["qp"], k0["qm"], k0["pp"], k0["pm"]};
phq = Sqrt[xpp/xpmn]; php = Sqrt[xqm/xqp];
(* each coefficient multiplied by (x_q^- - x_p^+), which cancels the pole *)
A1 = -(xpmn - xqp) phq php;
A2 = (xqm - xqp) (xpmn - xpp) (xpmn - xqp)/(xqm xpmn - xqp xpp) phq php;
A6 = (xqp - xpp) php;
s0reg = 1/(xqp - xpmn) (1 - 1/(xqp xpmn))/(1 - 1/(xqm xpp));
resFull = s0reg (2 A1 + A2 + 2 A6)^2/dxm;
resBDS = s0reg (xpmn - xqp)^2/dxm;
compare["full su(2|2)^2 residue times g: 4 Sqrt[2] i e^(ip)/sin^3(p/2)",
  gBig resFull, 4 Sqrt[2] I Exp[I p0]/s0^3, 10^-10];
compare["BDS residue times g: Sqrt[2] i/sin^3(p/2)",
  gBig resBDS, Sqrt[2] I/s0^3, 10^-10];

(* ===================================================================== *)
section["4. Leading (AFS) part of the dressing factor"];
chiAFS[g_, x_, y_] := -g/Sqrt[2] (1/y - 1/x) (1 - (1 - x y) Log[1 - 1/(x y)]);
combine[f_, k_] := f[k["qm"], k["pm"]] - f[k["qp"], k["pm"]] + f[k["qp"], k["pp"]];
Module[{x = 13/10 Exp[I/2], y = 14/10 Exp[-I/3], t, chi0},
  t[a_, b_] := -Sum[N[1/(r (r - 1)) a^(1 - r) b^(-r), 30], {r, 2, 200}];
  chi0 = t[x, y] - t[y, x];
  compare["series over charges resums to the closed form",
   chi0, N[chiAFS[Sqrt[2], x, y], 30], 10^-15]];
sigAFS = Exp[2 I combine[chiAFS[gBig, #1, #2] &, k0]];
compare["sigma^2_AFS/g^2 = -(1/2) e^(-ip) sin^4(p/2)",
  sigAFS/gBig^2, -Exp[-I p0] s0^4/2, 10^-9];

(* ===================================================================== *)
section["5. One-loop (Hernandez-Lopez) part of the dressing factor"];
(* c^(1)_{r,s} summed exactly: 1/(r+s-2) is written as an integral over u *)
chit1[x_, y_, wp_: 30] := With[{z = 1/(x y)}, 1/Pi NIntegrate[
    2 u z/(1 - z u^2) ArcTanh[u/y], {u, 0, 1/2, 1},
    WorkingPrecision -> wp, PrecisionGoal -> 12, MaxRecursion -> 60]];
Module[{x = 13/10 Exp[I/2], y = 14/10 Exp[-I/3], ser},
  ser = Sum[N[2/Pi/((r + s - 2) (s - r)) x^(1 - r) y^(1 - s), 20],
    {r, 2, 110}, {s, r + 1, 111, 2}];
  compare["integral representation agrees with the double series",
   chit1[x, y], ser, 10^-10]];
gHL = SetPrecision[10^10, prec]; kHL = pole[gHL, p0];
sigHL = Exp[2 I combine[(chit1[#1, #2] - chit1[#2, #1]) &, kHL]];
compare["sigma^2_HL = 1/2", sigHL, 1/2, 10^-6];

(* ===================================================================== *)
section["6. Higher loops: chi^(n) for n >= 2"];
(* With s = r+2k+1 the Gamma-function ratios in c^(n)_{r,s} are polynomials in
   k and r, so the double series is a rational function of x and y. *)
chitn[n_, x_, y_, g_] := chitn[n, x, y, g] = Module[{poly, k, r, w = 1/y^2, z = 1/(x y), sk, sr, c},
   poly = Product[k + r - n/2 + 1 + j, {j, 0, n - 3}] *
     Product[k - n/2 + 2 + j, {j, 0, n - 3}];
   c = CoefficientList[Expand[poly], {k, r}];
   sk[i_] := If[i == 0, 1/(1 - w), PolyLog[-i, w]];
   sr[j_] := (PolyLog[-j, z] - z)/z;
   -Zeta[n]/((-2 Pi)^n Gamma[n - 1]) (Sqrt[2]/g)^(n - 1)/y *
     Sum[c[[i, j]] sk[i - 1] sr[j - 1], {i, Length[c]}, {j, Length[First[c]]}]];
chin[n_, x_, y_, g_] := chitn[n, x, y, g] - chitn[n, y, x, g];
chiPaper[n_, ab_] := I (-1)^(n/2) (n - 2)!/(2^(2 n - 2) Pi^n) Zeta[n]/ab^(n - 1);

Module[{x = 13/10 Exp[I/2], y = 14/10 Exp[-I/3], n = 4, c, ser},
  c[r_, s_] := (1 - (-1)^(r + s)) Zeta[n]/(2 (-2 Pi)^n Gamma[n - 1]) *
    Gamma[(s + r + n - 3)/2] Gamma[(s - r + n - 1)/2]/
     (Gamma[(s + r - n + 1)/2] Gamma[(s - r - n + 3)/2]);
  ser = -Sum[If[s - r - n + 3 <= 0 || s + r - n + 1 <= 0, 0,
      N[c[r, s] x^(1 - r) y^(1 - s), 20]], {r, 2, 160}, {s, r + 1, 161, 2}];
  compare["rational form agrees with the BHL/BES double series (n = 4)",
   N[chitn[n, x, y, Sqrt[2]], 20], ser, 10^-10]];
gN = SetPrecision[10^10, 400]; kN = pole[gN, SetPrecision[p0, 400]];
evens = {2, 4, 6, 8, 10, 12};
report["even n = 2,...,12: strong-coupling formula at a+b = 1/2 and a+b = 1",
  And @@ Flatten[Table[
    {Abs[chin[n, kN["qm"], kN["pm"], gN]/chiPaper[n, 1/2] - 1] < 10^-6,
     Abs[chin[n, kN["qp"], kN["pm"], gN]/chiPaper[n, 1] - 1] < 10^-6}, {n, evens}]],
  "largest relative deviation " <> show[N[Max[Table[
      {Abs[chin[n, kN["qm"], kN["pm"], gN]/chiPaper[n, 1/2] - 1],
       Abs[chin[n, kN["qp"], kN["pm"], gN]/chiPaper[n, 1] - 1]}, {n, evens}]]]] <>
    " at g = 10^10"];
report["odd n = 3,...,11: the contribution vanishes at strong coupling",
  And @@ Table[Abs[chin[n, kN["qm"], kN["pm"], gN]] <
      10^-6 Abs[chitn[n, kN["qm"], kN["pm"], gN]], {n, 3, 11, 2}]];
report["the term with (x_q^+, x_p^+) does not contribute for n = 2,...,12",
  And @@ Table[Abs[chin[n, kN["qp"], kN["pp"], gN]] < 10^-6, {n, 2, 12}]];

(* ===================================================================== *)
section["7. Borel resummation of all even loop orders"];
term[n_] := 2 I (chiPaper[2 n, 1/2] - chiPaper[2 n, 1]);
borelKernel = (2 - t/Sinh[t/2])/t^2;
report["Borel transform of the series is (2 - t/sinh(t/2))/t^2 (first 12 orders)",
  Table[Simplify[term[n]/(2 n - 2)!], {n, 1, 12}] ===
   Table[SeriesCoefficient[borelKernel, {t, 0, 2 n - 2}], {n, 1, 12}]];
borel = NIntegrate[borelKernel Exp[-t], {t, 0, 1, 10, 60, 300},
   WorkingPrecision -> 60, PrecisionGoal -> 32, MaxRecursion -> 30];
compare["exp of the Borel integral = 8/e^2, to 30 digits", Exp[borel], 8/E^2, 10^-30];
compare["Appendix D: analytic route via log(1 - e^(2 Pi i t))",
  Exp[-2/Pi NIntegrate[Arg[1 - Exp[2 Pi I t]]/t, {t, 1, 3/2, 2}, WorkingPrecision -> 30]],
  8/E^2, 10^-12];
Print["          the plain series is only asymptotic; its partial sums are"];
Print["          ", Table[show[Sum[N[term[n], 20], {n, 1, m}]], {m, {1, 5, 10, 15, 20}}],
  "   (Borel value ", show[borel], ")"];

(* ===================================================================== *)
section["8. The complete mu-term against the string result"];
(* everything except the exponential, divided by g *)
muPrefactor = -I (1 - dE[gBig, p0, eps[gBig, p0]]/dE[gBig, qs0, epsq]) *
   resFull sigAFS sigHL Exp[borel]/gBig;
compare["prefactor/g = -(8 Sqrt[2]/e^2) sin^3(p/2)", muPrefactor,
  -8 Sqrt[2]/E^2 s0^3, 10^-6];

(* ===================================================================== *)
section["9. Independent check of the string result (classical solution)"];
(* Rigid string on R x S^2 in conformal gauge: phi = Om tau + f(sigma - V tau).
   The energy, spin and opening angle are complete elliptic integrals.
   Units: string tension Sqrt[lambda]/(2 Pi) = 1. *)
charges[V_, Om_] := Module[{u0 = V^2/Om^2, u1 = 1/Om^2, A, m, K, Eu, Iu, c},
  A = 1 - u0; m = (u1 - u0)/A; c = 2 (1 - V^2)/Om;
  K = EllipticK[m]/Sqrt[A];                                (* <1>   *)
  Eu = K - Sqrt[A] EllipticE[m];                           (* <u>   *)
  Iu = EllipticPi[-(u1 - u0)/u0, m]/(u0 Sqrt[A]);          (* <1/u> *)
  {c K, c (Om^2 Eu - V^2 K)/(Om (1 - V^2)), c V (Iu - Om^2 K)/(Om (1 - V^2))}];
stringRatio[d_] := Module[{Om = 1 + SetPrecision[d, 80], pp = SetPrecision[p0, 80], v, EE, J, dphi},
  v = V /. FindRoot[charges[V, Om][[3]] == pp, {V, Cos[pp/2], Cos[pp/2] (1 + 10^-4)},
     WorkingPrecision -> 70, Evaluated -> False];
  {EE, J, dphi} = charges[v, Om];
  {J, (EE - J - 2 Sin[pp/2])/(-8/E^2 Sin[pp/2]^3 Exp[-J/Sin[pp/2]])}];
{Jval, ratio} = stringRatio[10^-14];
report["finite-J correction from the exact solution matches the formula",
  Abs[ratio - 1] < 10^-6,
  "exact/formula = " <> show[ratio] <> " at 2 Pi J/Sqrt[lambda] = " <> show[Jval]];

(* ===================================================================== *)
section["10. General a-gauges"];
expo = -I (epsq p0 - eps[gBig, p0] qs0);           (* coefficient of a, S-matrix *)
lenShift = -eps[gBig, p0]/(Sqrt[2] gBig s0);        (* coefficient of a, L = J + a E *)
compare["S-matrix factor: exponent/a = 2 - p cot(p/2)", expo, 2 - p0 Cot[p0/2], 10^-9];
compare["with L = J + a E only -p cot(p/2) remains", expo + lenShift, -p0 Cot[p0/2], 10^-9];

(* ===================================================================== *)
Print["\nSummary: ", passed, " passed, ", failed, " failed   (",
  Round[SessionTime[]], " s)"];
Global`checkResult = failed === 0;
End[];
If[Global`runAsScript, Exit[If[Global`checkResult, 0, 1]]];
