(* ::Package:: *)
(* SPDX-License-Identifier: MIT -- Copyright (c) 2026 Tomasz Lukowski *)

(* =====================================================================
   Checks for arXiv:1508.02391
   A. Bissi, T. Lukowski,
   "Revisiting N = 4 superconformal blocks"

   Command line:  wolframscript -file check_1508.02391.wl
                  wolframscript -file check_1508.02391.wl 3
   Notebook:      Get["check_1508.02391.wl"]
                  maxLabel = 3; Get["check_1508.02391.wl"]

   maxLabel (1, 2, 3 or 4, default 2) is the largest R-symmetry label n of the blocks that are tested.
   ===================================================================== *)

Global`runAsScript = Length[$ScriptCommandLine] > 0 &&
  StringEndsQ[First[$ScriptCommandLine], "check_1508.02391.wl"];
If[Global`runAsScript && Length[$ScriptCommandLine] > 1,
  Global`maxLabel = If[StringMatchQ[$ScriptCommandLine[[2]], DigitCharacter ..],
    ToExpression[$ScriptCommandLine[[2]]], $Failed]];
If[! ValueQ[Global`maxLabel], Global`maxLabel = 2];

Begin["Check150802391`"];

nmax = Global`maxLabel;
If[! MemberQ[{1, 2, 3, 4}, nmax], Print["maxLabel must be 1, 2, 3 or 4."];
  If[Global`runAsScript, Exit[2], Abort[]]];
start = AbsoluteTime[];
passed = 0; failed = 0;
section[t_] := Print["\n", t];
report[name_, ok_, detail_: ""] := (
  If[TrueQ[ok], passed++, failed++];
  Print[If[TrueQ[ok], "  PASS  ", "  FAIL  "], name];
  If[detail =!= "", Print["          ", detail]]);
Print["arXiv:1508.02391  -  checks"];

(* ---- superspace: a Grassmann polynomial is an association {sorted list of odd variables} -> coefficient ---- *)
clean[a_] := Select[Expand /@ a, # =!= 0 &];
gMul[a_, b_] := clean@Merge[Flatten[KeyValueMap[Function[{m1, c1}, KeyValueMap[Function[{m2, c2},
        If[IntersectingQ[m1, m2] || Length[m1] + Length[m2] > gMax, Nothing, <|Sort[Join[m1, m2]] -> Signature[Join[m1, m2]] c1 c2|>]], b]], a]], Total];
gAdd[l__] := clean@Merge[{l}, Total];
gScale[s_, a_] := clean[s # & /@ a];
odd[i_] := <|{i} -> 1|>; even[e_] := If[e === 0, <||>, <|{} -> e|>];
dOdd[i_, a_] := Association@KeyValueMap[If[MemberQ[#1, i], DeleteCases[#1, i] -> (-1)^(Position[#1, i][[1, 1]] - 1) #2, Nothing] &, a];
dEven[s_, a_] := clean[D[#, s] & /@ a];
gMax = 20;
(* coordinates of one point: x^(alpha alphadot), lambda^(alpha a'), pi^(a alphadot), y^(a a') *)
coords = Join[Table[{"x", i, j}, {i, 2}, {j, 2}], Table[{"l", i, j}, {i, 2}, {j, 2}], Table[{"p", i, j}, {i, 2}, {j, 2}], Table[{"y", i, j}, {i, 2}, {j, 2}]] // Flatten[#, 1] &;
el[c : {t_, i_, j_}] := If[t === "x" || t === "y", even[cv @@ c], odd[c]];
xx[i_, j_] := el[{"x", i, j}]; ll[i_, j_] := el[{"l", i, j}]; pp[i_, j_] := el[{"p", i, j}]; yy[i_, j_] := el[{"y", i, j}];
(* vector fields: coordinate -> component; term[coefficient, factors, coordinate] *)
field[terms_List] := Module[{r = <||>}, Do[r[t[[3]]] = gAdd[Lookup[r, Key[t[[3]]], <||>], gScale[t[[1]], Fold[gMul, <|{} -> 1|>, t[[2]]]]], {t, terms}]; Select[r, Length[#] > 0 &]];
s2[f_] := Flatten[Table[f[i], {i, 2}], 1]; s22[f_] := Flatten[Table[f[i, j], {i, 2}, {j, 2}], 2];
gen["L", a_, b_] := field[Join[s2[{{1, {xx[b, #]}, {"x", a, #}}} &], s2[{{1, {ll[b, #]}, {"l", a, #}}} &]]];
gen["P", a_, bd_] := field[{{1, {}, {"x", a, bd}}}];
gen["K", ad_, b_] := field[Join[s22[{{1, {xx[#1, ad], xx[b, #2]}, {"x", #1, #2}}} &], s22[{{1, {xx[#1, ad], ll[b, #2]}, {"l", #1, #2}}} &],
    s22[{{1, {pp[#1, ad], xx[b, #2]}, {"p", #1, #2}}} &], s22[{{1, {pp[#1, ad], ll[b, #2]}, {"y", #1, #2}}} &]]];
gen["Lb", ad_, bd_] := field[Join[s2[{{1, {xx[#, ad]}, {"x", #, bd}}} &], s2[{{1, {pp[#, ad]}, {"p", #, bd}}} &]]];
gen["R", a_, b_] := field[Join[s2[{{1, {yy[b, #]}, {"y", a, #}}} &], s2[{{1, {pp[b, #]}, {"p", a, #}}} &]]];
gen["P'", a_, ap_] := field[{{1, {}, {"y", a, ap}}}];
gen["K'", ap_, a_] := field[Join[s22[{{1, {yy[#1, ap], yy[a, #2]}, {"y", #1, #2}}} &], s22[{{1, {yy[#1, ap], pp[a, #2]}, {"p", #1, #2}}} &],
    s22[{{1, {ll[#1, ap], yy[a, #2]}, {"l", #1, #2}}} &], s22[{{1, {ll[#1, ap], pp[a, #2]}, {"x", #1, #2}}} &]]];
gen["Rb", ap_, bp_] := field[Join[s2[{{1, {yy[#, ap]}, {"y", #, bp}}} &], s2[{{1, {ll[#, ap]}, {"l", #, bp}}} &]]];
half = 1/2;
gen["D"] := field[Join[s22[{{1, {xx[##]}, {"x", ##}}} &], s22[{{half, {ll[##]}, {"l", ##}}} &], s22[{{half, {pp[##]}, {"p", ##}}} &]]];
gen["D'"] := field[Join[s22[{{1, {yy[##]}, {"y", ##}}} &], s22[{{half, {ll[##]}, {"l", ##}}} &], s22[{{half, {pp[##]}, {"p", ##}}} &]]];
gen["Q1", a_, b_] := field[Join[s2[{{1, {pp[b, #]}, {"x", a, #}}} &], s2[{{1, {yy[b, #]}, {"l", a, #}}} &]]];      (* Q_alpha^b *)
gen["Q2", a_, bp_] := field[{{1, {}, {"l", a, bp}}}];                                                             (* Q_(alpha b') *)
gen["Q3", a_, bd_] := field[{{1, {}, {"p", a, bd}}}];                                                             (* Q_(a betadot) *)
gen["Q4", ap_, bd_] := field[Join[s2[{{1, {ll[#, ap]}, {"x", #, bd}}} &], s2[{{-1, {yy[#, ap]}, {"p", #, bd}}} &]]];   (* Q^(a')_betadot *)
gen["S1", ad_, b_] := field[Join[s22[{{1, {xx[#1, ad], pp[b, #2]}, {"x", #1, #2}}} &], s22[{{1, {xx[#1, ad], yy[b, #2]}, {"l", #1, #2}}} &],
    s22[{{-1, {pp[#1, ad], pp[b, #2]}, {"p", #1, #2}}} &], s22[{{-1, {pp[#1, ad], yy[b, #2]}, {"y", #1, #2}}} &]]];   (* S^(alphadot b) *)
gen["S2", ad_, bp_] := field[Join[s2[{{1, {xx[#, ad]}, {"l", #, bp}}} &], s2[{{-1, {pp[#, ad]}, {"y", #, bp}}} &]]];   (* S^alphadot_(b') *)
gen["S3", a_, b_] := field[Join[s2[{{1, {xx[b, #]}, {"p", a, #}}} &], s2[{{1, {ll[b, #]}, {"y", a, #}}} &]]];          (* S_a^beta *)
gen["S4", ap_, b_] := field[Join[s22[{{1, {yy[#1, ap], ll[b, #2]}, {"y", #1, #2}}} &], s22[{{1, {yy[#1, ap], xx[b, #2]}, {"p", #1, #2}}} &],
    s22[{{-1, {ll[#1, ap], ll[b, #2]}, {"l", #1, #2}}} &], s22[{{-1, {ll[#1, ap], xx[b, #2]}, {"x", #1, #2}}} &]]];   (* S^(a' beta) *)
names = {"L", "P", "K", "Lb", "R", "P'", "K'", "Rb", "Q1", "Q2", "Q3", "Q4", "S1", "S2", "S3", "S4"};
parity[n_] := Boole[StringStartsQ[n, "Q" | "S"]];
act[v_, f_] := gAdd @@ Prepend[KeyValueMap[Function[{c, comp}, gMul[comp, If[MatchQ[c[[1]], "x" | "y"], dEven[cv @@ c, f], dOdd[c, f]]]], v], <||>];
bracket[v_, w_, sg_] := Select[Association@Table[c -> gAdd[act[v, Lookup[w, Key[c], <||>]], gScale[-(-1)^sg, act[w, Lookup[v, Key[c], <||>]]]], {c, coords}], Length[#] > 0 &];
evens = cv @@@ Select[coords, MatchQ[#[[1]], "x" | "y"] &];
vec[v_] := Association@Flatten[KeyValueMap[Function[{c, comp}, KeyValueMap[Function[{m, p}, ({c, m, #[[1]]} -> #[[2]]) & /@ CoefficientRules[p, evens]], comp]], v]];

section["1. The generators of psu(2,2|4)"];
gMax = 20;
all = Flatten[Table[{n, i, j}, {n, names}, {i, 2}, {j, 2}], 2]; fields = gen @@@ all; vecs = vec /@ fields;
super[i_, j_] := vec[bracket[fields[[i]], fields[[j]], parity[all[[i, 1]]] parity[all[[j, 1]]]]];
gBrackets = Table[If[j >= i, super[i, j], <||>], {i, 64}, {j, 64}];
keys = Union @@ (Keys /@ Join[vecs, Flatten[gBrackets]]); row[a_] := Lookup[a, keys, 0];
basis = row /@ vecs;
report["the 64 operators span 63 dimensions: gl(4|4) without its centre", MatrixRank[basis] === 63];
report["all graded commutators close", MatrixRank[Join[basis, DeleteDuplicates[row /@ Select[Flatten[gBrackets], Length[#] > 0 &]]]] === 63,
  "with d/dy in Rbar, y^(aa') d/dy^(aa') in D', and S_a^beta; the text has misprinted indices there"];
report["D and D' are half of tr L + tr Lbar and tr R + tr Rbar", row[vec[gen["D"]]] === (row[vec[gen["L", 1, 1]]] + row[vec[gen["L", 2, 2]]] + row[vec[gen["Lb", 1, 1]]] + row[vec[gen["Lb", 2, 2]]])/2 &&
   row[vec[gen["D'"]]] === (row[vec[gen["R", 1, 1]]] + row[vec[gen["R", 2, 2]]] + row[vec[gen["Rb", 1, 1]]] + row[vec[gen["Rb", 2, 2]]])/2];
(* the Casimir as a list of {coefficient, first generator, second generator}; fermionic[{s1,s2,s3,s4}] are the signs of the four commutators *)
pairs[s_, l_, r_] := Flatten[Table[{s, id[l, i, j], id[r, j, i]}, {i, 2}, {j, 2}], 1];
id[n_, i_, j_] := id[n, i, j] = First[FirstPosition[all, {n, i, j}]];
traces[s_, n_, m_] := Flatten[Table[{s, id[n, i, i], id[m, j, j]}, {i, 2}, {j, 2}], 1];
rotations[s_, n_, m_] := Join[pairs[s, n, n], traces[-s/2, n, n], pairs[s, m, m], traces[-s/2, m, m]];           (* traceless parts *)
dilatation[s_, n_, m_] := Join[traces[s/4, n, n], traces[s/4, n, m], traces[s/4, m, n], traces[s/4, m, m]];
bosonicX = Join[rotations[1, "L", "Lb"], dilatation[1, "L", "Lb"], pairs[-1, "P", "K"], pairs[-1, "K", "P"]];
bosonicY = Join[rotations[1, "R", "Rb"], dilatation[1, "R", "Rb"], pairs[-1, "P'", "K'"], pairs[-1, "K'", "P'"]];
negative[l_] := {-#[[1]], #[[2]], #[[3]]} & /@ l;
fermionic[{a_, b_, c_, d_}] := Join[pairs[a, "Q1", "S3"], pairs[-a, "S3", "Q1"], pairs[b, "Q2", "S4"], pairs[-b, "S4", "Q2"], pairs[c, "S1", "Q3"], pairs[-c, "Q3", "S1"], pairs[d, "S2", "Q4"], pairs[-d, "Q4", "S2"]];
casimir[signs_] := Join[bosonicX, negative[bosonicY], fermionic[signs]];
pivots = Flatten[Position[#, 1, 1, 1] & /@ Select[RowReduce[Transpose[basis]], Max[Abs[#]] > 0 &]];
bt = Transpose[basis[[pivots]]]; pinv = Inverse[Transpose[bt] . bt] . Transpose[bt]; cb = pinv . row[#] & /@ vecs;
adjoint[j_] := adjoint[j] = Table[pinv . row[super[j, i]], {i, 64}];
variation[j_, terms_] := Sum[t[[1]] (Outer[Times, adjoint[j][[t[[2]]]], cb[[t[[3]]]]] + (-1)^(parity[all[[j, 1]]] parity[all[[t[[2]], 1]]]) Outer[Times, cb[[t[[2]]]], adjoint[j][[t[[3]]]]]), {t, terms}];
invariantQ[terms_] := And @@ Table[Max[Abs[variation[id @@ g, terms]]] === 0, {g, {{"Q2", 1, 1}, {"Q3", 2, 1}, {"S1", 1, 2}, {"S4", 2, 1}}}];
printedSigns = {1, 1, -1, -1}; correctSigns = {1, -1, -1, -1};
report["the quadratic Casimir commutes with the generators", invariantQ[casimir[correctSigns]], "checked with four odd generators, which generate the rest; sign -1 in front of [Q_(alpha b'), S^(b' alpha)]"];
report["with the printed sign +1 it does not", ! invariantQ[casimir[printedSigns]]];

(* ---- blocks and operators in the variables z, zb, al, alb ---- *)
hyp[a_, b_, c_, x_?NumericQ] := Hypergeometric2F1[a, b, c, x];      (* kept unevaluated for symbolic x *)
kp[beta_, x_] := hyp[(beta - p12)/2, (beta + p34)/2, beta, x];
gBos[delta_, l_] := ((-z/2)^l z kp[delta + l, z] kp[delta - l - 2, zb] - (-zb/2)^l zb kp[delta + l, zb] kp[delta - l - 2, z])/(z - zb);
hLong[delta_, l_] := (z zb)^((delta - l)/2) gBos[delta + 4, l];
jac[i_, a_] := JacobiP[i, (p12 - p34)/2, (-p12 - p34)/2, 2/a - 1];
yLong[n_, m_] := (jac[n + 1, al] jac[m, alb] - jac[m, al] jac[n + 1, alb])/(2/al - 2/alb) (al alb)^(p34/2 - 2);
vand = (z - al) (z - alb) (zb - al) (zb - alb);
toZ[f_] := f /. {u -> z zb, v -> (1 - z) (1 - zb)};
(* derivatives with respect to u and v of a function of z, zb *)
dU[f_, z_, zb_] := ((1 - z) D[f, z] - (1 - zb) D[f, zb])/(zb - z);
dV[f_, z_, zb_] := (z D[f, z] - zb D[f, zb])/(zb - z);
homogeneous[f_, z_, zb_] := Module[{u = z zb, v = (1 - z) (1 - zb), fu = dU[f, z, zb], fv = dV[f, z, zb]},      (* (1/2) C_x as printed *)
   -((1 - v)^2 - u (1 + v)) dV[v fv, z, zb] - (1 - u + v) u dU[u fu, z, zb] + 2 (1 + u - v) u v dU[fv, z, zb] + 4 u fu];
inhomogeneous[f_, z_, zb_, a_, b_] := Module[{u = z zb, v = (1 - z) (1 - zb), fu = dU[f, z, zb], fv = dV[f, z, zb]},
   (a - b) ((1 + u - v) (u fu + v fv) - (1 - u - v) fv) + a b/2 (1 + u - v) f];
cFer[f_] := (4 z (z - 1) (z (al + alb) - 2 al alb)/((z - al) (z - alb)) D[f, z] + 4 zb (zb - 1) (zb (al + alb) - 2 al alb)/((zb - al) (zb - alb)) D[f, zb]
   - 4 al (al - 1) (al (z + zb) - 2 z zb)/((al - z) (al - zb)) D[f, al] - 4 alb (alb - 1) (alb (z + zb) - 2 z zb)/((alb - z) (alb - zb)) D[f, alb]);
at = {z -> 23/100, zb -> 41/100, al -> 13/10, alb -> 21/10};
value[e_, p_] := N[e /. p /. at, 40];
kappa[delta_, l_, {r1_, q_, r2_}] := (delta + 4) delta + l (l + 2) - r1 (r1 + 2)/2 - r2 (r2 + 2)/2 - (2 q + r1 + r2)^2/4 - 2 (2 q + r1 + r2);

(* ---- two points: fields[1] + fields[2] acting on invariant functions of X_1, X_2 in the frame X_3 = 0, X_4 = infinity ---- *)
z0 = 1/4; zb0 = 2/5; al0 = 4/3; alb0 = 13/6;
simil = {{2, 1}, {1, 3}}; simil2 = {{1, 2}, {-1, 3}};
base1 = <|"x" -> {{3, 1}, {1, 2}}, "y" -> {{1, 2}, {3, 1}}/2|>;
base2 = <|"x" -> base1["x"] . simil . DiagonalMatrix[{1 - z0, 1 - zb0}] . Inverse[simil], "y" -> base1["y"] . simil2 . DiagonalMatrix[{1 - al0, 1 - alb0}] . Inverse[simil2]|>;
(* coordinates of point p are {p, type, i, j}; an even coordinate is its numerical value plus dv *)
coord2 = Flatten[Table[Prepend[c, p], {p, 2}, {c, coords}], 1];
baseValue[{p_, t_, i_, j_}] := If[t === "x" || t === "y", {base1, base2}[[p]][t][[i, j]], 0];
isEven[c_] := c[[2]] === "x" || c[[2]] === "y";
atPoint[p_, v_] := Association@KeyValueMap[Function[{c, comp}, Prepend[c, p] -> KeyMap[Map[Prepend[#, p] &], comp /. cv[a__] :> dv[p, a]]], v];
two[n_, i___] := two[n, i] = Module[{v = gen[n, i]}, Join[atPoint[1, v], atPoint[2, v]]];
evens2 = Select[coord2, isEven]; toBase = Table[dv @@ c -> baseValue[c], {c, evens2}];
(* Grassmann matrices *)
gDot[a_, b_] := Table[gAdd @@ Table[gMul[a[[i, k]], b[[k, j]]], {k, Length[b]}], {i, Length[a]}, {j, Length[b[[1]]]}];
num[m_] := Map[even, m, {2}]; plus[a_, b_] := MapThread[gAdd, {a, b}, 2]; minus[a_] := Map[gScale[-1, #] &, a, {2}];
blocks[p_] := {num[{base1, base2}[[p]]["x"]], Table[odd[{p, "l", i, j}], {i, 2}, {j, 2}], Table[odd[{p, "p", i, j}], {i, 2}, {j, 2}], num[{base1, base2}[[p]]["y"]]};
gInverse[{a_, b_, c_, d_}, a0_, d0_] := Module[{ai = num[Inverse[a0]], di = num[Inverse[d0]], x1},      (* to second order in the odd entries *)
   {plus[ai, gDot[ai, gDot[b, gDot[di, gDot[c, ai]]]]], minus[gDot[ai, gDot[b, di]]], minus[gDot[di, gDot[c, ai]]], plus[di, gDot[di, gDot[c, gDot[ai, gDot[b, di]]]]]}];
gProduct[{a_, b_, c_, d_}, {e_, f_, g_, h_}] := {plus[gDot[a, e], gDot[b, g]], plus[gDot[a, f], gDot[b, h]], plus[gDot[c, e], gDot[d, g]], plus[gDot[c, f], gDot[d, h]]};
gTrace[m_] := gAdd[m[[1, 1]], m[[2, 2]]];
gMax = 2;
ratioM = gProduct[gInverse[blocks[1], base1["x"], base1["y"]], blocks[2]];
strPower[k_] := strPower[k] = With[{m = Nest[gProduct[#, ratioM] &, ratioM, k - 1]}, gAdd[gTrace[m[[1]]], gScale[-1, gTrace[m[[4]]]]]];
(* str log of X_1: the bilinear part of log sdet X_1 is -tr(x^-1 lambda y^-1 pi) *)
logSdet1 = gScale[-1, gTrace[gDot[num[Inverse[base1["x"]]], gDot[blocks[1][[2]], gDot[num[Inverse[base1["y"]]], blocks[1][[3]]]]]]];
xm[p_] := Table[dv[p, "x", i, j], {i, 2}, {j, 2}]; ym[p_] := Table[dv[p, "y", i, j], {i, 2}, {j, 2}];
evenTrace[k_] := Tr[MatrixPower[Inverse[xm[1]] . xm[2], k]] - Tr[MatrixPower[Inverse[ym[1]] . ym[2], k]];
(* test functions phi(str M, str M^2) (sdet X_1)^(-p34/2): value, first and second even derivatives, and the part bilinear in odd variables *)
data[phi_, q_] := Module[{t = Array[tt, 2], f0, s0, bil, d1, evenF, sd},
   sd = (Det[xm[1]]/Det[ym[1]])^(-q/2); evenF = (phi @@ t /. {tt[1] -> evenTrace[1], tt[2] -> evenTrace[2]}) sd;
   s0 = {evenTrace[1], evenTrace[2]} /. toBase; f0 = sd /. toBase;
   bil = gAdd[gScale[f0 D[phi @@ t, tt[1]] /. Thread[t -> s0], KeySelect[strPower[1], Length[#] == 2 &]], gScale[f0 D[phi @@ t, tt[2]] /. Thread[t -> s0], KeySelect[strPower[2], Length[#] == 2 &]],
     gScale[-q/2 f0 (phi @@ s0), KeySelect[logSdet1, Length[#] == 2 &]]];
   {evenF /. toBase, Association@Table[c -> D[evenF, dv @@ c], {c, evens2}], bil}];
(* J_A J_B F at vanishing odd variables *)
part0[comp_] := Lookup[comp, Key[{}], 0]; part1[comp_] := KeySelect[comp, Length[#] == 1 &];
second[va_, vb_, {f_, grad_, bil_}] := Module[{w0, w1},
   w0 = Sum[If[isEven[c], part0[vb[c]] grad[c], 0], {c, Keys[vb]}];
   w1 = gAdd @@ Prepend[Table[If[isEven[c], gScale[grad[c] /. toBase, part1[vb[c]] /. toBase], gScale[part0[vb[c]] /. toBase, dOdd[c, bil]]], {c, Keys[vb]}], <||>];
   Sum[With[{v0 = part0[va[c]] /. toBase}, If[v0 === 0, 0, v0 If[isEven[c], D[w0, dv @@ c] /. toBase, Lookup[dOdd[c, w1], Key[{}], 0]]]], {c, Keys[va]}]];
pairSum[l_, r_, idx_, dat_] := Sum[second[two[l, Sequence @@ q[[1]]], two[r, Sequence @@ q[[2]]], dat], {q, idx}];
ij = Tuples[{1, 2}, 2]; swapIdx = {#, Reverse[#]} & /@ ij;

section["2. The Casimir acting on two points"];
gMax = 2;
twoPoint[k_] := twoPoint[k] = two @@ all[[k]];
apply[terms_, dat_] := Sum[t[[1]] second[twoPoint[t[[2]]], twoPoint[t[[3]]], dat], {t, terms}];
lowest[phi_, q_] := phi[(1 - z) + (1 - zb) - (1 - al) - (1 - alb), (1 - z)^2 + (1 - zb)^2 - (1 - al)^2 - (1 - alb)^2];
place = {z -> z0, zb -> zb0, al -> al0, alb -> alb0};
tests = {{Function[{a, b}, a^2 + 3 b], 0}, {Function[{a, b}, a b - 2 b^2 + a], 0}, {Function[{a, b}, 1 + a^2 + 3 b], 2}, {Function[{a, b}, a b + b^2], -4}};
sdet0[q_] := ((Det[base1["x"]]/Det[base1["y"]])^(-q/2));
cx[f_, q_] := -2 homogeneous[f, z, zb] + inhomogeneous[f, z, zb, 0, q]; cy[f_, q_] := -2 homogeneous[f, al, alb] + inhomogeneous[f, al, alb, 0, -q];
results = Table[Module[{dat = data @@ t, g = lowest @@ t, s = sdet0[t[[2]]]}, {{apply[bosonicX, dat], apply[bosonicY, dat], apply[fermionic[correctSigns], dat], apply[fermionic[printedSigns], dat]}/s,
     {cx[g, t[[2]]], cy[g, t[[2]]], cFer[g]} /. place}], {t, tests}];
report["P, K, L, Lbar, D give the printed C_x, with -1/2 C_x instead of 1/2 C_x in the homogeneous part", And @@ (#[[1, 1]] === #[[2, 1]] & /@ results), "four invariant test functions, p_34 = 0, 2, -4"];
report["the R-symmetry generators give C_y", And @@ (#[[1, 2]] === #[[2, 2]] & /@ results)];
report["the supercharges give the printed C_fer", And @@ (#[[1, 3]] === #[[2, 3]] & /@ results), "this uses the full superspace dependence, not the Ward identity of the paper"];
report["with the printed sign of [Q_(alpha b'), S^(b' alpha)] they do not", And @@ (#[[1, 4]] =!= #[[2, 3]] & /@ results)];
report["the same C_fer from the invariant measure (z-zb)^2 (al-alb)^2/((z-al)(z-alb)(zb-al)(zb-alb))^2", Module[{f = h[z, zb, al, alb], w = vand, lx, ly},
    (* 2 z^2 (1-z) times the logarithmic derivative of the measure, z -> alpha with the opposite sign *)
    lx[a_] := -4 a^2 (1 - a) D[Log[w], a] D[f, a]; ly[a_] := 4 a^2 (1 - a) D[Log[w], a] D[f, a];
    Simplify[lx[z] + lx[zb] + ly[al] + ly[alb] - (cFer[f] - 8 z (1 - z) D[f, z] - 8 zb (1 - zb) D[f, zb] + 8 al (1 - al) D[f, al] + 8 alb (1 - alb) D[f, alb])] === 0],
  "up to the terms 8 z(1-z) d/dz that come from the rest of the measure"];

section["3. Superconformal blocks"];
cases = {{0, 0}, {-2, 0}, {0, -2}, {-1, -3}, {-3, -1}};
(* numerical derivatives at the point "at" from central differences: step 10^-20 at 100 digits *)
point = {z, zb, al, alb} /. at; stepD = 10^-20;
numeric[f_, c_] := numeric[f, c] = Module[{g, e = IdentityMatrix[4] stepD, f0},
   g[q_] := N[f /. {p12 -> c[[1]], p34 -> c[[2]]} /. Thread[{z, zb, al, alb} -> N[q, 100]], 100]; f0 = g[point];
   Join[{{0, 0, 0, 0} -> 1}, Table[UnitVector[4, i] -> (g[point + e[[i]]] - g[point - e[[i]]])/(2 stepD f0), {i, 4}],
     Table[2 UnitVector[4, i] -> (g[point + e[[i]]] - 2 f0 + g[point - e[[i]]])/(stepD^2 f0), {i, 4}],
     Table[UnitVector[4, q[[1]]] + UnitVector[4, q[[2]]] -> (g[point + e[[q[[1]]]] + e[[q[[2]]]]] - g[point + e[[q[[1]]]] - e[[q[[2]]]]] - g[point - e[[q[[1]]]] + e[[q[[2]]]]] + g[point - e[[q[[1]]]] - e[[q[[2]]]]])/(4 stepD^2 f0), {q, {{1, 2}, {3, 4}}}]]];
generic = hh[z, zb, al, alb];
fullX[c_] := fullX[c] = -2 homogeneous[generic, z, zb] + inhomogeneous[generic, z, zb, Sequence @@ c] /. at;
fullOp[c_] := fullOp[c] = fullX[c] + (2 homogeneous[generic, al, alb] - inhomogeneous[generic, al, alb, Sequence @@ (-c)] + cFer[generic] /. at);
insert[op_, f_, c_] := op /. With[{r = Association[numeric[f, c]]}, {Derivative[i__][hh][__] :> r[{i}], hh[__] :> 1}];
eigen[f_, c_] := insert[fullOp[c], f, c];
near[a_, b_] := Abs[a - b] < 10^-15;
report["bosonic blocks with p_12, p_34: C_x = Delta(Delta-4) + l(l+2)", And @@ Flatten@Table[near[insert[fullX[c], gBos @@ dl (z zb)^((dl[[1]] - dl[[2]])/2), c], dl[[1]] (dl[[1]] - 4) + dl[[2]] (dl[[2]] + 2)], {c, cases[[2 ;; 4]]}, {dl, {{27/5, 2}, {17/3, 1}}}]];
labels = Flatten[Table[{n, m}, {n, 0, nmax}, {m, 0, n}], 1];
rep[n_, m_, p34_] := {n - m, 2 m - p34, n - m};
longOK = Table[With[{e = eigen[vand hLong[29/5, l] yLong @@ nm, c]}, {near[e, kappa[29/5, l, rep[Sequence @@ nm, c[[2]]]]],
     near[e, (29/5 + 4) 29/5 + l (l + 2) - 2 (nm[[2]] (nm[[2]] + 1) + nm[[1]] (nm[[1]] + 3)) + 2 c[[2]] (Total[nm] + 2) - c[[2]]^2]}], {c, cases}, {nm, labels}, {l, If[c === {0, 0}, {0, 1, 2}, {1}]}];
report["long blocks (z-al)(z-alb)(zb-al)(zb-alb) H Y solve the equation with kappa of [n-m, 2m-p_34, n-m]", And @@ Flatten[longOK[[All, All, All, 1]]], ToString[Length[Flatten[longOK[[All, All, All, 1]]]]] <> " cases, five choices of p_12, p_34"];
report["as a function of n and m the eigenvalue ends in -p_34^2", And @@ Flatten[longOK[[All, All, All, 2]]], "the paper prints +p_34^2"];
fLam[lam_, x_] := x^(lam + 1 + p34/2) hyp[lam + 1 - p12/2, lam + 1 + p34/2, 2 lam + 2, x];
shortBlock[f_] := (al alb/(z zb))^(p34/2) vand/((al - alb) (z - zb)) (-f[z, al]/(al z (zb - alb)) + f[z, alb]/(alb z (zb - al)) + f[zb, al]/(al zb (z - alb)) - f[zb, alb]/(alb zb (z - al)));
kShort[lam_, mu_, p_] := 2 (lam + 1) lam - 2 (mu + 1 - p/2) (mu - p/2);
lams[p_] := {3/2, 2, 3} - p/2;
report["short blocks f_lambda(z) P_mu(alpha) solve the equation with the printed eigenvalue", And @@ Flatten@Table[near[eigen[shortBlock[Function[{x, a}, fLam[lam, x] jac[mu, a]]], c], kShort[lam, mu, c[[2]]]], {c, cases}, {mu, 0, nmax}, {lam, lams[c[[2]]]}]];
identity = Simplify[shortBlock[1 &] /. p34 -> 0];
report["the identity operator: a constant solves the equation with eigenvalue 0", Abs[eigen[1, {0, 0}]] < 10^-15 && kShort[-1, 0, 0] === 0];
report["f = const also has eigenvalue 0, but it is a different function", Abs[eigen[identity, {0, 0}]] < 10^-15 && Simplify[identity - (1/al + 1/alb - 1/z - 1/zb)] === 0, "it gives 1/al + 1/alb - 1/z - 1/zb, so the identity is the separate constant k"];
report["short multiplets: Delta = 2n - p_34, [n-m, 2m-p_34, n-m], lambda = n - p_34/2, mu = m", Expand[kappa[2 n - p, 0, rep[n, m, p]] - kShort[n - p/2, m, p]] === 0, "the paper prints Delta = 2n and [n-m, m-p_34/2, n-m]"];
report["semi-short: Delta = 2n + l + 2 - p_34, lambda = n + l + 2 - p_34/2, mu = m", Expand[kappa[2 n + l + 2 - p, l, rep[n, m, p]] - kShort[n + l + 2 - p/2, m, p]] === 0];
report["these dimensions are the unitarity bounds q + 2r and l + 2 + 2r + q", Expand[(2 m - p) + 2 (n - m) - (2 n - p)] === 0];

section["4. Ward identities, representations, conventions"];
ward = k0 + vand/((al - alb) (z - zb)) (-ff[z, al]/(al z (zb - alb)) + ff[z, alb]/(alb z (zb - al)) + ff[zb, al]/(al zb (z - alb)) - ff[zb, alb]/(alb zb (z - al))) + vand big[z, zb, al, alb];
wardTerms = Association@Table[g -> Cancel[Together[Coefficient[ward, g]]], {g, {k0, ff[z, al], ff[z, alb], ff[zb, al], ff[zb, alb], big[z, zb, al, alb]}}];
(* set x = a in every term; each of the four limits tests another term of the solution *)
wardLimit[x_ -> a_] := Simplify[Total[KeyValueMap[(#1 /. x -> a) (#2 /. x -> a) &, wardTerms]]];
wardF[x_, a_] := k0 + ff[x, a] (x - a)/(x a);
report["at zb = alb, zb = al, z = alb and z = al the general solution is one function of the other two variables",
  And @@ (Simplify[wardLimit[#1] - wardF @@ #2] === 0 & @@@ {{zb -> alb, {z, al}}, {zb -> al, {z, alb}}, {z -> alb, {zb, al}}, {z -> al, {zb, alb}}}), ToString[wardLimit[zb -> alb], InputForm]];
dim[{a_, b_, c_}] := (a + 1) (b + 1) (c + 1) (a + b + 2) (b + c + 2) (a + b + c + 3)/12;
report["dimensions of [0,p1,0] x [0,p2,0] = Sum [r, p2-p1+2s, r]", And @@ Flatten@Table[dim[{0, p1, 0}] dim[{0, p2, 0}] == Sum[dim[{r, p2 - p1 + 2 s, r}], {r, 0, p1}, {s, 0, p1 - r}], {p1, 0, 6}, {p2, p1, 7}]];
epsM = {{0, 1}, {-1, 0}};       (* epsilon^(ab); epsilon^(a'b') = -epsilon^(ab) *)
yMat[y_] := ArrayFlatten[{{epsM, -y}, {Transpose[y], -epsM ySquared[y]}}];
ySquared[y_] := Tr[y . Transpose[epsM . y . Transpose[-epsM]]]/2;
report["Y^(AB) is antisymmetric and null, and Y_1.Y_2 is proportional to y_12^2", Module[{y1 = Array[a1, {2, 2}], y2 = Array[a2, {2, 2}], prod}, prod[m1_, m2_] := Sum[Signature[q] m1[[q[[1]], q[[2]]]] m2[[q[[3]], q[[4]]]], {q, Permutations[Range[4]]}];
    yMat[y1] === -Transpose[yMat[y1]] && Expand[prod[yMat[y1], yMat[y1]]] === 0 && NumberQ[Simplify[prod[yMat[y1], yMat[y2]]/ySquared[y1 - y2]]]]];

Print["\nSummary: ", passed, " passed, ", failed, " failed   (", Round[AbsoluteTime[] - start], " s)"];
End[];
If[Global`runAsScript, Exit[If[Check150802391`failed == 0, 0, 1]]];
