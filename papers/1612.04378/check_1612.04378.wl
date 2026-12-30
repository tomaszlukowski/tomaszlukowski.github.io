(* ::Package:: *)
(* SPDX-License-Identifier: MIT -- Copyright (c) 2026 Tomasz Lukowski *)

(* =====================================================================
   Checks for arXiv:1612.04378
   L. Ferro, T. Lukowski, A. Orta, M. Parisi,
   "Yangian symmetry for the tree amplituhedron"

   Command line:  wolframscript -file check_1612.04378.wl
                  wolframscript -file check_1612.04378.wl 6
   Notebook:      Get["check_1612.04378.wl"]
                  maxOrder = 6; Get["check_1612.04378.wl"]

   maxOrder (3, 4, 5 or 6, default 4) is the highest order in 1/u of the monodromy relation.
   ===================================================================== *)

Global`runAsScript = Length[$ScriptCommandLine] > 0 &&
  StringEndsQ[First[$ScriptCommandLine], "check_1612.04378.wl"];
If[Global`runAsScript && Length[$ScriptCommandLine] > 1,
  Global`maxOrder = If[StringMatchQ[$ScriptCommandLine[[2]], DigitCharacter ..],
    ToExpression[$ScriptCommandLine[[2]]], $Failed]];
If[! ValueQ[Global`maxOrder], Global`maxOrder = 4];

Begin["Check161204378`"];

nmax = Global`maxOrder;
If[! MemberQ[{3, 4, 5, 6}, nmax], Print["maxOrder must be 3, 4, 5 or 6."];
  If[Global`runAsScript, Exit[2], Abort[]]];
start = AbsoluteTime[];
passed = 0; failed = 0;
section[t_] := Print["\n", t];
report[name_, ok_, detail_: ""] := (
  If[TrueQ[ok], passed++, failed++];
  Print[If[TrueQ[ok], "  PASS  ", "  FAIL  "], name];
  If[detail =!= "", Print["          ", detail]]);
Print["arXiv:1612.04378  -  checks"];

SeedRandom[161204378];
rnd := RandomInteger[{1, 30}]/RandomInteger[{1, 7}];
(* positive external data: rows (1, t, t^2, ...) with increasing t, times a matrix with positive minors *)
positiveData[n_, d_] := Module[{t = Accumulate[Table[rnd/5, n]], g},
   g = Fold[Dot, IdentityMatrix[d], Flatten[Table[Normal[IdentityMatrix[d] + SparseArray[{RandomChoice[{{i, i + 1}, {i + 1, i}}] -> rnd/5}, {d, d}]], {2}, {i, d - 1}], 1]];
   Table[x^p, {x, t}, {p, 0, d - 1}] . g];
cyc[i_, n_] := Mod[i, n, 1];
near[a_, b_, eps_: 10^-30] := Max[Abs[Flatten[{a - b}]]] <= eps Max[Abs[Flatten[{a, b}]]];
small[a_, ref_, eps_: 10^-20] := Max[Abs[Flatten[{a}]]] < eps Max[Abs[Flatten[{ref}]]];
br[y_, z_, l_] := Det[Join[y, z[[l]]]];
br0[z_, l_] := Det[z[[l]]];

section["1. Permutations and their decompositions"];
(* a word {{i1,j1},{i2,j2},...} lists the transpositions l = 1, 2, ...; the operators B_{i1 j1} B_{i2 j2} ... act on the seed in this order, the last one first *)
topWord[n_, k_] := Table[With[{p = Quotient[l - 1, n - k], q = Mod[l - 1, n - k] + 1}, {n - k + p - q + 1, n - k + p - q + 2}], {l, k (n - k)}];
swap[{i_, j_}, n_] := ReplacePart[Range[n], {i -> j, j -> i}];
compose[p_, q_] := p[[q]];       (* (p o q)(i) = p(q(i)) *)
tau[word_, n_] := FoldList[compose, swap[#, n] & /@ word];
report["the formula for (i_l, j_l) gives (23)(12)(34)(23) for n = 4, k = 2", topWord[4, 2] === {{2, 3}, {1, 2}, {3, 4}, {2, 3}}];
report["tau_{k(n-k)} = (i_1 j_1)(i_2 j_2)... is the inverse of sigma(i) = i + k", And @@ Flatten@Table[Last[tau[topWord[n, k], n]] === Table[cyc[i - k, n], {i, n}], {n, 3, 9}, {k, 1, n - 1}], "all k < n for n up to 9"];
altWord = {{1, 2}, {2, 3}, {1, 2}, {2, 4}};
report["(24)(12)(23)(12) is the same permutation", Last[tau[altWord, 4]] === Last[tau[topWord[4, 2], 4]]];
minimalQ[word_, n_] := Module[{s = Last[tau[word, n]]}, Length[word] == Total[Boole[#1 > #2] & @@@ Subsets[s, {2}]]];
report["the decomposition is minimal: k(n-k) is the number of inversions", And @@ Flatten@Table[minimalQ[topWord[n, k], n], {n, 3, 9}, {k, 1, n - 1}]];

section["2. Volume functions from the seed"];
(* C-matrix of a word: B_{ij} replaces Z_i by Z_i + a_l Z_j *)
cMatrix[word_, k_, n_, a_] := Fold[Function[{c, l}, Module[{i = word[[l, 1]], j = word[[l, 2]], d = c}, d[[All, j]] += a[[l]] c[[All, i]]; d]], IdentityMatrix[n][[;; k]], Range[Length[word], 1, -1]];
(* Omega_sigma for a cell of dimension k m: the delta functions fix all beta and alpha. The solution near a known one is found by Newton's method *)
cellEq[word_, k_, n_, x_, z_] := Flatten[Partition[x[[;; k^2]], k] . cMatrix[word, k, n, x[[k^2 + 1 ;;]]] . z];
(* C is linear in every alpha, so each derivative is a difference of two values *)
cellJac[word_, k_, n_, x_, z_] := Module[{b = Partition[x[[;; k^2]], k], a = x[[k^2 + 1 ;;]], cz}, cz = cMatrix[word, k, n, a] . z;
   Transpose[Join[Flatten[Table[Flatten[Table[If[r == s, cz[[i]], 0 cz[[i]]], {r, k}]], {s, k}, {i, k}], 1],
     Table[Flatten[b . (cMatrix[word, k, n, ReplacePart[a, l -> 1]] - cMatrix[word, k, n, ReplacePart[a, l -> 0]]) . z], {l, Length[a]}]]]];
digits = 180;
omegaCell[word_, k_, m_, n_, x0_, ubar_: 0][y_, z_] := Module[{x = N[x0, digits], j, dx = 1},
   While[Max[Abs[dx]] > 10^-90, dx = LinearSolve[SetPrecision[cellJac[word, k, n, x, z], digits], SetPrecision[Flatten[y] - cellEq[word, k, n, x, z], digits]]; x = SetPrecision[x + dx, digits]];
   j = Det[cellJac[word, k, n, x, z]];
   Det[Partition[x[[;; k^2]], k]]^-k Product[x[[k^2 + l]]^(-1 - If[ubar === 0, 0, ubar[[l]]]), {l, Length[word]}]/j];
(* random positive data together with the solution *)
sample[word_, k_, m_, n_] := Module[{z = positiveData[n, m + k], b = Table[rnd/5, k, k] + 3 IdentityMatrix[k], a = Table[rnd/3, Length[word]]}, {b . cMatrix[word, k, n, a] . z, z, Join[Flatten[b], a]}];
five[y_, z_, l_] := br0[z, l]^(Length[l] - 1)/Product[br[y, z, Drop[RotateLeft[l, j], -1]], {j, 0, Length[l] - 1}];
omega42[y_, z_, l_: {1, 2, 3, 4}] := br0[z, l]^2/(br[y, z, l[[{1, 2}]]] br[y, z, l[[{2, 3}]]] br[y, z, l[[{3, 4}]]] br[y, z, l[[{4, 1}]]]);
report["C-matrix of B_23 B_12 B_34 B_23: the printed one, with a_1..a_4 in the opposite order", Expand[cMatrix[topWord[4, 2], 2, 4, {a4, a3, a2, a1}] - {{1, a3, a3 a4, 0}, {0, 1, a1 + a4, a1 a2}}] === ConstantArray[0, {2, 4}]];
gauge[c_, k_] := Inverse[c[[All, ;; k]]] . c;
report["Appendix A: Product d alpha/alpha becomes d c/(product of consecutive minors)", And @@ Table[Module[{n = p[[1]], k = p[[2]], a, c, v}, a = Array[al, k (n - k)]; c = Together[gauge[cMatrix[topWord[n, k], k, n, a], k]]; v = Thread[a -> Table[rnd, Length[a]]];
     Abs[Det[D[Flatten[c[[All, k + 1 ;;]]], {a}] /. v]] === Abs[Product[Det[c[[All, cyc[Range[i, i + k - 1], n]]]], {i, n}]/Times @@ a /. v]], {p, {{4, 2}, {5, 2}, {5, 3}, {6, 2}, {6, 3}, {7, 3}}}], "exact, for (n,k) = (4,2), (5,2), (5,3), (6,2), (6,3), (7,3)"];
report["k = 1: the seed gives the bracket [1 2 .. m+1], m = 2 and 4", And @@ Table[Module[{y, z, x}, {y, z, x} = sample[topWord[m + 1, 1], 1, m, m + 1]; near[Abs[omegaCell[topWord[m + 1, 1], 1, m, m + 1, x][y, z]], Abs[five[y, z, Range[m + 1]]]]], {m, {2, 4}}]];
report["Omega_{4,2}^{(2)} = <1234>^2/(<Y12><Y23><Y34><Y41>)", Module[{y, z, x}, {y, z, x} = sample[topWord[4, 2], 2, 2, 4]; near[Abs[omegaCell[topWord[4, 2], 2, 2, 4, x][y, z]], Abs[omega42[y, z]]]]];
report["the same from the decomposition (24)(12)(23)(12)", Module[{y, z, x}, {y, z, x} = sample[altWord, 2, 2, 4]; near[Abs[omegaCell[altWord, 2, 2, 4, x][y, z]], Abs[omega42[y, z]]]]];
report["Omega_{6,2}^{(4)} = <123456>^4/(<Y1234><Y2345>...<Y6123>)", Module[{y, z, x}, {y, z, x} = sample[topWord[6, 2], 2, 4, 6]; near[Abs[omegaCell[topWord[6, 2], 2, 4, 6, x][y, z]], Abs[br0[z, Range[6]]^4/Product[br[y, z, cyc[Range[i, i + 3], 6]], {i, 6}]]]]];

section["3. Seed cluster mutations"];
cMut[a_, order_] := With[{k = Length[a]}, Table[KroneckerDelta[i, j] + KroneckerDelta[i, j - 1] a[[order[[i]]]], {i, k}, {j, k + 1}]];
report["F_a = (-1)^(k-a) alpha_1...alpha_(k+1-a)", And @@ Table[Module[{a = Array[al, k]}, Simplify[gauge[cMut[a, Range[k, 1, -1]], k][[All, k + 1]] - Table[(-1)^(k - i) Product[al[j], {j, k + 1 - i}], {i, k}]] === Table[0, k]], {k, 5}], "with alpha_k, ..., alpha_1 from the top; the display of C(alpha) has them in the opposite order"];
(* with m = 1 the delta functions fix all variables of Omega_{k+1,k} *)
report["k = 1,..,4: the diagram of Appendix D is cyclic in 1,..,k+1 up to a sign", And @@ Table[Module[{z = positiveData[k + 1, k + 1], y, f}, y = Transpose[positiveData[k + 1, k]] . z;
     f[zz_] := Module[{a = Array[al, k], c = y . Inverse[zz], ct, sol}, ct = gauge[c, k]; (* solve for alpha *)
        sol = Fold[Append[#1, (-1)^(#2 - 1) ct[[k + 1 - #2, k + 1]]/Times @@ #1] &, {}, Range[k]];
        Module[{b = Array[bb, {k, k}], eq, bv}, eq = Flatten[b . cMut[a, Range[k, 1, -1]] . zz]; bv = c[[All, ;; k]] . Inverse[cMut[sol, Range[k, 1, -1]][[All, ;; k]]];
          If[(eq /. Thread[a -> sol] /. Thread[Flatten[b] -> Flatten[bv]]) =!= Flatten[y], Print["no solution"]];
          Abs[1/(Times @@ sol Det[bv]^k Det[D[eq, {Join[Flatten[b], a]}] /. Thread[a -> sol] /. Thread[Flatten[b] -> Flatten[bv]]])]]];
     SameQ @@ Join[Table[f[RotateLeft[z, r]], {r, 0, k}], {Abs[Det[z]/Product[Det[Join[y, {z[[i]]}]], {i, k + 1}]]}]], {k, 4}], "compared for m = 1, where Omega = <1..k+1>/Product <Y i>"];

section["4. The operators B and L"];
(* (Z_j.d/dZ_i)^nu on (a.Z_i)^s, for any nu, and with one factor Z_i^A in front *)
power[nu_][s_] := FunctionExpand[Gamma[s + 1]/Gamma[s + 1 - nu]];
report["the intertwining relation holds for any v_i, v_j", Module[{d = 3, a, b, zi, zj, f, nu = vj - vi, onF, onZF, lhs, rhs, s, t, ai, aj, bj},
   a = Array[pa, d]; b = Array[pb, d]; zi = Array[zI, d]; zj = Array[zJ, d]; ai = a . zi; aj = a . zj; bj = b . zj;
   (* states (a.Z_i)^s (b.Z_j)^t with generic s and t; generators are written as D^nu acting on Z^A (a.Z_i)^(s-1) *)
   f = power[nu][s] ai^(s - nu) aj^nu bj^t;
   lhs = Table[Sum[Module[{g = (u - vj) KroneckerDelta[c, q] f + zj[[c]] D[f, zj[[q]]]}, (u - vi) KroneckerDelta[p, c] g + zi[[p]] D[g, zi[[c]]]], {c, d}], {p, d}, {q, d}];
   (* right side: L_i(u-v_j) L_j(u-v_i) on the state, then D^nu *)
   dnu[r_] := power[nu][r] ai^(r - nu) aj^nu; dnuZ[p_, r_] := zi[[p]] dnu[r] + nu zj[[p]] power[nu - 1][r] ai^(r - nu + 1) aj^(nu - 1);
   rhs = Table[(u - vj) (u - vi) KroneckerDelta[p, q] dnu[s] bj^t + (u - vj) zj[[p]] dnu[s] t bj^(t - 1) b[[q]] + (u - vi) s a[[q]] dnuZ[p, s - 1] bj^t + s aj t bj^(t - 1) b[[q]] dnuZ[p, s - 1], {p, d}, {q, d}];
   Max[Abs[(lhs - rhs)/f /. Join[Thread[Join[a, b, zi, zj] -> Table[N[rnd, 100], 4 d]], Thread[{s, t, vi, vj, u} -> N[{7/3, 9/5, 2/7, 11/13, 5/3}, 100]]]]] < 10^-40], "on (a.Z_i)^s (b.Z_j)^t with generic s and t"];
report["for nu = 1, 2, 3 also on arbitrary polynomials, with the three printed commutators", Module[{d = 2, zi, zj, g, dj, gen, co},
   zi = {i1, i2}; zj = {j1, j2}; g = Sum[RandomInteger[{-9, 9}] i1^p1 i2^p2 j1^q1 j2^q2, {p1, 0, 3}, {p2, 0, 2}, {q1, 0, 2}, {q2, 0, 1}];
   dj[h_] := Expand[Sum[zj[[c]] D[h, zi[[c]]], {c, d}]]; gen[z_, p_, q_][h_] := z[[p]] D[h, z[[q]]];
   And @@ Flatten@Table[Module[{pw = Nest[dj, #, nu] &, pw1 = Nest[dj, #, nu - 1] &, third, w = nuj + nu, wj = nuj},
       third[h_] := Sum[gen[zi, p, c][gen[zj, c, q][h]], {c, d}];
       {Expand[w gen[zj, p, q][pw[g]] + wj gen[zi, p, q][pw[g]] + third[pw[g]] - pw[wj gen[zj, p, q][g] + w gen[zi, p, q][g] + third[g]]] === 0,
        Expand[gen[zj, p, q][pw[g]] - pw[gen[zj, p, q][g]] - nu zj[[p]] D[pw1[g], zi[[q]]]] === 0,
        Expand[gen[zi, p, q][pw[g]] - pw[gen[zi, p, q][g]] + nu zj[[p]] D[pw1[g], zi[[q]]]] === 0,
        Expand[third[pw[g]] - pw[third[g]] - nu pw[gen[zi, p, q][g] - gen[zj, p, q][g]] + nu^2 pw1[zj[[p]] D[g, zi[[q]]]]] === 0}], {nu, 3}, {p, d}, {q, d}]]];
(* The seed as a distribution in Y: integrated with a test function P(Y) Exp[-Y.Y/2] that vanishes at det beta = 0 *)
report["action of L_i on J_Y S: factor u - v_i - 1 for i <= k, for k = 1, 2", And @@ Table[Module[{d = 3, om, vec, phi, y, by, z0, mom, fAC, der, h = 10^-20, res},
     y = Array[yv, {k, d}]; vec = {1, 2, -1}; om = {{0, 1, 2}, {-1, 0, 3}, {-2, -3, 0}};
     phi = If[k == 1, y[[1]] . {2, 1, 1}, (y[[1]] . om . y[[2]])^2] (1 + (y[[1]] . vec)^2);
     by = Array[bv, {k, k}];
     (* Gaussian moments of the rows of beta with the metric G = Z.Z^T *)
     mom[poly_, zz_] := Module[{g = zz . Transpose[zz], w = Inverse[zz . Transpose[zz]], p = Expand[poly]},
        N[Det[g], 80]^(-k/2) Total[KeyValueMap[Function[{ex, co}, co Product[wick[ex[[(r - 1) k + 1 ;; r k]], w], {r, k}]], Association[CoefficientRules[p, Flatten[by]]]]]];
     wick[{e_}, w_] := If[OddQ[e], 0, w[[1, 1]]^(e/2) (e - 1)!!];
     wick[{e_, f_}, w_] := wick[{e, f}, w] = Which[OddQ[e + f], 0, e == 0 && f == 0, 1, e == 0, w[[2, 2]] (f - 1) wick[{0, f - 2}, w], True, If[e > 1, w[[1, 1]] (e - 1) wick[{e - 2, f}, w], 0] + If[f > 0, w[[1, 2]] f wick[{e - 1, f - 1}, w], 0]];
     (* J_Y acts on the test function as -Sum Y^A d/dY^C *)
     fAC[zz_] := Table[mom[Cancel[(-Sum[y[[al, p]] (D[phi, y[[al, q]]] - y[[al, q]] phi), {al, k}] /. Thread[Flatten[y] -> Flatten[by . zz]])/Det[by]^k], zz], {p, d}, {q, d}];
     z0 = {{1, 1/2, 1/3}, {1/5, 1, 1/2}}[[;; k]];
     res = fAC[z0];
     Max[Abs[Flatten[res]]] > 1/100 && And @@ Table[der = Table[(fAC[ReplacePart[z0, {i, q} -> z0[[i, q]] + h]] - fAC[ReplacePart[z0, {i, q} -> z0[[i, q]] - h]])/(2 h), {q, d}];
        near[Table[Sum[z0[[i, c]] der[[q, p, c]], {c, d}], {p, d}, {q, d}], -res, 10^-25], {i, k}]], {k, 2}], "S integrated with a Gaussian test function in Y"];

section["5. Yangian generators on the volume functions"];
(* A product Z_{i1}^A d_{i1}^{C} Z_{i2}^{C} d_{i2}^{D} ... d_{ir}^B is one multilinear derivative of f in the directions Z_{i1} -> Z_{i1} + e_1 Z_{i2}, ..., Z_{ir} -> Z_{ir} + e_r e_B.
   It is taken from central differences with step 10^-h *)
multi[f_, w_, moves_] := Module[{p = Length[moves], h = 10^-25},
   If[p == 0, f[w], Sum[Module[{ww = w}, Do[ww[[moves[[i, 1]]]] += sg[[i]] h moves[[i, 2]], {i, p}]; Times @@ sg f[ww]], {sg, Tuples[{1, -1}, p]}]/(2 h)^p]];
(* Sum over i1<..<ir of weights x (D_r)^C_B (J_Y)^A_C Omega, as a vector in A; the index B is contracted with a fixed generic vector xi.
   With withJ = False: the action on Omega itself *)
xi[d_] := {3, -5/2, 7/3, 2/5, -11/7, 13/9}[[;; d]];
chain[f_, w_, k_, is_, withJ_] := chain[f, w, k, is, withJ] = Module[{x = xi[Length[w[[1]]]], base},
   If[is === {}, Return[If[withJ, Sum[w[[al]] multi[f, w, {{al, x}}], {al, k}] + k x f[w], x f[w]], Module]];
   base = Table[{k + is[[s]], If[s < Length[is], w[[k + is[[s + 1]]]], x]}, {s, Length[is]}];
   If[withJ, Sum[w[[al]] multi[f, w, Prepend[base, {al, w[[k + is[[1]]]]}]], {al, k}] + k w[[k + is[[1]]]] multi[f, w, base], w[[k + is[[1]]]] multi[f, w, base]]];
total[f_, w_, k_, r_, withJ_: True, weight_: (1 &)] := Sum[weight[is] chain[f, w, k, is, withJ], {is, Subsets[Range[Length[w] - k], {r}]}];
pack[f_, k_] := Function[w, f[w[[;; k]], w[[k + 1 ;;]]]];
prec[w_] := N[w, 300];
closed[f_, k_, m_, n_] := Module[{z = positiveData[n, m + k]}, {pack[f, k], prec[Join[If[k == 1, {Table[rnd, n] . z}, Transpose[positiveData[n, k]] . z], z]], k}];
bcfw2[y_, z_] := Sum[five[y, z, {1, i, i + 1}], {i, 2, Length[z] - 1}];
bcfw4[y_, z_] := Sum[five[y, z, {1, i, i + 1, j, j + 1}], {i, 2, Length[z] - 3}, {j, i + 2, Length[z] - 1}];
one[y_, z_, a_, l_] := Det[Prepend[z[[l]], y[[a]]]];
kermit[y_, z_, i_, j_] := (one[y, z, 1, {1, i, i + 1}] one[y, z, 2, {1, j, j + 1}] - one[y, z, 2, {1, i, i + 1}] one[y, z, 1, {1, j, j + 1}])^2/(br[y, z, {1, i}] br[y, z, {i, i + 1}] br[y, z, {1, i + 1}] br[y, z, {1, j}] br[y, z, {j, j + 1}] br[y, z, {1, j + 1}]);
omega2[y_, z_] := Sum[kermit[y, z, i, j], {i, 2, Length[z] - 2}, {j, i + 1, Length[z] - 1}];
omega62[y_, z_] := br0[z, Range[6]]^4/Product[br[y, z, cyc[Range[i, i + 3], 6]], {i, 6}];
six = {closed[bcfw2, 1, 2, 5], closed[bcfw4, 1, 4, 6], closed[omega42, 2, 2, 4], closed[omega2, 2, 2, 5], closed[omega62, 2, 4, 6]};
jOmega[{f_, w_, k_}] := total[f, w, k, 0];
(* v = 0: M = (u/(u-1))^k Sum_r D_r/u^r, so M = 1 on J_Y Omega means D_r = (-1)^r Binomial[k,r] at every level *)

report["J_Y Omega is not zero, and Omega is invariant under GL(m+k)", And @@ (Function[x, Max[Abs[jOmega[x]]] > Abs[x[[1]][x[[2]]]]/100 && small[jOmega[x] + total[x[[1]], x[[2]], x[[3]], 1, False], jOmega[x]]] /@ six), "(n,k,m) = (5,1,2), (6,1,4), (4,2,2), (5,2,2), (6,2,4)"];
level[x_, r_] := level[x, r] = total[x[[1]], x[[2]], x[[3]], r];
levelOK[x_, r_] := small[level[x, r] - (-1)^r Binomial[x[[3]], r] jOmega[x], jOmega[x]];
report["level zero annihilates J_Y Omega", And @@ (levelOK[#, 1] & /@ six)];
report["level one annihilates J_Y Omega", And @@ (levelOK[#, 2] & /@ six)];
report["levels 2 to " <> ToString[nmax - 1] <> " annihilate J_Y Omega", And @@ Flatten[Table[levelOK[x, r], {x, six}, {r, 3, Min[nmax, Length[x[[2]]] - x[[3]]]}]], "these are the terms of the monodromy relation through 1/u^" <> ToString[nmax]];
report["without J_Y the printed J^(0) and J^(1) do not annihilate Omega", And @@ (Function[x, Module[{f = x[[1]], w = x[[2]], k = x[[3]], d1, id}, d1 = total[f, w, k, 1, False]; id = f[w] xi[Length[d1]];
     ! small[d1 + k id, f[w], 1/100] && ! small[total[f, w, k, 2, False] + k d1 + k (k + 1)/2 id, f[w], 1/100]]] /@ six)];
report["the antisymmetrized form of the level-one generators also annihilates J_Y Omega", And @@ (Function[x, Module[{f = x[[1]], w = x[[2]], k = x[[3]], n = Length[x[[2]]] - x[[3]]}, small[Sum[chain[f, w, k, {j, i}, True], {i, n}, {j, i + 1, n}] - level[x, 2], jOmega[x]]]] /@ six[[{1, 3, 4}]])];
report["the printed J^(0) and J^(1) are the first two terms of the monodromy matrix", Module[{q = Normal[Series[(1 - x)^-k (1 + d1 x + d2 x^2), {x, 0, 2}]]}, Expand[Coefficient[q, x, 1] - (d1 + k)] === 0 && Simplify[Coefficient[q, x, 2] - (d2 + k d1 + k (k + 1)/2)] === 0]];

section["6. Any cell, and deformations"];
(* a general cell: Omega_sigma from its word, evaluated near a known solution *)
generic[word_, k_, m_, n_, ubar_: 0] := Module[{y, z, x}, {y, z, x} = sample[word, k, m, n]; {pack[omegaCell[word, k, m, n, x, ubar], k], prec[Join[y, z]], k}];
(* generalized adjacent transpositions: for q > p, i_q and j_q do not lie strictly between i_p and j_p *)
adjacentQ[word_] := And @@ Flatten@Table[! (word[[p, 1]] < word[[q, s]] < word[[p, 2]]), {p, Length[word]}, {q, p + 1, Length[word]}, {s, 2}];
(* random words for cells of dimension k m, built letter by letter, whose delta functions can be solved *)
grow[k_, m_, n_] := Module[{w = {}, c}, Do[c = Select[Subsets[Range[n], {2}], adjacentQ[Prepend[w, #]] && (#[[1]] <= k || MemberQ[Flatten[w], #[[1]]]) &];
     If[c === {}, Return[{}, Module]]; PrependTo[w, RandomChoice[c]], k m]; w];
goodQ[w_, k_, m_, n_] := w =!= {} && Union[Flatten[w]] === Range[n] && Module[{y, z, x}, {y, z, x} = sample[w, k, m, n]; Det[cellJac[w, k, n, x, z]] != 0];
findWord[k_, m_, n_] := Module[{w, tries = 0}, While[! goodQ[w = grow[k, m, n], k, m, n] && ++tries < 3000]; w];
cells = {{2, 2, 5}, {2, 2, 6}, {2, 4, 7}, {3, 2, 6}};      (* k, m, n *)
words = findWord @@@ cells;
report["random cells of dimension k m: level zero and level one annihilate J_Y Omega_sigma", And @@ MapThread[Module[{g = generic[#1, Sequence @@ #2]}, levelOK[g, 1] && levelOK[g, 2]] &, {words, cells}],
  StringRiffle[MapThread["k = " <> ToString[#2[[1]]] <> ", m = " <> ToString[#2[[2]]] <> ": " <> StringJoin["(" <> StringJoin[ToString /@ #] <> ")" & /@ Reverse[#1]] &, {words, cells}], "; "]];
(* deformation: ubar_l = v_{tau_l(i_l)} - v_{tau_l(j_l)} *)
deformed[word_, k_, m_, n_, v_] := generic[word, k, m, n, With[{t = tau[word, n]}, Table[v[[t[[l, word[[l, 1]]]]]] - v[[t[[l, word[[l, 2]]]]]], {l, Length[word]}]]];
weights[v_, u_][is_] := Product[1/(u - v[[i]]), {i, is}];
monodromy[g_, v_, u_] := With[{k = g[[3]], n = Length[g[[2]]] - g[[3]]}, Product[(u - v[[i]])/(u - v[[i]] - 1), {i, k}] Sum[total[g[[1]], g[[2]], k, r, True, weights[v, u]], {r, 0, n}]];
v42 = {2/7, -3/5, 2/7, -3/5};
report["n = 4, k = 2 with v_1 = v_3, v_2 = v_4: M(u) = 1 on J_Y Omega for the deformed volume", And @@ Table[Module[{g = deformed[w, 2, 2, 4, v42]}, small[monodromy[g, v42, 17/3] - jOmega[g], jOmega[g]]], {w, {topWord[4, 2], altWord}}], "both decompositions, complete monodromy matrix at u = 17/3"];
report["the deformed volume is invariant under rescaling of each Z_i", Module[{g = deformed[topWord[4, 2], 2, 2, 4, v42]}, And @@ Table[small[multi[g[[1]], g[[2]], {{2 + i, g[[2, 2 + i]]}}], g[[1]][g[[2]]]], {i, 4}]]];
report["without v_{i+k} = v_i the relation fails", Module[{v = {2/7, -3/5, 1/3, 4/5}, g}, g = deformed[topWord[4, 2], 2, 2, 4, v]; ! small[monodromy[g, v, 17/3] - jOmega[g], jOmega[g], 1/1000]]];
report["deformed level zero and level one, (n,k,m) = (6,2,4) and (6,3,3)", And @@ Table[Module[{n = p[[1]], k = p[[2]], v, g, id}, v = Table[{1/3, -2/5, 3/7}[[cyc[i, k]]], {i, n}]; g = deformed[topWord[n, k], k, p[[3]], n, v]; id = jOmega[g];
     (* M = Product_{i<=k} (u-v_i)/(u-v_i-1) Sum_S Product 1/(u-v_i), expanded in 1/u *)
     levelOK[g, 1] && small[level[g, 2] + total[g[[1]], g[[2]], k, 1, True, v[[#[[1]]]] &] - (Binomial[k, 2] - Total[v[[;; k]]]) id, id]], {p, {{6, 2, 4}, {6, 3, 3}}}]];

Print["\nSummary: ", passed, " passed, ", failed, " failed   (", Round[AbsoluteTime[] - start], " s)"];
End[];
If[Global`runAsScript, Exit[If[Check161204378`failed == 0, 0, 1]]];
