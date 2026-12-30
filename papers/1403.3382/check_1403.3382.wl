(* ::Package:: *)
(* SPDX-License-Identifier: MIT -- Copyright (c) 2026 Tomasz Lukowski *)

(* =====================================================================
   Checks for arXiv:1403.3382
   N. Kanning, T. Lukowski, M. Staudacher,
   "A shortcut to general tree-level scattering amplitudes in N=4 SYM via integrability"

   Command line:  wolframscript -file check_1403.3382.wl
                  wolframscript -file check_1403.3382.wl 6   (321 permutations instead of 56, slower)
   Notebook:      Get["check_1403.3382.wl"]
                  maxPoints = 6; Get["check_1403.3382.wl"]

   maxPoints (4, 5 or 6, default 5) is the largest n for which all permutations without fixed points are tested.
   ===================================================================== *)

Global`runAsScript = Length[$ScriptCommandLine] > 0 &&
  StringEndsQ[First[$ScriptCommandLine], "check_1403.3382.wl"];
If[Global`runAsScript && Length[$ScriptCommandLine] > 1,
  Global`maxPoints = If[StringMatchQ[$ScriptCommandLine[[2]], DigitCharacter ..],
    ToExpression[$ScriptCommandLine[[2]]], $Failed]];
If[! ValueQ[Global`maxPoints], Global`maxPoints = 5];

Begin["Check14033382`"];

nmax = Global`maxPoints;
If[! MemberQ[{4, 5, 6}, nmax], Print["maxPoints must be 4, 5 or 6."];
  If[Global`runAsScript, Exit[2], Abort[]]];
start = AbsoluteTime[];
passed = 0; failed = 0;
section[t_] := Print["\n", t];
report[name_, ok_, detail_: ""] := (
  If[TrueQ[ok], passed++, failed++];
  Print[If[TrueQ[ok], "  PASS  ", "  FAIL  "], name];
  If[detail =!= "", Print["          ", detail]]);
Print["arXiv:1403.3382  -  checks"];

(* ---------- Fock space ----------
   A state is an association {occupation numbers} -> coefficient, for monomials in the creation operators.
   setFock[n, parities, dotted]: n sites, indices A = 1..K with parity 0 or 1. For the indices in "dotted"
   the particle-hole transformation is applied (non-compact and N=4 representations). *)
setFock[n_, p_List, d_List: {}] := (nS = n; pr = p; KK = Length[p]; dot = d;
   pm = Flatten[ConstantArray[p, n]]; vac = <|ConstantArray[0, n KK] -> 1|>);
mode[i_, a_] := (i - 1) KK + a;
siteOf[m_] := Quotient[m - 1, KK] + 1; indexOf[m_] := Mod[m - 1, KK] + 1;
clean[s_] := Select[Together /@ s, # =!= 0 &];
plus[l_List] := If[l === {}, <||>, clean[Merge[l, Total]]];
times[c_, s_] := If[c === 0, <||>, (c #) & /@ s];
jw[k_, m_] := If[pm[[m]] == 1, (-1)^(Take[k, m - 1] . Take[pm, m - 1]), 1];
create[m_][s_] := Association@KeyValueMap[Function[{k, c},
     If[pm[[m]] == 1 && k[[m]] == 1, Nothing, ReplacePart[k, m -> k[[m]] + 1] -> c jw[k, m]]], s];
annihilate[m_][s_] := Association@KeyValueMap[Function[{k, c},
     If[k[[m]] == 0, Nothing, ReplacePart[k, m -> k[[m]] - 1] -> c jw[k, m] If[pm[[m]] == 1, 1, k[[m]]]]], s];
sgn[a_] := (-1)^pr[[a]];
abar[i_, a_][s_] := If[MemberQ[dot, a], times[-sgn[a], annihilate[mode[i, a]][s]], create[mode[i, a]][s]];
aop[i_, a_][s_] := If[MemberQ[dot, a], create[mode[i, a]][s], annihilate[mode[i, a]][s]];
J[i_, a_, b_][s_] := abar[i, a][aop[i, b][s]];                      (* generators J^A_B at site i *)
Lop[i_, a_, c_, u_][s_] := plus[{If[a == c, times[u, s], <||>], times[sgn[c], J[i, a, c][s]]}];
sameQ[x_, y_] := Length[plus[{x, times[-1, y]}]] == 0;
(* substitution: a creation operator at site i with index a becomes Sum c * creation operator at site j,
   for {j, c} in f[i, a] *)
substitute[f_][s_] := plus@KeyValueMap[Function[{k, c0}, Module[{st = vac},
      Do[Do[st = plus[times[#[[2]], create[mode[#[[1]], indexOf[m]]][st]] & /@ f[siteOf[m], indexOf[m]]], {k[[m]]}],
        {m, Length[k], 1, -1}]; times[c0, st]]], s];
(* harmonic action on sites p, q: Sum_I coef[I, N] (-1)^((k+l)(m+n)) Hop_{k,l,m,n} with k+n = l+m = I *)

(* sites 1..k carry the dual oscillators b, sites k+1..n the symmetric ones a. In terms of w: w-bar = a-bar, w = a (symmetric);
   w = -(-1)^A b-bar, w-bar = b (dual). *)
setChain[p_List, duals_List, n_] := (setFock[n, p]; dual = duals; NM = Count[p, 0] - Count[p, 1]);
wbar[i_, a_][s_] := If[MemberQ[dual, i], annihilate[mode[i, a]][s], create[mode[i, a]][s]];
wop[i_, a_][s_] := If[MemberQ[dual, i], times[-sgn[a], create[mode[i, a]][s]], annihilate[mode[i, a]][s]];
number[i_][s_] := plus@Table[wbar[i, a][wop[i, a][s]], {a, KK}];
(* script L(u, v) = u - v + Sum (-1)^b e_ab wbar_b w_a ; matrix element a, b *)
lax[i_, a_, b_, uv_][s_] := plus[{If[a == b, times[uv, s], <||>], times[sgn[b], wbar[i, b][wop[i, a][s]]]}];
(* a chain of Lax operators acting on a state: rows a, columns b; uv[[i]] = u - v_i *)
monodromy[uv_][s_] := Module[{m = Table[If[a == b, s, <||>], {a, KK}, {b, KK}]},
   (* M_ab = Sum L1_ac L2_cd ... ; act with the last site first *)
   Do[m = Table[plus@Table[times[(-1)^((pr[[a]] + pr[[c]]) (pr[[c]] + pr[[b]])), lax[i, a, c, uv[[i]]][m[[c, b]]]], {c, KK}], {a, KK}, {b, KK}], {i, Length[uv], 1, -1}]; m];
norm[uv_] := Times @@ Table[If[MemberQ[dual, i], 1/(uv[[i]] - 1), 1/uv[[i]]], {i, Length[uv]}];
yangianQ[uv_, s_] := Length[s] > 0 && Module[{m = monodromy[uv][s], f = norm[uv]}, And @@ Flatten@Table[sameQ[times[f, m[[a, b]]], If[a == b, s, <||>]], {a, KK}, {b, KK}]];
bstep[i_, j_][s_] := times[-1, plus@Table[wbar[j, a][wop[i, a][s]], {a, KK}]];
bop[i_, j_, u_Integer][s_] := Nest[bstep[i, j], s, u];
dotba[i_, j_][s_] := plus@Table[create[mode[j, a]][create[mode[i, a]][s]], {a, KK}];

(* minimal decomposition into transpositions with the generalized adjacency condition: breadth-first search.
   sigma = T_P ... T_2 T_1; after T_1 = (i,j) the elements between i and j must be fixed and stay untouched *)
decompose[sigma_] := decompose[sigma] = Module[{n = Length[sigma], level = {{sigma, {}, {}}}, id, done, seen = {}},
   id = Range[n];
   While[(done = SelectFirst[level, #[[1]] === id &, None]) === None,
    level = DeleteDuplicatesBy[Flatten[Function[st, Table[
          With[{s = ReplacePart[st[[1]], {i -> st[[1]][[j]], j -> st[[1]][[i]]}], mid = Range[i + 1, j - 1]},
           If[Intersection[st[[2]], {i, j}] =!= {} || s[[mid]] =!= mid, Nothing, {s, Union[st[[2]], mid], Append[st[[3]], {i, j}]}]],
          {i, n - 1}, {j, i + 1, n}]] /@ level, 2], Most]];
   done[[3]]];
barU[ts_, y_] := Module[{tau = Range[Length[y]], out = {}},
   Do[tau[[t]] = tau[[Reverse[t]]]; AppendTo[out, y[[tau[[t[[2]]]]]] - y[[tau[[t[[1]]]]]]], {t, ts}]; out];
invariant[ts_, y_] := With[{ub = barU[ts, y]}, Fold[bop[ts[[#2, 1]], ts[[#2, 2]], ub[[#2]]][#1] &, vac, Range[Length[ts], 1, -1]]];
labelsOf[sigma_, y_] := With[{inv = Ordering[sigma]}, y[[inv]] - y];                      (* y_sigma(i) + s_sigma(i) = y_i *)
vOf[sigma_, y_] := y + labelsOf[sigma, y] - Table[If[MemberQ[dual, i], NM, 0], {i, Length[y]}];
derangements[n_] := Select[Permutations[Range[n]], FreeQ[# - Range[n], 0] &];
dualSites[sigma_] := Select[Range[Length[sigma]], Ordering[sigma][[#]] > # &];

SeedRandom[14033382];
rndz := RandomInteger[{1, 60}]/RandomInteger[{3, 9}];
zeroState[s_] := Length[clean[s]] == 0;
uTest = 17/3;
section["1. Oscillators, Lax operators and the monodromy"];
algebras = {{0, 0}, {0, 0, 0}, {0, 0, 1}, {0, 1}, {0, 1, 1}};
grComm[x_, y_, px_, py_, s_] := plus[{x[y[s]], times[-(-1)^(px py), y[x[s]]]}];
test4 = <|{2, 1, 1, 0, 0, 1, 0, 1, 1} -> 1, {1, 0, 0, 2, 1, 0, 1, 0, 1} -> 3|>;
report["w and wbar satisfy the graded Heisenberg algebra at symmetric and dual sites, gl(2|1)",
  setChain[{0, 0, 1}, {1}, 3]; And @@ Flatten@Table[sameQ[grComm[wop[i, a], wbar[j, b], pr[[a]], pr[[b]], test4], If[i == j && a == b, test4, <||>]],
     {i, 3}, {j, 3}, {a, 3}, {b, 3}]];
report["highest weight states: J_aa has eigenvalues s delta_a1 (symmetric) and -s delta_a2 (dual), gl(2)",
  setChain[{0, 0}, {1}, 2]; With[{s = <|{0, 4, 3, 0} -> 1|>}, 
     (* dual generator w_b wbar_a, symmetric generator wbar_a w_b *)
     Table[Lookup[wop[1, a][wbar[1, a][s]], Key[{0, 4, 3, 0}], 0], {a, 2}] === {0, -4} && Table[Lookup[wbar[2, a][wop[2, a][s]], Key[{0, 4, 3, 0}], 0], {a, 2}] === {3, 0}]];
report["intertwining relation of the operators B_ij with two Lax operators, all types of sites, gl(2), gl(3), gl(2|1), gl(1|1), gl(1|2)",
  And @@ Flatten@Table[Module[{k = Length[p], s, y1 = 7/3, y2, uu = 11/5, rel}, y2 = y1 - pow; setChain[p, d, 2];
      (* a state on which nothing is killed too early *)
      s = <|Join[If[MemberQ[d, 1], ConstantArray[1, k] - UnitVector[k, k], If[# == 0, 3, 1] & /@ p], If[MemberQ[d, 2], If[# == 0, 3, 1] & /@ p, UnitVector[k, 1]]] -> 1|>;
      (* L_i(u, y + C_i): C_i is the number operator, acting on the state to the right *)
      chain2[ya_, yb_][st_] := Table[plus@Table[times[(-1)^((p[[a]] + p[[c]]) (p[[c]] + p[[b]])),
            plus[{laxC[1, a, c, uu - ya][laxC[2, c, b, uu - yb][st]]}]], {c, k}], {a, k}, {b, k}];
      laxC[i_, a_, b_, w_][st_] := plus[{If[a == b, plus[{times[w, st], times[-1, number[i][st]]}], <||>], times[sgn[b], wbar[i, b][wop[i, a][st]]]}];
      rel = MapThread[sameQ, {chain2[y1, y2][bop[1, 2, pow][s]], Map[bop[1, 2, pow], chain2[y2, y1][s], {2}]}, 2];
      Length[bop[1, 2, pow][s]] > 0 && And @@ Flatten[rel]], {p, algebras}, {d, {{1}, {1, 2}, {}}}, {pow, {1, 2}}]];
report["unitarity of the Lax operator and commutation of B_ij with the number operators (Appendix A)",
  And @@ Flatten@Table[Module[{k = Length[p], s, uu = 13/6, v = 2/5, lhs, c1, c2, st}, setChain[p, {1}, 2]; s = <|Join[If[# == 0, 2, 1] & /@ p, UnitVector[k, 1]] -> 1|>;
      c1[t_] := number[1][t]; c2[t_] := number[2][t];
      lhs = Table[plus@Table[times[(-1)^((p[[a]] + p[[c]]) (p[[c]] + p[[b]])),
            lax[1, a, c, uu - v][plus[{lax[1, c, b, -uu + v + 1][s], If[c == b, times[-1, c1[s]], <||>]}]]], {c, k}], {a, k}, {b, k}];
      And @@ Flatten@Table[sameQ[lhs[[a, b]], If[a == b, plus[{times[(uu - v) (-uu + v + 1), s], times[-(uu - v) + 1, c1[s]]}], <||>]], {a, k}, {b, k}] &&
       sameQ[c1[bop[1, 2, 2][s]], bop[1, 2, 2][plus[{c1[s], times[-2, s]}]]] && sameQ[c2[bop[1, 2, 2][s]], bop[1, 2, 2][plus[{c2[s], times[2, s]}]]]], {p, algebras}]];
report["relation without number operators: B_12(y1-y2) L_2(u,y2) L_1(u,y1) = L_2(u,y1) L_1(u,y2) B_12(y1-y2)",
  And @@ Flatten@Table[Module[{k = Length[p], s, uu = 13/6, y2 = 2/5, y1, prod}, y1 = y2 + pow; setChain[p, {1}, 2]; s = <|Join[ConstantArray[0, k], UnitVector[k, 1]] -> 1|>;
      prod[ya_, yb_][t_] := Table[plus@Table[times[(-1)^((p[[a]] + p[[c]]) (p[[c]] + p[[b]])), lax[2, a, c, uu - ya][lax[1, c, b, uu - yb][t]]], {c, k}], {a, k}, {b, k}];
      And @@ Flatten[MapThread[sameQ, {Map[bop[1, 2, pow], prod[y2, y1][s], {2}], prod[y1, y2][bop[1, 2, pow][s]]}, 2]]], {p, algebras}, {pow, {1, 2, 3}}]];

section["2. Algebraic Bethe ansatz for gl(2)"];
omega[s_List] := <|Flatten[Table[If[MemberQ[dual, i], {0, s[[i]]}, {s[[i]], 0}], {i, Length[s]}]] -> 1|>;
report["reference state: C = 0, and the eigenvalues of A and D that give the two Baxter equations",
  And @@ Table[Module[{k = t[[1]], s = t[[2]], n, v, uv, m, o, f}, n = Length[s]; v = Table[rndz, n]; setChain[{0, 0}, Range[k], n]; o = omega[s]; uv = uTest - v;
      m = monodromy[uv][o]; f = norm[uv];
      zeroState[times[f, m[[2, 1]]]] && sameQ[times[f, m[[1, 1]]], times[Product[(uv[[i]] + s[[i]])/uv[[i]], {i, k + 1, n}], o]] &&
       sameQ[times[f, m[[2, 2]]], times[Product[(uv[[i]] - s[[i]] - 1)/(uv[[i]] - 1), {i, k}], o]]], {t, {{1, {2, 3}}, {1, {3, 1, 2}}, {2, {1, 2, 3}}, {2, {2, 1, 1, 2}}}}]];
report["in the variables v' the second Baxter equation is Product(u - v_i^+) = Product(u - v_i^-)",
  Module[{k = 2, n = 5, s = Array[ss, 5], v = Array[vv, 5], vp, fr, lhs},
    vp = Table[If[i <= k, v[[i]] + s[[i]]/2 + 2, v[[i]] - s[[i]]/2], {i, n}]; fr = Table[If[i <= k, -s[[i]], s[[i]]], {i, n}];
    lhs = Product[(u - v[[i]] - s[[i]] - 2)/(u - v[[i]] - 2), {i, k}] Product[(u - v[[i]] + s[[i]])/(u - v[[i]]), {i, k + 1, n}];
    Together[lhs - Product[(u - vp[[i]] + fr[[i]]/2)/(u - vp[[i]] - fr[[i]]/2), {i, n}]] === 0]];
(* Bethe roots: strings u = v_i + 1 + m, m = 1..s_i, for the dual sites *)
dotba[i_, j_][s_] := plus@Table[create[mode[j, a]][create[mode[i, a]][s]], {a, KK}];
roots[v_, s_] := Flatten[Table[v[[i]] + 1 + m, {i, Length[dual]}, {m, s[[i]]}]];
report["Bethe roots: strings of length s_i solve Q(u)/Q(u+1) = delta(u)",
  Module[{v = {v1, v2}, s = {3, 2}, q}, dual = {1, 2}; q[x_] := Times @@ (x - roots[v, s]);
    Together[q[u]/q[u + 1] - Product[(u - v[[i]] - s[[i]] - 1)/(u - v[[i]] - 1), {i, 2}]] === 0]];
(* A root may coincide with a pole of the normalised B(u); therefore the roots are shifted by eps and the leading term is taken *)
betheVector[v_, s_] := Module[{st, low}, st = Expand /@ Fold[Function[{x, r}, monodromy[r + eps - v][x][[1, 2]]], omega[s], roots[v, s]];
   low = Min[Exponent[#, eps, Min] & /@ Values[st]]; clean[Coefficient[#, eps, low] & /@ st]];
proportional[a_, b_] := Length[a] > 0 && Length[b] > 0 && With[{k = First[Keys[b]]}, KeyExistsQ[a, k] && sameQ[a, times[a[k]/b[k], b]]];
gammaRatio[x_, z_] := Pochhammer[z + 1, x - z - 1];      (* Gamma(x)/Gamma(z+1), an overall normalisation *)
psi42[s1_, s2_, z_] := plus@Table[times[1/((s1 - k)! (s2 - k)! k! gammaRatio[z - s1 + k + 1, z]),
      Nest[dotba[1, 3], Nest[dotba[2, 4], Nest[dotba[2, 3], Nest[dotba[1, 4], vac, k], k], s2 - k], s1 - k]], {k, 0, Min[s1, s2]}];
report["Bethe vectors for (n,k) = (2,1), (3,1), (3,2) are the printed products",
  (setChain[{0, 0}, {1}, 2]; With[{sg = {2, 1}, y = {3, 0}}, proportional[betheVector[vOf[sg, y], Abs[labelsOf[sg, y]]], Nest[dotba[1, 2], vac, 3]]]) &&
   (setChain[{0, 0}, {1}, 3]; With[{sg = {2, 3, 1}, y = {3, 1, 0}}, proportional[betheVector[vOf[sg, y], Abs[labelsOf[sg, y]]], Nest[dotba[1, 2], Nest[dotba[1, 3], vac, 1], 2]]]) &&
   (setChain[{0, 0}, {1, 2}, 3]; With[{sg = {3, 1, 2}, y = {3, 1, 0}}, proportional[betheVector[vOf[sg, y], Abs[labelsOf[sg, y]]], Nest[dotba[1, 3], Nest[dotba[2, 3], vac, 1], 2]]])];
yFour[s1_, s2_, z_] := {z, 0, z - s1, -s2};
report["Bethe vector for (4,2) is the harmonic R-matrix, with z = y_1 - y_2 a free complex parameter",
  setChain[{0, 0}, {1, 2}, 4]; And @@ Table[With[{y = yFour[t[[1]], t[[2]], t[[3]]], sg = {3, 4, 1, 2}}, labelsOf[sg, y] === {-t[[1]], -t[[2]], t[[1]], t[[2]]} &&
      proportional[betheVector[vOf[sg, y], Abs[labelsOf[sg, y]]], psi42 @@ t]], {t, {{1, 1, 2/7}, {2, 1, 2/7}, {1, 2, -3/5}, {2, 2, 1/3 + I/2}}}]];
report["the harmonic R-matrix is Yangian invariant for complex z, gl(2) and gl(3)",
  And @@ Flatten@Table[setChain[p, {1, 2}, 4]; With[{y = yFour @@ t}, yangianQ[uTest - vOf[{3, 4, 1, 2}, y], psi42 @@ t]], {p, {{0, 0}, {0, 0, 0}}}, {t, {{1, 1, 2/7}, {2, 1, 1/3 + I/2}, {2, 2, 2/7}}}]];

section["3. Operators B_ij"];
report["the products of B-operators for (3,1), (3,2) and (4,2), with the printed prefactor",
  setChain[{0, 0}, {1}, 3]; ok1 = sameQ[bop[1, 2, 2][bop[1, 3, 3][vac]], Nest[dotba[1, 2], Nest[dotba[1, 3], vac, 3], 2]];
  setChain[{0, 0}, {1, 2}, 3]; ok2 = sameQ[bop[1, 3, 2][bop[2, 3, 3][vac]], Nest[dotba[1, 3], Nest[dotba[2, 3], vac, 3], 2]] &&
    proportional[bop[1, 2, 2][bop[2, 3, 5][vac]], bop[1, 3, 2][bop[2, 3, 3][vac]]];
  setChain[{0, 0}, {1, 2}, 4]; ok3 = And @@ Table[With[{s1 = t[[1]], s2 = t[[2]], z = t[[3]]},
      sameQ[times[1/(s1! s2! z!), bop[1, 2, z][bop[2, 3, s1][bop[1, 2, s1 - z][bop[2, 4, s2][vac]]]]],
       plus@Table[If[z - s1 + k < 0, <||>, times[1/((s1 - k)! (s2 - k)! k! (z - s1 + k)!),
           Nest[dotba[1, 3], Nest[dotba[2, 4], Nest[dotba[2, 3], Nest[dotba[1, 4], vac, k], k], s2 - k], s1 - k]]], {k, 0, Min[s1, s2]}]]], {t, {{1, 1, 1}, {2, 2, 1}, {2, 3, 1}, {3, 2, 2}, {2, 2, 2}}}];
  ok1 && ok2 && ok3];
report["first step of the derivation: (b1.b2)^(s1-z) on (b2.a4)^s2 gives Gamma(s2+1)/Gamma(s2-s1+z+1) times the printed product",
  setChain[{0, 0}, {1, 2}, 4]; And @@ Table[With[{s1 = t[[1]], s2 = t[[2]], z = t[[3]]}, sameQ[bop[1, 2, s1 - z][Nest[dotba[2, 4], vac, s2]],
       times[s2!/(s2 - s1 + z)!, Nest[dotba[2, 4], Nest[dotba[1, 4], vac, s1 - z], s2 - s1 + z]]]], {t, {{2, 2, 1}, {3, 3, 1}, {3, 2, 2}}}]];
report["integral representation of (-x)^u over the Hankel contour",
  And @@ Table[Module[{f, xx = 7/5, r = 1/2, v},   (* e^(alpha x) with x = -xx, along both sides of the cut and around 0 *)
      f[al_, phase_] := Exp[-al xx] Exp[-(1 + u0) (Log[Abs[al]] + I phase)];
      v = NIntegrate[f[a, -Pi] , {a, Infinity, r}, WorkingPrecision -> 25] + NIntegrate[Exp[-r Exp[I ph] xx] Exp[-(1 + u0) (Log[r] + I (ph - Pi))] I r Exp[I ph], {ph, 0, 2 Pi}, WorkingPrecision -> 25] +
        NIntegrate[f[a, Pi], {a, r, Infinity}, WorkingPrecision -> 25];
      Abs[-Gamma[u0 + 1]/(2 Pi I) v - xx^u0] < 10^-10], {u0, {2/3, 5/2, 2, -3/4}}]];

section["4. A Yangian invariant for every permutation"];
yn = <|2 -> {2, 0}, 3 -> {3, 1, 0}, 4 -> {4, 2, 1, 0}, 5 -> {5, 4, 2, 1, 0}, 6 -> {6, 4, 3, 2, 1, 0}|>;
checkPerm[sg_, p_, y_] := (setChain[p, dualSites[sg], Length[sg]]; yangianQ[uTest - vOf[sg, y], invariant[decompose[sg], y]]);
report["decomposition of the shift i -> i + k into k(n-k) adjacent transpositions; the printed examples",
  And @@ Flatten@Table[Length[decompose[Mod[Range[n] + k, n, 1]]] === k (n - k), {n, 2, 5}, {k, n - 1}] &&
   decompose[{2, 3, 1}] === {{1, 2}, {1, 3}} && decompose[{3, 1, 2}] === {{1, 2}, {2, 3}} && decompose[{3, 4, 1, 2}] === {{1, 2}, {2, 3}, {1, 2}, {2, 4}} &&
   decompose[{3, 4, 5, 1, 2}] === {{1, 2}, {2, 3}, {1, 2}, {2, 4}, {1, 2}, {2, 5}} &&
   With[{ts = {{1, 2}, {2, 3}, {1, 2}, {3, 4}, {2, 3}, {3, 5}}}, Fold[#1 /. Thread[#2 -> Reverse[#2]] &, Range[5], ts] === {4, 5, 1, 2, 3} && Length[ts] === Length[decompose[{4, 5, 1, 2, 3}]]]];
report["gl(2): M(u) Psi = Psi for all permutations without fixed points, n = 2, ..., " <> ToString[nmax],
  And @@ Flatten@Table[checkPerm[sg, {0, 0}, yn[n]], {n, 2, nmax}, {sg, derangements[n]}],
  ToString[Total[Length[derangements[#]] & /@ Range[2, nmax]]] <> " permutations; dual representations at the sites with sigma^-1(i) > i"];
report["the same for gl(1|1) and gl(1|2), n = 2, ..., 4", And @@ Flatten@Table[checkPerm[sg, p, yn[n]], {p, {{0, 1}, {0, 1, 1}}}, {n, 2, 4}, {sg, derangements[n]}]];
report["the same for gl(2|1) and gl(3), n = 2, ..., 4", And @@ Flatten@Table[checkPerm[sg, p, yn[n]], {p, {{0, 0, 1}, {0, 0, 0}}}, {n, 2, 4}, {sg, derangements[n]}]];
report["the shifts for n = 5, k = 2 and k = 3 in gl(2|1)", And @@ (checkPerm[#, {0, 0, 1}, yn[5]] & /@ {{3, 4, 5, 1, 2}, {4, 5, 1, 2, 3}})];
report["number of dual sites = number of i with sigma(i) < i; for the shifts they are the first k sites",
  And @@ Flatten@Table[Length[dualSites[sg]] === Count[sg - Range[n], _?Negative], {n, 2, 5}, {sg, derangements[n]}] &&
   And @@ Flatten@Table[dualSites[Mod[Range[n] + k, n, 1]] === Range[k], {n, 2, 6}, {k, n - 1}]];
report["the parameters matter: exchanging two inhomogeneities destroys the invariance",
  setChain[{0, 0}, {1, 2}, 4]; With[{sg = {3, 4, 1, 2}, y = yn[4]}, ! yangianQ[uTest - vOf[sg, y][[{2, 1, 3, 4}]], invariant[decompose[sg], y]] && ! yangianQ[uTest - vOf[sg, y][[{1, 2, 4, 3}]], invariant[decompose[sg], y]]]];

section["5. Integral representations"];
(* B_ij(u) -> Integral d alpha / alpha^(1+u) of the shift W_i -> W_i + alpha W_j *)
cMatrix[ts_, k_, n_] := Module[{sub = Table[ww[i], {i, k}]}, Do[sub = sub /. ww[ts[[p, 1]]] -> ww[ts[[p, 1]]] + al[p] ww[ts[[p, 2]]], {p, Length[ts], 1, -1}];
   RowReduce[Table[Coefficient[Expand[sub[[i]]], ww[j]], {i, k}, {j, n}]]];
faces = <|{3, 4, 1, 2} -> {c[2, 3] -> f[2], c[1, 3] -> f[1] f[2], c[2, 4] -> f[2] f[4], c[1, 4] -> (1 + f[3]) f[1] f[2] f[4]},
   {3, 4, 5, 1, 2} -> {c[2, 3] -> f[2], c[1, 3] -> f[1] f[2], c[2, 4] -> f[2] f[4], c[1, 4] -> (1 + f[3]) f[1] f[2] f[4], c[2, 5] -> f[2] f[4] f[6],
     c[1, 5] -> (1 + f[3] + f[3] f[5]) f[1] f[2] f[4] f[6]},
   {4, 5, 1, 2, 3} -> {c[1, 4] -> f[1] f[2] f[4], c[2, 4] -> f[2] f[4], c[3, 4] -> f[4], c[3, 5] -> f[4] f[6], c[2, 5] -> f[2] f[4] f[6] (1 + f[5]),
     c[1, 5] -> f[1] f[2] f[4] f[6] (1 + f[5] + f[3] f[5])},
   {2, 3, 1} -> {c[1, 2] -> f[1], c[1, 3] -> f[2]}, {3, 1, 2} -> {c[1, 3] -> f[1], c[2, 3] -> f[2]}|>;
(* the measure Product d alpha/alpha^(1+u) in the variables f, compared with Product df/f^(1+e) *)
sameMeasure[sg_, ts_, k_, expo_] := Module[{n = Length[sg], P = Length[ts], cm, alv, sol, pt, y, lab, ub, e, jac, g, fv},
   y = Table[rndz/10, n]; lab = labelsOf[sg, y]; ub = barU[ts, y]; e = expo[lab, y];
   cm = cMatrix[ts, k, n]; alv = Table[al[p], {p, P}]; pt = Thread[alv -> Table[Abs[rndz], P]];
   sol = SelectFirst[Solve[Table[r[[1]] /. c[a_, b_] :> (cm[[a, b]] /. pt), {r, faces[sg]}] == (Last /@ faces[sg]), Table[f[p], {p, P}]], True &];
   fv = Table[f[p], {p, P}] /. sol;
   g = Last /@ faces[sg]; jac = Det[D[First /@ faces[sg] /. c[a_, b_] :> cm[[a, b]], {alv}] /. pt]/Det[D[g, {Table[f[p], {p, P}]}] /. sol];
   Abs[Total[(-1 - ub) Log[N[alv /. pt, 40]]] - Log[N[Abs[jac], 40]] + Total[e Log[N[Abs[fv], 40]]]] < 10^-20];
report["(3,1) and (3,2): the measures in the variables c",
  And @@ Table[sameMeasure[{2, 3, 1}, {{1, 2}, {1, 3}}, 1, Function[{s, y}, {1 + s[[2]], 1 + s[[3]]}]] &&
     sameMeasure[{3, 1, 2}, {{1, 2}, {2, 3}}, 2, Function[{s, y}, {1 - s[[1]], 1 - s[[2]]}]], 3]];
report["(4,2): matrix C(f) and the measure in the face variables, with the spectral parameter z",
  And @@ Table[sameMeasure[{3, 4, 1, 2}, {{1, 2}, {2, 3}, {1, 2}, {2, 4}}, 2, Function[{s, y}, {1 - s[[1]], 1 - s[[1]] - s[[2]], 1 - (y[[1]] - y[[2]]) - s[[1]], 1 - s[[2]]}]], 3]];
report["(5,2): matrix C(f) and the measure", And @@ Table[sameMeasure[{3, 4, 5, 1, 2}, {{1, 2}, {2, 3}, {1, 2}, {2, 4}, {1, 2}, {2, 5}}, 2,
     Function[{s, y}, {1 - s[[1]], 1 - s[[1]] - s[[2]], 1 + s[[4]], 1 + s[[4]] + s[[5]], 1 - s[[1]] - s[[3]], 1 + s[[5]]}]], 3]];
report["(5,3): matrix C(f) and the measure", And @@ Table[sameMeasure[{4, 5, 1, 2, 3}, {{1, 2}, {2, 3}, {1, 2}, {3, 4}, {2, 3}, {3, 5}}, 3,
     Function[{s, y}, {1 - s[[1]], 1 - s[[1]] - s[[2]], 1 + s[[3]] + s[[5]], 1 + s[[4]] + s[[5]], 1 - s[[2]], 1 + s[[5]]}]], 3]];
report["arguments of the B-operators in terms of the representation labels, for all examples",
  And @@ Table[Module[{y, s, z}, y = Table[rndz, 5];
      s = labelsOf[{3, 4, 5, 1, 2}, y]; barU[{{1, 2}, {2, 3}, {1, 2}, {2, 4}, {1, 2}, {2, 5}}, y] === {-s[[1]] - s[[4]], s[[3]], -s[[2]] - s[[5]], s[[4]], -s[[1]] - s[[3]], s[[5]]} &&
       (s = labelsOf[{4, 5, 1, 2, 3}, y]; barU[{{1, 2}, {2, 3}, {1, 2}, {3, 4}, {2, 3}, {3, 5}}, y] === {s[[2]] + s[[4]], -s[[1]], s[[3]] + s[[5]], s[[4]], -s[[2]], s[[5]]}) &&
       (y = y[[;; 4]]; s = labelsOf[{3, 4, 1, 2}, y]; z = y[[1]] - y[[2]]; barU[{{1, 2}, {2, 3}, {1, 2}, {2, 4}}, y] === {z, -s[[1]], -z - s[[1]], -s[[2]]}) &&
       (y = y[[;; 3]]; s = labelsOf[{2, 3, 1}, y]; barU[{{1, 2}, {1, 3}}, y] === {s[[2]], s[[3]]}) && (s = labelsOf[{3, 1, 2}, y]; barU[{{1, 2}, {2, 3}}, y] === {-s[[1]], s[[3]]})], 3]];

Print["\nSummary: ", passed, " passed, ", failed, " failed   (", Round[AbsoluteTime[] - start], " s)"];
End[];
If[Global`runAsScript, Exit[If[Check14033382`failed == 0, 0, 1]]];
