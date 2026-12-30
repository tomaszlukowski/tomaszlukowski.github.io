(* ::Package:: *)
(* SPDX-License-Identifier: MIT -- Copyright (c) 2026 Tomasz Lukowski *)

(* =====================================================================
   Checks for arXiv:1407.6736
   L. Ferro, T. Lukowski, M. Staudacher,
   "N=4 scattering amplitudes and the deformed Grassmannian"

   Command line:  wolframscript -file check_1407.6736.wl
                  wolframscript -file check_1407.6736.wl 7   (slower)
   Notebook:      Get["check_1407.6736.wl"]
                  maxPoints = 7; Get["check_1407.6736.wl"]

   maxPoints (5, 6 or 7, default 6) is the largest number of points in the test of Yangian invariance.
   ===================================================================== *)

Global`runAsScript = Length[$ScriptCommandLine] > 0 &&
  StringEndsQ[First[$ScriptCommandLine], "check_1407.6736.wl"];
If[Global`runAsScript && Length[$ScriptCommandLine] > 1,
  Global`maxPoints = If[StringMatchQ[$ScriptCommandLine[[2]], DigitCharacter ..],
    ToExpression[$ScriptCommandLine[[2]]], $Failed]];
If[! ValueQ[Global`maxPoints], Global`maxPoints = 6];

Begin["Check14076736`"];

nmax = Global`maxPoints;
If[! MemberQ[{5, 6, 7}, nmax], Print["maxPoints must be 5, 6 or 7."];
  If[Global`runAsScript, Exit[2], Abort[]]];
start = AbsoluteTime[];
passed = 0; failed = 0;
section[t_] := Print["\n", t];
report[name_, ok_, detail_: ""] := (
  If[TrueQ[ok], passed++, failed++];
  Print[If[TrueQ[ok], "  PASS  ", "  FAIL  "], name];
  If[detail =!= "", Print["          ", detail]]);
Print["arXiv:1407.6736  -  checks"];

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

SeedRandom[14076736];
rnd := RandomInteger[{1, 40}]/RandomInteger[{1, 9}];
minor[c_, l_] := Det[c[[All, Mod[l, Length[c[[1]]], 1]]]];
closeQ[a_, b_, eps_: 10^-20] := Abs[a/b - 1] < eps;
ang[a_, b_] := a[[1]] b[[2]] - a[[2]] b[[1]];

section["1. Deformed Grassmannian integral"];
(* parameters: v^-_j random, v^+_(j+k) = v^-_j *)
deform[n_, k_] := Module[{vm = Table[(rnd - 3)/5, n], vp}, vp = Table[vm[[Mod[j - k, n, 1]]], {j, n}]; <|"-" -> vm, "+" -> vp, "v" -> (vp + vm)/2, "c" -> vp - vm|>];
powers[d_, k_] := With[{n = Length[d["v"]]}, Table[1 + d["+"][[Mod[i + k - 1, n, 1]]] - d["-"][[i]], {i, n}]];       (* power of the minor (i, ..., i+k-1) *)
(* level-one generators on the integral in the gauge C = (1 | -c): conditions on the measure F = Product (minor)^(-power).
   With the generators of the paper, -Sum v_j J_j appears; the conditions are the coefficients of W_i d/dW_a *)
yangian[n_, k_, pw_, v_, cv_] := Module[{cs, vars, F, d, cn, Fab, Fij, pt},
   vars = Table[cc[a, i], {a, k}, {i, k + 1, n}]; cs = Table[If[j <= k, KroneckerDelta[a, j], -cc[a, j]], {a, k}, {j, n}];
   pt = Thread[Flatten[vars] -> cv]; F = -Sum[pw[[i]] Log[minor[cs, Range[i, i + k - 1]]], {i, n}];
   d = Association@Flatten@Table[{b, i} -> (D[F, cc[b, i]] /. pt), {b, k}, {i, k + 1, n}]; cn[a_, i_] := cc[a, i] /. pt;
   Fab[a_, b_] := Sum[cn[a, i] d[{b, i}], {i, k + 1, n}]; Fij[i_, j_] := Sum[cn[a, i] d[{a, j}], {a, k}];
   Table[-(n - 2 i + 2 a)/2 - v[[i]] + v[[a]] + Sum[If[b == a, 0, Sign[b - a] Fab[a, b] cn[b, i]/cn[a, i]], {b, k}]/2 +
      Sum[If[j == i, 0, Sign[i - j] Fij[i, j] cn[a, j]/cn[a, i]], {j, k + 1, n}]/2, {a, k}, {i, k + 1, n}]];
cases = Select[Flatten[Table[{n, k}, {n, 4, nmax}, {k, 2, n - 2}], 1], #[[2]] <= 4 &];
report["Yangian invariance with v^+_(j+k) = v^-_j, for (n,k) with n = 4, ..., " <> ToString[nmax] <> " and 2 <= k <= min(4, n-2)",
  And @@ Table[Module[{n = p[[1]], k = p[[2]], d}, d = deform[n, k];
      Union[Flatten[yangian[n, k, powers[d, k], d["v"], Table[rnd, k (n - k)]]]] === {0}], {p, cases}]];
report["the condition is necessary: general powers of the minors, with Sum gamma = 0, fix v_j up to a common shift",
  And @@ Table[Module[{n = p[[1]], k = p[[2]], g, v, sol, c, vm}, g = Table[(rnd - 3)/5, n]; g[[n]] = -Total[Most[g]];
      v = Array[vv, n]; sol = Solve[Thread[Flatten[Table[yangian[n, k, 1 - g, v, Table[rnd, k (n - k)]], {2}]] == 0] /. vv[1] -> 0, Rest[v]];
      (* gamma_j = v^-_j - v^-_(j-1) and v^+_(j+k) = v^-_j *)
      vm = Accumulate[g]; c = Table[(vm[[Mod[j - k, n, 1]]] + vm[[j]])/2, {j, n}];
      Length[sol] === 1 && (v /. vv[1] -> 0 /. First[sol]) === c - c[[1]]], {p, {{4, 2}, {5, 2}, {5, 3}, {6, 3}}}]];
report["violating v^+_(j+k) = v^-_j destroys the invariance", Module[{d = deform[6, 3], pw}, pw = powers[d, 3]; pw[[1]] += 1/3; pw[[2]] -= 1/3;
    Union[Flatten[yangian[6, 3, pw, d["v"], Table[rnd, 9]]]] =!= {0}]];
report["GL(k) invariance: the powers of the minors add up to n, for n = 4, ..., 9", And @@ Flatten@Table[Total[powers[deform[n, k], k]] === n, {n, 4, 9}, {k, 2, n - 2}]];
report["weight of the integral under W_j -> t W_j: W_j d/dW_j = c_j = v^+_j - v^-_j, so that the operator C_j has eigenvalue -c_j",
  And @@ Flatten@Table[Module[{d = deform[n, k], pw}, pw = powers[d, k];
      Table[Sum[pw[[Mod[i, n, 1]]], {i, j - k + 1, j}] - k, {j, n}] === d["c"]], {n, 4, 8}, {k, 2, n - 2}],
  "the paper defines C_j = -W_j d/dW_j"];
report["the same from the deformed MHV amplitude in spinor variables, C_j = 2 + lambda d/dlambda - ...",
  And @@ Table[Module[{d = deform[n, 2]}, Table[2 - (1 + d["+"][[j]] - d["-"][[Mod[j - 1, n, 1]]]) - (1 + d["+"][[Mod[j + 1, n, 1]]] - d["-"][[j]]), {j, n}] === -d["c"]], {n, 4, 8}]];

section["2. Momentum twistors"];
(* C contains the lambda plane as its first two rows; Chat = (other rows) . Q *)
qMatrix[la_] := With[{n = Length[la]}, Table[With[{p = Mod[i - 1, n, 1], q = Mod[i + 1, n, 1]},
     Which[j == p, 1/ang[la[[p]], la[[i]]], j == i, ang[la[[q]], la[[p]]]/(ang[la[[p]], la[[i]]] ang[la[[i]], la[[q]]]), j == q, 1/ang[la[[i]], la[[q]]], True, 0]], {i, n}, {j, n}]];
signed[la_, i_] := With[{n = Length[la]}, ang[la[[Mod[i, n, 1]]], la[[Mod[i + 1, n, 1]]]]];
report["relation between the minors of C and Chat, up to a common constant and signs",
  And @@ Table[Module[{n = p[[1]], k = p[[2]], la, rest, C0, Ch, r}, la = Table[{rnd, rnd}, n]; rest = Table[rnd, k - 2, n];
      C0 = Join[Transpose[la], rest]; Ch = rest . qMatrix[la];
      r = Table[Abs[minor[Ch, Range[i + 1, i + k - 2]] Product[signed[la, m], {m, i, i + k - 2}]/minor[C0, Range[i, i + k - 1]]], {i, n}]; Length[Union[r]] === 1], {p, {{5, 3}, {6, 3}, {6, 4}, {7, 3}, {7, 4}, {8, 5}}}]];
report["the change of variables gives the printed powers of <j,j+1> and of the minors of Chat",
  And @@ Flatten@Table[Module[{d = deform[n, k], pw, kh = k - 2, m}, pw = powers[d, k]; m[i_] := Mod[i, n, 1];
      Table[Sum[pw[[m[i]]], {i, j - k + 2, j}] - (k - 2), {j, n}] === Table[1 + d["+"][[m[j + 1]]] - d["-"][[j]], {j, n}] &&
       Table[pw[[m[i - 1]]], {i, n}] === Table[1 + d["+"][[m[i + kh]]] - d["-"][[m[i - 1]]], {i, n}]], {n, 5, 8}, {k, 3, n - 2}]];
bra[z_, l__] := Det[z[[{l}]]];
(* Grassmann delta functions: delta^(0|4)(Sum b_i chi_i) is a product over A = 1..4 of linear forms; each component is multilinear,
   so that identities can be tested with four independent sets of numbers chi_i^A *)
fermi[b_, chi_] := Times @@ (b . chi);
rInv[z_, chi_, l_List, al_: 0] := Module[{b = Table[Det[z[[RotateLeft[l, j][[;; 4]]]]], {j, 0, 4}], who = Table[RotateLeft[l, j][[5]], {j, 0, 4}]},
   fermi[b, chi[[who]]]/Times @@ (b) If[al === 0, 1, Times @@ (Abs[b]^(al[[who]]))]];
random[n_] := {Table[rnd, n, 4], Table[rnd, n, 4]};
report["five points: the integral localizes on the deformed R-invariant with the printed powers",
  And @@ Table[Module[{z, chi, d = deform[5, 3], al, c, val, b, pr0}, {z, chi} = N[random[5], 40];
      al = Table[d["-"][[Mod[i - 1, 5, 1]]] - d["+"][[Mod[i + 1, 5, 1]]], {i, 5}];
      c = Prepend[-z[[1]] . Inverse[z[[2 ;; 5]]], 1];                               (* Z_1 + Sum c_i Z_i = 0 *)
      val = fermi[c, chi]/Abs[bra[z, 2, 3, 4, 5]] Product[Abs[c[[i]]]^(al[[i]] - 1), {i, 2, 5}];
      pr0 = Abs[bra[z, 1, 2, 3, 4]]^-(1 + d["+"][[1]] - d["-"][[4]]) Abs[bra[z, 5, 1, 2, 3]]^-(1 + d["+"][[5]] - d["-"][[3]]) Abs[bra[z, 4, 5, 1, 2]]^-(1 + d["+"][[4]] - d["-"][[2]]) *
        Abs[bra[z, 3, 4, 5, 1]]^-(1 + d["+"][[3]] - d["-"][[1]]) Abs[bra[z, 2, 3, 4, 5]]^-(1 + d["+"][[2]] - d["-"][[5]]);
      closeQ[Abs[val], Abs[pr0 rInv[z, chi, Range[5]] Times @@ Table[Det[z[[RotateLeft[Range[5], j][[;; 4]]]]], {j, 0, 4}]]]], 4]];
report["six points: the BCFW form equals the 6-cyclic form", And @@ Table[Module[{z, chi, r}, {z, chi} = random[6]; r[l__] := rInv[z, chi, {l}];
      r[1, 2, 3, 4, 5] + r[1, 2, 3, 5, 6] + r[1, 3, 4, 5, 6] === (r[1, 2, 3, 4, 5] + r[2, 3, 4, 5, 6] + r[3, 4, 5, 6, 1] + r[4, 5, 6, 1, 2] + r[5, 6, 1, 2, 3] + r[6, 1, 2, 3, 4])/2], 5]];

section["3. Construction with B-operators, and the level-one generators on explicit states"];
long[n_, k_] := Flatten[Table[{m + j, m + j + 1}, {m, 0, k - 1}, {j, n - k, 1, -1}], 1];
shift[n_, k_] := Mod[Range[n] + k, n, 1];
small = Flatten[Table[{n, k}, {n, 3, 6}, {k, 1, n - 1}], 1];
report["decomposition of the shift i -> i + k into adjacent transpositions, n = 3, ..., 6",
  And @@ (Fold[#1 /. Thread[#2 -> Reverse[#2]] &, Range[#[[1]]], long @@ #] === shift @@ # & /@ small)];
report["arguments y_ij = v^-_i - v^-_j of the B-operators in the general formula",
  And @@ (Function[p, With[{n = p[[1]], k = p[[2]], y = Table[rnd, p[[1]]]}, barU[long[n, k], y] === Flatten[Table[y[[j]] - y[[n - k + m]], {m, k}, {j, n - k, 1, -1}]]]] /@ small)];
cMatrix[ts_, k_, n_] := Module[{sub = Table[ww[i], {i, k}]}, Do[sub = sub /. ww[ts[[p, 1]]] -> ww[ts[[p, 1]]] + al[p] ww[ts[[p, 2]]], {p, Length[ts], 1, -1}];
   RowReduce[Table[Coefficient[Expand[sub[[i]]], ww[j]], {i, k}, {j, n}]]];
report["as an integral it becomes the deformed Grassmannian integral with the printed powers of the minors, n = 3, ..., 6",
  And @@ (Function[p, Module[{n = p[[1]], k = p[[2]], ts, y, ub, c, av, pt}, ts = long[n, k]; y = Table[rnd/10, n]; ub = barU[ts, y]; c = cMatrix[ts, k, n];
        av = Table[al[q], {q, Length[ts]}]; pt = Thread[av -> Table[rnd, Length[ts]]];
        Abs[Total[(-1 - ub) Log[N[av /. pt, 40]]] - Log[N[Abs[Det[D[Flatten[c[[All, k + 1 ;;]]], {av}] /. pt]], 40]] +
            Sum[(1 + y[[Mod[i - 1, n, 1]]] - y[[i]]) Log[N[Abs[minor[c /. pt, Range[i, i + k - 1]]], 40]], {i, n}]] < 10^-20]] /@ small)];
(* psl(m|m) generators on oscillator states, and the level-one generator of the paper. The supertrace is removed. *)
jj[i_, a_, b_][s_] := plus[{wbar[i, a][wop[i, b][s]], If[a == b, times[-sgn[b]/KK, plus@Table[times[sgn[c], wbar[i, c][wop[i, c][s]]], {c, KK}]], <||>]}];
levelOne[a_, b_, v_, sign_, s_] := plus@Join[Flatten[Table[times[sgn[c]/2, plus[{jj[i, a, c][jj[j, c, b][s]], times[-1, jj[j, a, c][jj[i, c, b][s]]]}]], {j, 2, nS}, {i, 1, j - 1}, {c, KK}]],
    Table[times[sign v[[j]], jj[j, a, b][s]], {j, nS}]];
annihilated[v_, sign_, s_] := Module[{m = Table[levelOne[a, b, v, sign, s], {a, KK}, {b, KK}], str},
   str = plus@Table[times[sgn[a], m[[a, a]]], {a, KK}];
   Length[s] > 0 && And @@ Flatten@Table[Length[plus[{m[[a, b]], If[a == b, times[-sgn[a]/KK, str], <||>]}]] == 0, {a, KK}, {b, KK}]];
vals = <|3 -> {3, 1, 0}, 4 -> {4, 2, 1, 0}, 5 -> {5, 4, 2, 1, 0}|>;
onState[p_, n_, k_, test_] := (setChain[p, Range[k], n]; test[invariant[long[n, k], vals[n]], vals[n], labelsOf[shift[n, k], vals[n]]]);
states = {{{0, 1}, 3, 1}, {{0, 1}, 3, 2}, {{0, 1}, 4, 2}, {{0, 1}, 5, 2}, {{0, 1}, 5, 3}, {{0, 0, 1, 1}, 3, 1}, {{0, 0, 1, 1}, 3, 2}};
report["explicit states of psl(1|1) and psl(2|2): level-zero and level-one generators vanish for v_j = (v^+_j + v^-_j)/2",
  And @@ (onState[#[[1]], #[[2]], #[[3]], Function[{s, y, c}, annihilated[y + c/2, -1, s] &&
        And @@ Flatten@Table[Length[plus@Table[jj[i, a, b][s], {i, nS}]] == 0, {a, KK}, {b, KK}] && And @@ Table[sameQ[number[i][s], times[c[[i]], s]], {i, nS}]]] & /@ states)];
report["the opposite sign of the v_j term does not work", And @@ (onState[#[[1]], #[[2]], #[[3]], Function[{s, y, c}, ! annihilated[y + c/2, 1, s]]] & /@ Take[states, 5])];

section["4. Meromorphic continuation"];
(* the Pochhammer contour as four circles of radius 1/2 that start at c = 1/2; logarithms are continued along the path *)
pochhammerPath[f_, a1_, a2_, prec_: 25] := Module[{l0 = 0, l1 = 0, total = 0, piece},
   piece[centre_, dir_] := Module[{r = 1/2, v, c, dc, s0 = l0, s1 = l1},
      v = If[centre == 0,
        NIntegrate[c = r Exp[I dir t]; I dir c Exp[(a1 - 1) (Log[r] + I (dir t + s0)) + (a2 - 1) (Log[1 - c] + I s1)] f[c], {t, 0, Pi, 2 Pi}, WorkingPrecision -> prec],
        NIntegrate[c = 1 - r Exp[I dir t]; -I dir (1 - c) Exp[(a1 - 1) (Log[c] + I s0) + (a2 - 1) (Log[r] + I (dir t + s1))] f[c], {t, 0, Pi, 2 Pi}, WorkingPrecision -> prec]];
      If[centre == 0, l0 += 2 Pi dir, l1 += 2 Pi dir]; v];
   total = piece[0, -1] + piece[1, -1] + piece[0, 1] + piece[1, 1]; total];
(* start on the principal branch; the prefactor of the paper corresponds to another starting branch and the opposite overall sign *)
prefactor[a1_, a2_] := -(1 - Exp[-2 Pi I a1]) (1 - Exp[-2 Pi I a2]);
report["the Pochhammer contour gives Gamma(a1) Gamma(a2)/Gamma(a1+a2) for complex a1, a2, also with negative real parts",
  And @@ (closeQ[pochhammerPath[1 &, #[[1]], #[[2]]]/prefactor @@ #, Gamma[#[[1]]] Gamma[#[[2]]]/Gamma[#[[1]] + #[[2]]], 10^-10] & /@
     {{1/3, 2/5}, {-2/3, 3/5}, {-7/5, -3/7}, {1/3 + I/2, -4/3 - I/5}}), "circles: clockwise around 0 and 1, then counterclockwise around 0 and 1"];

section["5. Six points, k = 3"];
(* positive external data: points on the moment curve times a positive matrix would do; here all ordered brackets are positive *)
curve[ts_] := Table[t^m, {t, ts}, {m, 0, 3}];
six[z_] := Module[{a, b, zi}, a = {1, -bra[z, 1, 3, 4, 5]/bra[z, 2, 3, 4, 5], -bra[z, 1, 2, 4, 5]/bra[z, 3, 2, 4, 5], -bra[z, 1, 2, 3, 5]/bra[z, 4, 2, 3, 5], -bra[z, 1, 2, 3, 4]/bra[z, 5, 2, 3, 4]};
   b = {0, -bra[z, 6, 3, 4, 5]/bra[z, 2, 3, 4, 5], -bra[z, 6, 2, 4, 5]/bra[z, 3, 2, 4, 5], -bra[z, 6, 2, 3, 5]/bra[z, 4, 2, 3, 5], -bra[z, 6, 2, 3, 4]/bra[z, 5, 2, 3, 4]};
   zi = Table[If[i == 1, 0, a[[5]] b[[i]]/(b[[5]] a[[i]])], {i, 5}]; {a, b, zi, bra[z, 1, 2, 3, 4]/bra[z, 2, 3, 4, 6]}];
report["solution c_1i = a_i + b_i c_16 of the bosonic delta functions, and the change of variables c_16 = -(a_5/b_5) tau",
  And @@ Table[Module[{z = random[6][[1]], a, b, zi, r, c6 = rnd, c}, {a, b, zi, r} = six[z]; c = Append[a + b c6, c6];
      c . z === {0, 0, 0, 0} && -a[[5]]/b[[5]] === r && zi[[5]] === 1 && Together[(a + b r tau) - a (1 - zi tau)] === {0, 0, 0, 0, 0}], 4]];
(* al = alpha_1..alpha_6 with zero sum; the integrand without tau^(alpha_6-1) (1-tau)^(alpha_5-1). Powers of negative numbers: only the absolute value is raised to alpha *)
smooth[z_, chi_, al_] := Module[{a, b, zi, r}, {a, b, zi, r} = six[z];
   Function[tau, 1/bra[z, 2, 3, 4, 5] Abs[r]^al[[6]] Product[Abs[a[[i]]]^al[[i]]/a[[i]], {i, 2, 5}] Product[(1 - zi[[i]] tau)^(al[[i]] - 1), {i, 2, 4}] *
      Times @@ (Append[a (1 - zi tau), r tau] . chi)]];
integral01[z_, chi_, al_, prec_: 30] := Module[{h = smooth[z, chi, al], h0, h1}, h0 = h[0]; h1 = h[1];
   h0 Beta[al[[6]], al[[5]] + 1] + h1 Beta[al[[6]] + 1, al[[5]]] +
    NIntegrate[tau^(al[[6]] - 1) (1 - tau)^(al[[5]] - 1) (h[tau] - h0 (1 - tau) - h1 tau), {tau, 0, 1/2, 1}, WorkingPrecision -> prec, PrecisionGoal -> 12, AccuracyGoal -> 15]];
points = curve[{1, 2, 3, 5, 7, 11}/3] . {{1, 0, 0, 0}, {1, 1, 0, 0}, {1, 1, 1, 0}, {0, 1, 1, 1}};
chis = {{1, 2, -1, 3}, {2, -1, 1, 1}, {-1, 1, 3, 2}, {3, 1, 2, -2}, {1, 4, 1, 1}, {2, 1, -1, 5}};
report["kinematics: all ordered four-brackets are positive and there is no branch point between 0 and 1",
  Min[Det[points[[#]]] & /@ Subsets[Range[6], {4}]] > 0 && And @@ (# < 1 & /@ six[points][[3, 2 ;; 4]])];
base = {2/3, -1/2, 3/4, -7/6, 1/3}; AppendTo[base, -Total[base]];         (* alpha_5 = 1/3 and alpha_6 = -1/12 before rescaling *)
direction = {-2/3, 1/2, -3/4, -7/12, 2/3, 5/6};
deformedR[z_, chi_, l_, al_] := Module[{v = Table[Det[z[[RotateLeft[l, j][[;; 4]]]]], {j, 0, 4}], who = Table[RotateLeft[l, j][[5]], {j, 0, 4}]},
   fermi[v, chi[[who]]]/Times @@ v Times @@ (Abs[v]^al[[who]])];
expansion[z_, chi_, al_] := Module[{r, lg}, r[l__] := rInv[z, chi, {l}]; lg[l__] := Log[bra[z, l]];
   deformedR[z, chi, {1, 2, 3, 4, 5}, al]/al[[6]] + deformedR[z, chi, {1, 2, 3, 4, 6}, al]/al[[5]] + (r[1, 2, 3, 4, 5] + r[1, 2, 3, 4, 6]) lg[1, 2, 3, 4] -
    r[2, 3, 4, 5, 6] (lg[2, 3, 4, 6] - lg[2, 3, 4, 5]) + r[1, 3, 4, 5, 6] (lg[1, 3, 4, 6] - lg[1, 3, 4, 5]) - r[1, 2, 4, 5, 6] (lg[1, 2, 4, 6] - lg[1, 2, 4, 5]) +
    r[1, 2, 3, 5, 6] (lg[1, 2, 3, 6] - lg[1, 2, 3, 5])];
report["expansion of the integral from 0 to 1 around alpha = 0: poles, deformed R-invariants and logarithms",
  Total[direction] === 0 && Module[{d}, d[eps_] := Abs[integral01[points, chis, eps direction] - N[expansion[points, chis, eps direction], 30]]; diffs = {d[10^-3], d[10^-4], d[10^-5]};
    8 < diffs[[1]]/diffs[[2]] < 12 && 8 < diffs[[2]]/diffs[[3]] < 12], "the difference decreases linearly with alpha"];
report["the residue at alpha_6 = 0 is the deformed R-invariant for any alpha_1, ..., alpha_5; the same at alpha_5 = 0",
  And @@ Table[Module[{al = Table[rnd/20, 4], a5, a6}, a5 = Append[Append[al, -Total[al]], 0]; a6 = Join[al, {0, -Total[al]}];
      closeQ[N[smooth[points, chis, a5][0], 40], N[deformedR[points, chis, {1, 2, 3, 4, 5}, a5], 40]] &&
       closeQ[N[smooth[points, chis, a6][1], 40], N[deformedR[points, chis, {1, 2, 3, 4, 6}, a6], 40]]], 3]];
lauricella[a_, b_, g_, z_, m_: 60] := Module[{co = Table[N[Pochhammer[b[[i]], j] z[[i]]^j/j!, 40], {i, 3}, {j, 0, m}], product},
   product[u_, v_] := Table[u[[;; j]] . Reverse[v[[;; j]]], {j, m + 1}];
   Sum[Pochhammer[a, j]/Pochhammer[g, j] #[[j + 1]], {j, 0, m}] &[Fold[product, co]]];
report["type-D Lauricella function: integral representation and series", And @@ (Function[p, Module[{a = p[[1]], b = p[[2]], g = p[[3]], z = p[[4]]},
       closeQ[lauricella[a, b, g, z], Gamma[g]/(Gamma[a] Gamma[g - a]) NIntegrate[u^(a - 1) (1 - u)^(g - a - 1) Product[(1 - z[[j]] u)^-b[[j]], {j, 3}], {u, 0, 1}, WorkingPrecision -> 30, PrecisionGoal -> 14], 10^-10]]] /@
     {{4/3, {1/2, -2/3, 5/4}, 3, {2/27, 1/6, 4/9}}, {3/2, {2/5, 7/3, -1/3}, 16/5, {-1/3, 1/4, 1/5}}})];
report["the six-point integral as a combination of Lauricella functions",
  Module[{al = {-1/2, 1/3, -3/4, 1/6, 1/4, 1/2}, a, b, zi, r, poly, tt, co}, {a, b, zi, r} = six[points];
    co = CoefficientList[Expand[Times @@ (Append[a (1 - zi tt), r tt] . chis)], tt];
    Total[al] === 0 && closeQ[integral01[points, chis, al], 1/bra[points, 2, 3, 4, 5] r^al[[6]] Product[Abs[a[[i]]]^al[[i]]/a[[i]], {i, 2, 5}] *
       Sum[co[[m + 1]] Beta[al[[6]] + m, al[[5]]] lauricella[al[[6]] + m, 1 - al[[2 ;; 4]], al[[6]] + m + al[[5]], zi[[2 ;; 4]]], {m, 0, 4}], 10^-10]]];
report["the two solutions of the hypergeometric equation", And @@ Table[Module[{a = 2/7, b = 3/5, c = 4/3, w, x0 = 3/11}, w = s[a, b, c];
      Abs[(z (1 - z) D[w, {z, 2}] + (c - (1 + a + b) z) D[w, z] - a b w) /. z -> N[x0, 60]] < 10^-25],
    {s, {Hypergeometric2F1[#1, #2, #3, z] &, z^(1 - #3) Hypergeometric2F1[#1 - #3 + 1, #2 - #3 + 1, 2 - #3, z] &}}]];
report["continuation of the six-point integral with the Pochhammer contour, alpha_5 and alpha_6 negative",
  And @@ (Function[al, Total[al] === 0 && closeQ[pochhammerPath[smooth[points, chis, al], al[[6]], al[[5]]]/prefactor[al[[6]], al[[5]]], integral01[points, chis, al], 10^-8]] /@
     {{1/2, 1/3, -1/4, 3/20, -2/5, -1/3}, {-1/2, 1/3, -3/4, 1/6, 1/4, 1/2}})];

section["6. Differential equations"];
(* F = Sum f(i1,i2,i3,i4) chi^1_i1 chi^2_i2 chi^3_i3 chi^4_i4, where f(i1,...,i4) has the additional factor c_i1 c_i2 c_i3 c_i4 under the integral, so that the
   equations for F become equations for the functions f(list) of the bosonic variables. Derivatives are symmetric differences with 60 digits. *)
five[al_][z_, list_] := Module[{v = Table[Det[N[z[[RotateLeft[Range[5], j][[;; 4]]]], 60]], {j, 5}]}, Times @@ (Abs[v]^al/v) Times @@ v[[list]]];
(* tau = Sin[t]^2: for half-integer alpha_5 and alpha_6 the integrand is periodic and the sum over equidistant points converges exponentially *)
angles = Table[N[Pi (j - 1/2)/60, 60], {j, 30}];
sixIntegral[al_][z_, list_] := Module[{a, b, zi, r}, {a, b, zi, r} = six[N[z, 60]];
   1/bra[N[z, 60], 2, 3, 4, 5] Abs[r]^al[[6]]/r Sum[With[{c = Append[a (1 - zi Sin[t]^2), r Sin[t]^2]},
       Product[Abs[a[[i]] (1 - zi[[i]] Sin[t]^2)]^al[[i]]/c[[i]], {i, 2, 4}] Abs[a[[5]]]^al[[5]]/a[[5]] Cos[t]^(2 al[[5]] - 1) Sin[t]^(2 al[[6]] - 1) r *
        Times @@ c[[list]]], {t, angles}] Pi/30];
h0 = 10^-9;
shifted[z_, i_, a_, e_] := ReplacePart[z, {i, a} -> z[[i, a]] + e h0];
d1[f_, z_, l_, i_, a_] := (f[shifted[z, i, a, 1], l] - f[shifted[z, i, a, -1], l])/(2 h0);
d2[f_, z_, l_, i_, a_, j_, b_] := Sum[e1 e2 f[shifted[shifted[z, i, a, e1], j, b, e2], l], {e1, {1, -1}}, {e2, {1, -1}}]/(4 h0^2);
functions = {{five[{-1/2, 1/3, 3/4, -7/6, 7/12}], points[[;; 5]], {-1/2, 1/3, 3/4, -7/6, 7/12}}, {sixIntegral[{-7/2, -4/3, -3/4, -5/12, 7/2, 5/2}], points, {-7/2, -4/3, -3/4, -5/12, 7/2, 5/2}}};
lists = {{1, 2, 4, 5}, {3, 3, 2, 1}};
small0[x_, size_] := Abs[x] < 10^-11 Max[Abs[size], 10^-20];
everywhere[test_] := And @@ Flatten@Table[test[f[[1]], f[[2]], f[[3]], Length[f[[2]]], l], {f, functions}, {l, lists}];
report["the sum over angles agrees with the integral from 0 to 1", Module[{al = functions[[2, 3]], m},
   Total[al] === 0 && closeQ[Sum[sixIntegral[al][points, {i1, i2, i3, i4}] chis[[i1, 1]] chis[[i2, 2]] chis[[i3, 3]] chis[[i4, 4]], {i1, 6}, {i2, 6}, {i3, 6}, {i4, 6}], integral01[points, chis, al], 10^-10]]];
report["homogeneity: Z_j d/dZ_j F = -alpha_j F for the five-point function and the six-point integral",
  everywhere[Function[{f, z, al, n, l}, Table[With[{v = f[z, l]}, small0[Sum[z[[j, a]] d1[f, z, l, j, a], {a, 4}] + (Count[l, j] + al[[j]]) v, v]], {j, n}]]], "the paper has the opposite sign of alpha_j"];
report["gl(4|4) invariance: Sum_i Z_i^A d/dZ_i^B F = -(-1)^A delta^AB F",
  everywhere[Function[{f, z, al, n, l}, With[{v = f[z, l]}, {Table[small0[Sum[z[[i, a]] d1[f, z, l, i, b], {i, n}] + If[a == b, v, 0], v], {a, 4}, {b, 4}],
       Table[small0[Sum[z[[i, a]] f[z, ReplacePart[l, 1 -> i]], {i, n}], v], {a, 4}],
       Table[With[{x = d1[f, z, ReplacePart[l, 1 -> j], i, b], y = d1[f, z, ReplacePart[l, 1 -> i], j, b]}, small0[x - y, x]], {b, 4}, {i, n}, {j, i - 1}]}]]],
  "bosonic, mixed and fermionic components"];
report["second-order equations, symmetric under the exchange of i and j",
  everywhere[Function[{f, z, al, n, l}, Table[With[{x = d2[f, z, l, j, a, i, b], y = d2[f, z, l, i, a, j, b]}, small0[x - y, Abs[x] + Abs[f[z, l]]]], {i, n}, {j, i - 1}, {a, 4}, {b, a - 1}]]]];

Print["\nSummary: ", passed, " passed, ", failed, " failed   (", Round[AbsoluteTime[] - start], " s)"];
End[];
If[Global`runAsScript, Exit[If[Check14076736`failed == 0, 0, 1]]];
