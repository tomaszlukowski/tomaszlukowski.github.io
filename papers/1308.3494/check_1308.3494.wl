(* ::Package:: *)
(* SPDX-License-Identifier: MIT -- Copyright (c) 2026 Tomasz Lukowski *)

(* =====================================================================
   Checks for arXiv:1308.3494
   L. Ferro, T. Lukowski, C. Meneghelli, J. Plefka, M. Staudacher,
   "Spectral Parameters for Scattering Amplitudes in N=4 Super Yang-Mills Theory"

   Command line:  wolframscript -file check_1308.3494.wl
                  wolframscript -file check_1308.3494.wl 9   (more particles)
   Notebook:      Get["check_1308.3494.wl"]
                  maxPoints = 9; Get["check_1308.3494.wl"]

   maxPoints (5, 6, 7, 8 or 9, default 7) is the largest number of particles in the Yangian constraints.
   ===================================================================== *)

Global`runAsScript = Length[$ScriptCommandLine] > 0 &&
  StringEndsQ[First[$ScriptCommandLine], "check_1308.3494.wl"];
If[Global`runAsScript && Length[$ScriptCommandLine] > 1,
  Global`maxPoints = If[StringMatchQ[$ScriptCommandLine[[2]], DigitCharacter ..],
    ToExpression[$ScriptCommandLine[[2]]], $Failed]];
If[! ValueQ[Global`maxPoints], Global`maxPoints = 7];

Begin["Check13083494`"];

nmax = Global`maxPoints;
If[! MemberQ[{5, 6, 7, 8, 9}, nmax], Print["maxPoints must be 5, 6, 7, 8 or 9."];
  If[Global`runAsScript, Exit[2], Abort[]]];
start = AbsoluteTime[];
passed = 0; failed = 0;
section[t_] := Print["\n", t];
report[name_, ok_, detail_: ""] := (
  If[TrueQ[ok], passed++, failed++];
  Print[If[TrueQ[ok], "  PASS  ", "  FAIL  "], name];
  If[detail =!= "", Print["          ", detail]]);
Print["arXiv:1308.3494  -  checks"];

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
harmonic[coef_, p_: 1, q_: 2][s_] := plus@KeyValueMap[Function[{k0, c0}, Module[{tot, st},
      tot = Total[k0[[(p - 1) KK + 1 ;; p KK]]] + Total[k0[[(q - 1) KK + 1 ;; q KK]]];
      st = substitute[Function[{i, a}, Which[
           i == p, {{p, 1}, {q, If[MemberQ[dot, a], xl, xk]}},
           i == q, {{q, 1}, {p, If[MemberQ[dot, a], xn, xm]}}, True, {{i, 1}}]]][<|k0 -> c0|>];
      clean[Total[Function[r, With[{e = r[[1]]}, If[e[[1]] + e[[4]] == e[[2]] + e[[3]],
             r[[2]] (-1)^((e[[1]] + e[[2]]) (e[[3]] + e[[4]])) coef[e[[1]] + e[[4]], tot], 0]]] /@
           CoefficientRules[#, {xk, xl, xm, xn}]] & /@ st]]], s];
(* the two parts of the Yang-Baxter equation with one fundamental space *)
invariantQ[r_, s_] := And @@ Flatten@Table[sameQ[plus[{J[1, a, b][r[s]], J[2, a, b][r[s]]}],
      r[plus[{J[1, a, b][s], J[2, a, b][s]}]]], {a, KK}, {b, KK}];
intertwineQ[r_, z_, s_] := And @@ Flatten@Table[sameQ[
      plus@Join[Table[times[sgn[b], r[J[1, a, b][J[2, b, c][s]]]], {b, KK}],
        Table[times[-sgn[b], J[2, a, b][J[1, b, c][r[s]]]], {b, KK}]],
      times[z, plus[{J[2, a, c][r[s]], times[-1, r[J[2, a, c][s]]]}]]], {a, KK}, {c, KK}];
solvesYBE[r_, z_, s_] := invariantQ[r, s] && intertwineQ[r, z, s];
(* three-point vertices: black = sites 1,2 -> 3 (Z_1 = c_1 Z_3, Z_2 = c_2 Z_3), white = site 3 -> 1,2 *)
black = substitute[{{3, 1}} &];
white[s1_, s2_][s_] := clean[Coefficient[Coefficient[#, y1, s1], y2, s2] & /@ substitute[{{1, y1}, {2, y2}} &][s]];
blackQ[p_, q_, z_, s_] := And @@ Flatten@Table[sameQ[times[z, Lop[3, a, c, 0][black[s]]],
      plus@Table[black[Lop[p, a, b, 0][Lop[q, b, c, z][s]]], {b, KK}]], {a, KK}, {c, KK}];
whiteQ[p_, q_, z_, s_, l_] := And @@ Flatten@Table[sameQ[times[z, (white @@ l)[Lop[3, a, c, 0][s]]],
      plus@Table[Lop[p, a, b, z][Lop[q, b, c, 0][(white @@ l)[s]]], {b, KK}]], {a, KK}, {c, KK}];

section["1. Oscillator representations"];
onStates[test_, list_] := And @@ (test /@ list);
gradedComm[i_, {a_, b_}, {c_, d_}, s_] := With[{g = (pr[[a]] + pr[[b]]) (pr[[c]] + pr[[d]])},
   plus[{J[i, a, b][J[i, c, d][s]], times[-(-1)^g, J[i, c, d][J[i, a, b][s]]]}]];
algebraQ[s_] := And @@ Flatten@Table[sameQ[gradedComm[1, {a, b}, {c, d}, s],
      plus[{If[b == c, J[1, a, d][s], <||>], If[a == d, times[-(-1)^((pr[[a]] + pr[[b]]) (pr[[c]] + pr[[d]])), J[1, c, b][s]], <||>]}]],
     {a, KK}, {b, KK}, {c, KK}, {d, KK}];
report["graded commutation relations of J = abar a, gl(2|1) and u(1,1|2) with particle-hole transformation",
  (setFock[1, {0, 0, 1}]; algebraQ[<|{2, 1, 1} -> 1, {1, 3, 0} -> 2|>]) &&
   (setFock[1, {0, 1, 0, 1}, {3, 4}]; algebraQ[<|{1, 0, 2, 1} -> 1, {2, 1, 3, 1} -> 3|>])];
report["central element C = (n_a - n_b - ndot + mdot)/2, for u(1,1|2) and u(2,2|4)",
  And @@ Table[setFock[1, k[[1]], k[[2]]]; sameQ[plus@Table[J[1, a, a][k[[3]]], {a, KK}],
      clean@Association@KeyValueMap[Function[{e, c}, e -> c (Total[Delete[e, List /@ k[[2]]]] - Total[e[[k[[2]]]]]
            - Count[k[[1]][[k[[2]]]], 0] + Count[k[[1]][[k[[2]]]], 1])], k[[3]]]],
    {k, {{{0, 1, 0, 1}, {3, 4}, <|{1, 0, 2, 1} -> 1, {2, 1, 3, 0} -> 3|>},
      {{0, 0, 0, 0, 1, 1, 1, 1}, Range[3, 8], <|{1, 0, 2, 1, 1, 0, 1, 1} -> 1, {0, 2, 0, 0, 1, 0, 0, 0} -> 1|>}}}]];

section["2. Harmonic action form of the R-matrix"];
alpha[i_, n_, z_] := (-1)^(i + n/2) Gamma[1 + z] Gamma[1 - z] Gamma[i + 1]/(Gamma[i + 1 - z - n/2] Gamma[z + n/2 + 1]);
alphaN[i_, n_, z_] := alphaN[i, n, z] = FullSimplify[FunctionExpand[alpha[i, n, z]]];
rHop[z_][s_] := harmonic[alphaN[#1, #2, z] &][s];
report["recursion relations for the coefficients alpha_I",
  FullSimplify[(alpha[i, n, z]/alpha[i - 1, n, z] + i/(i - n/2 - z)) // FunctionExpand, Element[n/2, Integers] && Element[i, Integers]] === 0 &&
   And @@ Flatten@Table[Simplify[alphaN[i, n + 2, 2/7] + alphaN[i + 1, n + 2, 2/7] - alphaN[i, n, 2/7]] === 0, {n, 0, 6, 2}, {i, 0, 4}]];
z0 = 2/7;
compact = {{{0, 0}, {}, <|{2, 0, 1, 1} -> 1|>}, {{0, 0, 0}, {}, <|{1, 1, 0, 0, 1, 1} -> 1|>}, {{0, 0, 1}, {}, <|{1, 0, 1, 1, 1, 0} -> 1|>}};
noncompact = {{{0, 0}, {2}, <|{1, 1, 2, 2} -> 1|>}, {{0, 1, 0, 1}, {3, 4}, <|{1, 0, 1, 0, 0, 1, 0, 1} -> 1|>}};
overCases[list_, test_] := And @@ (Function[k, setFock[2, k[[1]], k[[2]]]; test[k[[3]]]] /@ list);
report["it solves the Yang-Baxter equation: gl(2), gl(3), gl(2|1)", overCases[compact, solvesYBE[rHop[z0], z0, #] &]];
report["the same for the non-compact cases u(1,1) and u(1,1|2)", overCases[noncompact, solvesYBE[rHop[z0], z0, #] &]];
sym = {0, 0, 0, 0, 1, 1, 1, 1}; symdot = Range[3, 8];
report["the same for u(2,2|4), one-loop fields of N = 4 SYM (scalars, and a fermion with a derivative)",
  setFock[2, sym, symdot]; solvesYBE[rHop[z0], z0, <|{0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1} -> 1|>] &&
   solvesYBE[rHop[z0], z0, <|{1, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1} -> 1|>]];
report["unitarity R(z) R(-z) = 1", overCases[Join[compact, noncompact], sameQ[rHop[-z0][rHop[z0][#]], #] &]];
permute[s_] := substitute[{{3 - #1, 1}} &][s];
report["regularity: R(0) is the graded permutation", overCases[Join[compact, noncompact], sameQ[rHop[0][#], permute[#]] &]];
r3[z_, p_, q_][s_] := harmonic[alphaN[#1, #2, z] &, p, q][s];
report["Yang-Baxter equation for three equal oscillator representations of gl(2) and gl(1|1)",
  And @@ Table[setFock[3, k[[1]]]; With[{z1 = 1/3, z2 = 3/5, s = k[[2]]},
      sameQ[r3[z1, 2, 3][r3[z2, 1, 3][r3[z2 - z1, 1, 2][s]]], r3[z2 - z1, 1, 2][r3[z2, 1, 3][r3[z1, 2, 3][s]]]]],
    {k, {{{0, 0}, <|{2, 0, 1, 1, 0, 2} -> 1|>}, {{0, 1}, <|{2, 0, 1, 1, 2, 0} -> 1, {1, 1, 1, 1, 2, 0} -> 1|>}}}]];
(* eigenvalues: on u(1,1) with N oscillators *)
matrixOn[r_, basis_] := Transpose[Table[With[{im = r[<|b -> 1|>]}, Lookup[im, Key[#], 0] & /@ basis], {b, basis}]];
spectrum[z_, jj_] := (-1)^jj Pochhammer[1 + z, jj]/Pochhammer[1 - z, jj];   (* normalised to 1 at J = 0 *)
eigenQ[z_] := Module[{basis = Table[{i, i, 4 - i, 4 - i}, {i, 0, 4}], cas, e, v, m},
   setFock[2, {0, 0}, {2}];
   (* the sl(2) Casimir operator J(J+1) is Sum J J /2 minus 1, because Sum_A J^A_A = -2 here *)
   cas = matrixOn[Function[s, plus@Flatten[Table[times[1/2, J[i, a, b][J[j, b, a][s]]], {i, 2}, {j, 2}, {a, 2}, {b, 2}]]], basis] - IdentityMatrix[5];
   {e, v} = Eigensystem[cas]; m = matrixOn[rHop[z0], basis];
   Sort[e] === {0, 2, 6, 12, 20} && And @@ Table[
      m . v[[i]] === spectrum[z, (Sqrt[1 + 4 e[[i]]] - 1)/2] v[[i]], {i, 5}]];
report["its eigenvalues are (-1)^J Gamma(J+1-z)/Gamma(J+1+z), with C_2 = J(J+1): the known R-matrix with z -> -z",
  eigenQ[-z0] && ! eigenQ[z0], "J = 0, 1, 2, 3, 4 on u(1,1)"];
hCoef[i_, n_] := If[i == 0, -HarmonicNumber[n/2], If[i > n/2, 0, Gamma[i] Gamma[1 + n/2 - i]/Gamma[1 + n/2]]];
hPlain[s_] := harmonic[(-1)^0 hCoef[#1, #2] &][s];
dR[s_] := harmonic[Function[{i, n}, FullSimplify[SeriesCoefficient[alpha[i, n, zz], {zz, 0, 1}]]]][s];
report["Hamiltonian: P dR/dz at z = 0 equals the harmonic action formula", overCases[Join[compact, noncompact], sameQ[permute[dR[#]], hPlain[#]] &]];
report["its eigenvalues are -2 h(J) on u(1,1): minus the harmonic action Hamiltonian",
  setFock[2, {0, 0}, {2}]; Sort[Eigenvalues[matrixOn[hPlain, Table[{i, i, 4 - i, 4 - i}, {i, 0, 4}]]]] === Sort[-2 HarmonicNumber[Range[0, 4]]]];

section["3. Grassmannian form of the R-matrix"];
report["the solution f(v) of the differential equation gives the measure of the final formula",
  Module[{f, F, v = c13 c24/(c14 c23), det = c13 c24 - c14 c23, r},
    f[v_] := (1 - v)^(-1 - s3 - z) v^(-1 - s2 + s3 + z);
    r = Function[u, FullSimplify[(u (1 - u) f'[u] + (s2 - s3 + 1 - z - u (2 + s2)) f[u])/f[u]]][w];
    F = c13^(s2 - s3) c14^(-s4 - 2) c23^(-s2 - 2) f[v] /. {s3 -> s1, s4 -> s2};
    r === 0 && And @@ (Simplify[D[Log[F] - Log[1/(c13 c24 det) (c13 c24/det)^z c24^(s1 - s2) det^(-s1)], #]] === 0 & /@ {c13, c14, c23, c24})]];
(* action on polynomials: Z_1 = c13 Z_3 + c14 Z_4, Z_2 = c23 Z_3 + c24 Z_4. The integrals over c14, c23, c24 are residues at 0,
   the remaining one is over v = c13 c24/(c14 c23) *)
moment[i_, s1_, z_] := Gamma[-s1 - z] Gamma[s1 + 1 - i]/Gamma[1 - z - i];
kernel[mom_, z_, s1_, s2_][s_] := clean[Total[Function[r, With[{e = r[[1]]},
          If[e[[2]] == e[[3]] && e[[1]] + e[[2]] == s1, r[[2]] mom[e[[1]], s1, z], 0]]] /@
        CoefficientRules[#, {x13, x14, x23, x24}]] & /@ substitute[If[#1 == 1, {{1, x13}, {2, x14}}, {{1, x23}, {2, x24}}] &][s]];
kerR[z_, s1_, s2_][s_] := kernel[FullSimplify[moment[#1, #2, #3]/moment[0, #2, #3]] &, z, s1, s2][s];
report["contour: the integral over 1/v from 0 to 1 gives the coefficients of the harmonic action",
  And @@ Flatten@Table[Abs[NIntegrate[u^(-2) (1/u)^(zz - 1 + i) (1/u - 1)^(-1 - s - zz), {u, 0, 1}, WorkingPrecision -> 30, PrecisionGoal -> 12] -
        moment[i, s, zz]] < 10^-10, {s, 1, 3}, {i, 0, s}, {zz, {-s - 1/2, -s - 4/5}}] &&
   And @@ Flatten@Table[FullSimplify[moment[s - k, s, z0]/moment[s, s, z0] - (-1)^k alphaN[k, 2 s, z0]/alphaN[0, 2 s, z0]] === 0, {s, 1, 4}, {k, 0, s}]];
report["the integral over v from 0 to 1 vanishes after continuation in z",
  And @@ Flatten@Table[With[{b = Gamma[zz + i] Gamma[-s - zz + eps]/Gamma[i - s + eps]}, Limit[b /. zz -> z0, eps -> 0] === 0], {s, 1, 3}, {i, 0, s}]];
report["with equal labels the kernel is proportional to the harmonic action form", overCases[compact, Function[s,
     Module[{a = kerR[z0, 2, 2][s], b = rHop[z0][s], k}, k = First[Keys[a]]; sameQ[a, times[a[k]/b[k], b]]]]]];
unequal = {{{0, 0}, {{3, 1, <|{2, 1, 1, 0} -> 1|>}, {1, 3, <|{1, 0, 1, 2} -> 1|>}}}, {{0, 0, 1}, {{3, 1, <|{1, 1, 1, 0, 1, 0} -> 1|>}, {1, 2, <|{0, 0, 1, 1, 1, 0} -> 1|>}}},
   {{0, 1, 1}, {{2, 1, <|{1, 0, 1, 0, 1, 0} -> 1|>}}}};
report["it solves the Yang-Baxter equation for different labels s_1, s_2: gl(2), gl(2|1), gl(1|2)",
  And @@ Flatten@Table[setFock[2, k[[1]]]; solvesYBE[kerR[z0, t[[1]], t[[2]]], z0, t[[3]]], {k, unequal}, {t, k[[2]]}]];
report["the fermionic gl(4|4) case", setFock[2, sym]; solvesYBE[kerR[z0, 2, 2], z0, <|{1, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0} -> 1|>]];

(* spinor helicity variables, exact rational kinematics *)
SeedRandom[13083494];
rnd := RandomInteger[{1, 40}]/RandomInteger[{1, 9}];
ang[a_, b_] := a[[1]] b[[2]] - a[[2]] b[[1]];
report["four-point amplitude: c_ai on the support of the delta functions, and (t/s)^z times the MHV amplitude",
  And @@ Table[Module[{la = Table[{rnd, rnd}, 4], lt = Table[{rnd, rnd}, 4], c, det, s, t, sp},
      c[i_] := {ang[la[[i]], la[[2]]]/ang[la[[1]], la[[2]]], ang[la[[i]], la[[1]]]/ang[la[[2]], la[[1]]]};
      {lt[[1]], lt[[2]]} = {c[3][[1]] lt[[3]] + c[4][[1]] lt[[4]], c[3][[2]] lt[[3]] + c[4][[2]] lt[[4]]};
      det = c[3][[1]] c[4][[2]] - c[4][[1]] c[3][[2]];
      sp[i_, j_] := ang[la[[i]], la[[j]]] ang[lt[[j]], lt[[i]]];
      la[[3]] == c[3] . la[[{1, 2}]] && la[[4]] == c[4] . la[[{1, 2}]] &&
       Total[Table[{1, 1, -1, -1}[[i]] Outer[Times, la[[i]], lt[[i]]], {i, 4}]] == {{0, 0}, {0, 0}} &&
       -c[3][[1]] c[4][[2]]/det == -ang[la[[2]], la[[3]]] ang[la[[4]], la[[1]]]/(ang[la[[1]], la[[2]]] ang[la[[3]], la[[4]]]) == -sp[1, 4]/sp[1, 2] &&
       (* Jacobian of the lambda delta functions: <12>^-2 *)
       1/(c[3][[1]] c[4][[2]] det) ang[la[[1]], la[[2]]]^-2 == ang[la[[1]], la[[2]]]/(ang[la[[2]], la[[3]]] ang[la[[3]], la[[4]]] ang[la[[4]], la[[1]]])], 5]];

section["4. Three-point R-matrices"];
bl = {{{0, 0}, 2, 1, <|{1, 1, 1, 0, 0, 0} -> 1|>}, {{0, 1, 0}, 2, 2, <|{1, 1, 0, 1, 0, 1, 0, 0, 0} -> 1|>}, {sym, 1, 2, <|Join[UnitVector[8, 1], UnitVector[8, 2] + UnitVector[8, 6], ConstantArray[0, 8]] -> 1|>}};
wh = {{{0, 0}, 2, 1, <|{0, 0, 0, 0, 2, 1} -> 1|>}, {{0, 1, 0}, 1, 2, <|{0, 0, 0, 0, 0, 0, 1, 1, 1} -> 1|>}, {sym, 1, 2, <|Join[ConstantArray[0, 16], UnitVector[8, 1] + UnitVector[8, 2] + UnitVector[8, 6]] -> 1|>}};
report["both bootstrap equations for the MHV vertex hold with z_1 = s_1, z_2 = s_2: gl(2), gl(2|1), gl(4|4)",
  And @@ Table[setFock[3, k[[1]]]; blackQ[1, 2, k[[2]], k[[4]]] && blackQ[2, 1, k[[3]], k[[4]]], {k, bl}]];
report["no other integer z between -3 and 5 solves them", And @@ Table[setFock[3, k[[1]]];
    Select[Range[-3, 5], blackQ[1, 2, #, k[[4]]] &] === {k[[2]]} && Select[Range[-3, 5], blackQ[2, 1, #, k[[4]]] &] === {k[[3]]}, {k, Most[bl]}]];
report["bootstrap equations for the anti-MHV vertex, spectral parameters equal to the labels",
  And @@ Table[setFock[3, k[[1]]]; whiteQ[2, 1, k[[2]], k[[4]], k[[{2, 3}]]] && whiteQ[1, 2, k[[3]], k[[4]], k[[{2, 3}]]], {k, wh}]];
report["on-shell form of both vertices, <12>^(-1-z3) <23>^(-1-z1) <31>^(-1-z2) and [12]^(-1+z3) ...",
  Module[{lam, lt, c, val, ex, z1 = 1/3, z2 = 1/5, ok = {}},
    (* black: lambda_3 = c1 lambda_1 + c2 lambda_2, delta^2 gives 1/<12>; the lambda-tilde and eta delta functions give
       delta^4(p) delta^8(q)/<12>^(2-4) ; white: lambda-tilde_1 = c2 lambda-tilde_2 + c3 lambda-tilde_3 *)
    Do[lam = Table[{rnd, rnd}, 3]; lam = N[lam, 30];
      c = {ang[lam[[3]], lam[[2]]]/ang[lam[[1]], lam[[2]]], ang[lam[[3]], lam[[1]]]/ang[lam[[2]], lam[[1]]]};
      val = Log[Abs[c[[1]]^(-1 - z1) c[[2]]^(-1 - z2)/ang[lam[[1]], lam[[2]]]^3]];
      ex = Total[Log[Abs[{ang[lam[[1]], lam[[2]]], ang[lam[[2]], lam[[3]]], ang[lam[[3]], lam[[1]]]}]] {-1 + z1 + z2, -1 - z1, -1 - z2}];
      AppendTo[ok, Abs[val - ex] < 10^-20];
      c = {ang[lam[[1]], lam[[3]]]/ang[lam[[2]], lam[[3]]], ang[lam[[1]], lam[[2]]]/ang[lam[[3]], lam[[2]]]};
      (* labels s_2 = z1, s_3 = z2, s_1 = z1 + z2; with all particles incoming z_i = (s_1, -s_2, -s_3) *)
      val = Log[Abs[c[[1]]^(-1 - z1) c[[2]]^(-1 - z2)/ang[lam[[2]], lam[[3]]]^3]];
      ex = Total[Log[Abs[{ang[lam[[1]], lam[[2]]], ang[lam[[2]], lam[[3]]], ang[lam[[3]], lam[[1]]]}]] {-1 - z2, -1 + z1 + z2, -1 - z1}];
      AppendTo[ok, Abs[val - ex] < 10^-20], 5]; And @@ ok]];

closeQ[a_, b_] := Abs[a/b - 1] < 10^-20;
report["gluing four vertices gives the four-point R-matrix, with four variables decoupled",
  And @@ Table[Module[{e = {c15, c18, c26, c56, c63, c67, c74, c84}, z = 1/7, s1 = 2/5, s2 = 3/11, Z3, Z4, Z5, Z6, Z7, Z8, Z1, Z2, cc, jac, det, pt},
      Z7 = c74 Z4; Z8 = c84 Z4; Z6 = c63 Z3 + c67 Z7; Z5 = c56 Z6; Z2 = c26 Z6; Z1 = c15 Z5 + c18 Z8;
      cc = {Coefficient[Expand[Z1], Z3], Coefficient[Expand[Z1], Z4], Coefficient[Expand[Z2], Z3], Coefficient[Expand[Z2], Z4]};
      jac = Det[D[cc, {{c15, c18, c26, c67}}]]; det = cc[[1]] cc[[4]] - cc[[2]] cc[[3]];
      pt = Thread[e -> N[Table[rnd, 8], 40]];
      cc === {c15 c56 c63, c18 c84 + c15 c56 c67 c74, c26 c63, c26 c67 c74} &&
       closeQ[Abs[Times @@ (e^-{1 - z, 1 + z + s1, 1 + s2, 1 - z, 1 + s1, 1 - z + s2 - s1, 1 - z + s2 - s1, 1 + z + s1}) /. pt],
        Abs[jac/(c56 c63 c74 c84) Abs[cc[[1]] cc[[4]]/det]^z Abs[det]^(-s1) cc[[4]]^(s1 - s2)/(cc[[1]] cc[[4]] det) /. pt]]], 3]];

section["5. On-shell diagrams"];
face4 = {c18 c84/(c74 c67 c15 c56), c15 c56/c26, c26 c63, c67 c74/c63, 1/(c18 c84)};
report["face variables of the four-point diagram: their product is 1, and they give the matrix C(f)",
  Simplify[Times @@ face4] === 1 && With[{f0 = face4[[1]], f1 = face4[[2]], f2 = face4[[3]], f3 = face4[[4]]},
    Simplify[{f1 f2, (1 + f0) f1 f2 f3, f2, f2 f3} - {c15 c56 c63, c18 c84 + c15 c56 c67 c74, c26 c63, c26 c67 c74}] === {0, 0, 0, 0}]];
(* Gamma-diagram of the top cell of G(n,k): x[a,i] is the weight of the horizontal edge of row a that ends in column i.
   Paths go from row a to column i, to the left and down. Face variables f[a,i] = x[a,i]/x[a+1,i], f[k,i] = x[k,i]. *)
paths[k_, a_, j_, i_] := paths[k, a, j, i] = If[j == i, 1, Sum[x[b, j + 1] paths[k, b, j + 1, i], {b, a, k}]];
cmat[n_, k_] := Table[Which[j <= k, KroneckerDelta[a, j], True, -x[a, k + 1] paths[k, a, k + 1, j]], {a, k}, {j, n}];
edges[n_, k_] := Flatten[Table[x[a, i], {a, k}, {i, k + 1, n}]];
faceOf[k_, a_, i_] := x[a, i]/If[a < k, x[a + 1, i], 1];
minor[c_, l_] := Det[c[[All, Mod[l, Length[c[[1]]], 1]]]];
cyc[c_] := Product[minor[c, Range[i, i + Length[c] - 1]], {i, Length[c[[1]]]}];
report["the measure Product df/f equals dC/((1..k)(2..k+1)...) for the top cells of G(n,k)",
  And @@ Table[Module[{n = p[[1]], k = p[[2]], c, e, pt}, c = cmat[n, k]; e = edges[n, k]; pt = Thread[e -> Table[rnd, Length[e]]];
      Abs[Det[D[Flatten[c[[All, k + 1 ;;]]], {e}] /. pt] (Times @@ e /. pt)/cyc[c /. pt]] === 1],
    {p, {{3, 1}, {3, 2}, {4, 2}, {5, 2}, {5, 3}, {6, 2}, {6, 3}, {7, 2}, {7, 3}, {8, 4}}}],
  "(n,k) = (3,1), (3,2), (4,2), (5,2), (5,3), (6,2), (6,3), (7,2), (7,3), (8,4)"];
(* face variables read off from the printed measures *)
mhvFaces[c_] := With[{n = Length[c[[1]]], m = minor[c, {##}] &}, Join[
    {{0} -> m[1, n - 1]/m[n - 1, n], {1, 3} -> -m[2, 3]/m[1, 3], {2, 3} -> -m[1, 3]/m[1, 2]},
    Flatten@Table[{{1, i} -> m[i - 1, i] m[1, i - 2]/(m[i - 2, i - 1] m[1, i]), {2, i} -> m[1, i]/m[1, i - 1]}, {i, 4, n}]]];
g63Faces[c_] := With[{m = minor[c, {##}] &}, {{0} -> m[1, 4, 5]/m[4, 5, 6], {1, 4} -> -m[2, 3, 4]/m[1, 3, 4],
    {1, 5} -> m[3, 4, 5] m[1, 2, 4]/(m[2, 3, 4] m[1, 4, 5]), {1, 6} -> m[4, 5, 6] m[1, 2, 5] m[1, 3, 4]/(m[3, 4, 5] m[5, 6, 1] m[1, 2, 4]),
    {2, 4} -> -m[1, 3, 4]/m[1, 2, 4], {2, 5} -> m[1, 4, 5]/(m[1, 3, 4] m[1, 2, 5]), {2, 6} -> m[5, 6, 1] m[1, 2, 4]/(m[6, 1, 2] m[1, 4, 5]),
    {3, 4} -> -m[1, 2, 4], {3, 5} -> m[1, 2, 5]/m[1, 2, 4], {3, 6} -> m[6, 1, 2]/m[1, 2, 5]}];
faceSet[n_, k_] := Append[Flatten[Table[{a, i} -> faceOf[k, a, i], {a, k}, {i, k + 1, n}]], {0} -> 1/(Times @@ Flatten[Table[faceOf[k, a, i], {a, k}, {i, k + 1, n}]])];
sameFaces[printed_, n_, k_, sign_] := Module[{pt = Thread[edges[n, k] -> Table[rnd, k (n - k)]], a, b},
   a = Association[printed[cmat[n, k] /. pt]]; b = Association[faceSet[n, k] /. pt];
   Sort[Keys[a]] === Sort[Keys[b]] && And @@ Table[sign[a[q]] === sign[b[q]], {q, Keys[a]}]];

report["printed face variables for all MHV top cells, n = 4, ..., 8, agree with the diagram",
  And @@ Table[sameFaces[mhvFaces, n, 2, Identity], {n, 4, 8}]];
report["printed face variables for G(6,3) agree with the diagram up to signs", sameFaces[g63Faces, 6, 3, Abs]];
zetas[n_, k_] := Append[Flatten[Table[{a, i}, {a, k}, {i, k + 1, n}], 1], {0}];
report["deformed n-point MHV amplitude in terms of spinor brackets, n = 4, ..., 9",
  And @@ Table[Module[{la = Table[{rnd, rnd}, n], b, c, z = Association[# -> RandomInteger[{-3, 3}] & /@ zetas[n, 2]], f, pr0, pt0},
      b[i_, j_] := ang[la[[i]], la[[j]]];
      c = Transpose[Join[{{1, 0}, {0, 1}}, Table[-{b[i, 2]/b[1, 2], b[i, 1]/b[2, 1]}, {i, 3, n}]]];
      f = Association[mhvFaces[c]];
      pr0 = (b[n - 1, n]/b[1, n - 1])^z[{0}] (-b[1, 3]/b[2, 3])^z[{1, 3}] (-b[1, 2]/b[1, 3])^z[{2, 3}] *
        Product[(b[i - 2, i - 1] b[1, i]/(b[i - 1, i] b[1, i - 2]))^z[{1, i}] (b[1, i - 1]/b[1, i])^z[{2, i}], {i, 4, n}];
      pt0 = Times @@ Table[f[q]^-z[q], {q, Keys[f]}];
      (* the Parke-Taylor denominator, from the minors and the Jacobian <12>^(2-n) times <12>^4 delta^8 factors *)
      Abs[pr0] === Abs[pt0] && Abs[cyc[c]] === Abs[Product[b[i, Mod[i + 1, n, 1]], {i, n}]/b[1, 2]^n]], {n, 4, 9}]];

(* mutations on a random quiver: arrows[[i,j]] = number of arrows i -> j *)
report["mutations leave the measure invariant if and only if the constraint on the face spectral parameters holds",
  And @@ Flatten@Table[Module[{f = Array[ff, 5], z, fp, zp, inn = {1, 2}, out = {3, 4}, j = 5, w, wp, pt, jac, good},
      z = Join[{rnd, rnd, rnd}, {0, rnd}]; z[[4]] = z[[1]] + z[[2]] - z[[3]] + shift;
      fp = f; Do[fp[[i]] = f[[i]] (1 + f[[j]]), {i, inn}]; Do[fp[[i]] = f[[i]] f[[j]]/(1 + f[[j]]), {i, out}]; fp[[j]] = 1/f[[j]];
      zp = z; zp[[j]] = -z[[j]] + Total[z[[inn]]];
      pt = Thread[f -> N[Table[rnd, 5], 40]];
      jac = Abs[Det[D[Log[fp], {f}]] Times @@ f /. pt];
      closeQ[jac, 1] && (closeQ[Times @@ (f^-z) /. pt, Times @@ (fp^-zp) /. pt] === (shift == 0))], {shift, {0, 1/3}}, {3}]];
report["measure under the reduction of a bubble",
  Module[{f = {f0, f1, f2}, fp = {f0, f1 (1 + f0), f2/(1 + 1/f0)}, z = {1/3, 2/5, -3/7}, pt = N[{f0 -> 3/7, f1 -> 5/3, f2 -> 8/9}, 40]},
    closeQ[Times @@ (f^(z - 1)) /. pt, Abs[Det[D[fp, {f}]]] fp[[1]]^(z[[1]] - 1) (1 + 1/f0)^z[[3]]/(1 + f0)^z[[2]] fp[[2]]^(z[[2]] - 1) fp[[3]]^(z[[3]] - 1) /. pt]]];

section["6. Symmetries"];
(* the condition DF[a,i] = 0 for Yangian invariance, divided by F; logF[c] is given through logarithmic derivatives of the minors *)
yangian[n_, k_, faces_, zeta_, al_, cv_] := Module[{cs, vars, F, d, FF, Fab, Fij, pt},
   vars = Table[cc[a, i], {a, k}, {i, k + 1, n}]; cs = Table[If[j <= k, KroneckerDelta[a, j], -cc[a, j]], {a, k}, {j, n}];
   pt = Thread[Flatten[vars] -> cv];
   F = -Log[cyc[cs]] - Total[zeta[#[[1]]] Log[#[[2]]] & /@ faces[cs]];
   d = Association@Flatten@Table[{b, i} -> (D[F, cc[b, i]] /. pt), {b, k}, {i, k + 1, n}];
   cn[a_, i_] := cc[a, i] /. pt;
   Fab[a_, b_] := Sum[cn[a, i] d[{b, i}], {i, k + 1, n}]; Fij[i_, j_] := Sum[cn[a, i] d[{a, j}], {a, k}];
   Table[-(n - 2 i + 2 a + al[[i]] - al[[a]]) + Sum[If[b == a, 0, Sign[b - a] Fab[a, b] cn[b, i]/cn[a, i]], {b, k}] +
      Sum[If[j == i, 0, Sign[i - j] Fij[i, j] cn[a, j]/cn[a, i]], {j, k + 1, n}], {a, k}, {i, k + 1, n}]];
labels[n_, z_] := Join[{z[{0}] - z[{1, 3}], z[{1, 3}] - z[{2, 3}]}, Table[z[{2, i}] - z[{2, i + 1}], {i, 3, n - 1}], {z[{2, n}] - z[{0}]}];
solveZeta[n_] := Module[{z = Association[# -> Subscript[zz, Sequence @@ #] & /@ zetas[n, 2]], eq, sol},
   z1[i_] := If[i == n + 1, z[{0}], z[{1, i}]];
   eq = Table[z[{2, i}] + z1[i - 1] - z[{2, i - 1}] - z1[i + 1] == 0, {i, 4, n}];
   sol = First[Solve[eq, Table[z[{2, i}], {i, 4, n}]]]; z /. sol];

alphaTable[4, s_, w_] := {0, w, 0, w};
alphaTable[5, s_, w_] := {0, s[[1]] + s[[2]] + 2 s[[3]] + 2 s[[5]], s[[1]] + s[[3]], s[[1]] + 2 s[[2]] + 2 s[[3]] + s[[4]] + 2 s[[5]], s[[1]] + 2 s[[3]] + s[[5]]};
alphaTable[6, s_, w_] := {0, w, s[[1]] + s[[3]], w + s[[2]] + s[[4]], s[[1]] + 2 s[[3]] + s[[5]], w + s[[2]] + 2 s[[4]] + s[[6]]};
alphaTable[7, s_, w_] := {0, s[[1]] + s[[2]] + 2 s[[3]] + 2 s[[5]] + 2 s[[7]], s[[1]] + s[[3]], s[[1]] + 2 s[[2]] + 2 s[[3]] + s[[4]] + 2 s[[5]] + 2 s[[7]],
   s[[1]] + 2 s[[3]] + s[[5]], s[[1]] + 2 s[[2]] + 2 s[[3]] + 2 s[[4]] + 2 s[[5]] + s[[6]] + 2 s[[7]], s[[1]] + 2 s[[3]] + 2 s[[5]] + s[[7]]};
numeric[z_] := z /. Thread[Variables[Values[z]] -> Table[rnd - 2, Length[Variables[Values[z]]]]];
report["Yangian invariance of the deformed MHV top cells, n = 4, ..., 7, with the printed values of alpha_i",
  And @@ Table[Module[{z = numeric[solveZeta[n]], s}, s = -labels[n, z];
      Union[Flatten[yangian[n, 2, mhvFaces, z, alphaTable[n, s, 2 z[{1, 4}] - z[{0}] - z[{2, 3}]], Table[rnd, 2 (n - 2)]]]] === {0}], {n, 4, 7}],
  "s_i = difference of the two external face parameters, all particles incoming"];
report["four points with physical helicities: alpha = 2z (0,1,0,1)", Union[Flatten[yangian[4, 2, mhvFaces,
     <|{0} -> 0, {1, 3} -> 0, {2, 3} -> 0, {1, 4} -> 5/7, {2, 4} -> 0|>, 2 5/7 {0, 1, 0, 1}, Table[rnd, 4]]]] === {0}];
(* linear algebra: which face parameters allow some alpha? The conditions are linear in zeta and alpha *)
freeParameters[n_, k_, faces_] := Module[{z = Association[# -> Subscript[zz, Sequence @@ #] & /@ zetas[n, k]], al = Array[aa0, n], v, m, zv, null},
   zv = Values[z]; v = Join[zv, al];
   m = Flatten[Table[Flatten[yangian[n, k, faces, z, al, Table[rnd, k (n - k)]]], {3}]];
   If[(m /. Thread[v -> 0]) =!= ConstantArray[0, Length[m]], Return[$Failed]];
   null = NullSpace[Normal@CoefficientArrays[m, v][[2]]];
   {MatrixRank[null[[All, ;; Length[zv]]]] - 1, null[[All, ;; Length[zv]]], zv}];
report["the constraints from Yangian invariance are the printed ones, and leave n - 1 parameters, n = 4, ..., " <> ToString[nmax],
  And @@ Table[Module[{r = freeParameters[n, 2, mhvFaces], z = solveZeta[n]},
      r[[1]] === n - 1 && And @@ Table[Union[Together[(Values[z] - r[[3]]) /. Thread[r[[3]] -> row]]] === {0}, {row, r[[2]]}]], {n, 4, nmax}]];
report["NMHV top cell of G(6,3): 5 free parameters, given by the mutation constraints of the four inner faces",
  Module[{r = freeParameters[6, 3, g63Faces], zf, inner},
    (* inner faces a = 1, 2 and i = 5, 6; each has three incoming and three outgoing arrows, row 0 and column 7 are the outer face *)
    zf[a_, i_] := If[i == 7 || a == 0, Subscript[zz, 0], Subscript[zz, a, i]];
    inner = Flatten@Table[zf[a + 1, i] + zf[a, i - 1] + zf[a - 1, i + 1] - zf[a + 1, i - 1] - zf[a, i + 1] - zf[a - 1, i], {a, 2}, {i, 5, 6}];
    r[[1]] === 5 && Union[Flatten[Table[Together[inner /. Thread[r[[3]] -> row]], {row, r[[2]]}]]] === {0}]];
report["relation alpha_(i+2) - alpha_i = s_i + s_(i+2), indices modulo n, n = 4, ..., " <> ToString[nmax + 2],
  And @@ Table[Module[{z = numeric[solveZeta[n]], s, al, sol, cv = Table[rnd, 2 (n - 2)]}, s = -labels[n, z];
      al = Array[aa0, n]; sol = Solve[Thread[Flatten[yangian[n, 2, mhvFaces, z, al, cv]] == 0] /. aa0[1] -> 0, Rest[al]];
      al = al /. aa0[1] -> 0 /. First[sol]; And @@ Table[al[[Mod[i + 2, n, 1]]] - al[[i]] == s[[i]] + s[[Mod[i + 2, n, 1]]], {i, n}]], {n, 4, nmax + 2}]];
report["superconformal symmetry: the deformation factors are GL(2) invariant, n = 4, ..., 7",
  And @@ Table[Module[{la = Table[l0[i, a], {i, n}, {a, 2}], b, z = Association[# -> RandomInteger[{-3, 3}] & /@ zetas[n, 2]], lf, pt},
      b[i_, j_] := Log[ang[la[[i]], la[[j]]]]; pt = Thread[Flatten[la] -> Table[rnd, 2 n]];
      lf = z[{0}] (b[n - 1, n] - b[1, n - 1]) + z[{1, 3}] (b[1, 3] - b[2, 3]) + z[{2, 3}] (b[1, 2] - b[1, 3]) +
        Sum[z[{1, i}] (b[i - 2, i - 1] + b[1, i] - b[i - 1, i] - b[1, i - 2]) + z[{2, i}] (b[1, i - 1] - b[1, i]), {i, 4, n}];
      Together[Table[Sum[la[[i, a]] D[lf, l0[i, c]], {i, n}], {a, 2}, {c, 2}] /. pt] === {{0, 0}, {0, 0}}], {n, 4, 7}]];
report["level-one supercharge on the four-point R-matrix: 2z (q_2 + q_4)",
  And @@ Table[Module[{la = Table[l0[i, a], {i, 4}, {a, 2}], pt, lk, eta, xx, br, L},
      pt = Thread[Flatten[la] -> Table[rnd, 8]]; L = la /. pt; br[i_, j_] := ang[L[[i]], L[[j]]];
      lk = Log[ang[la[[2]], la[[3]]] ang[la[[4]], la[[1]]]/(ang[la[[1]], la[[2]]] ang[la[[3]], la[[4]]])];
      eta = {e1, e2, rnd, rnd}; eta = eta /. First[Solve[Total[eta L] == {0, 0}, {e1, e2}]];
      bracket[i_, j_] := Switch[i, 2, br[1, j]/br[1, 2] - br[3, j]/br[3, 2], 3, br[4, j]/br[4, 3] - br[2, j]/br[2, 3], 4, br[3, j]/br[3, 4] - br[1, j]/br[1, 4]];
      printed = Table[2 Sum[eta[[j]] L[[i, al]] bracket[i, j], {i, 2, 4}, {j, 1, i - 1}], {al, 2}];
      direct = -Table[Sum[Sum[(L[[j, g]] eta[[j]] L[[i, al]] D[lk, l0[i, g]] - L[[i, g]] eta[[i]] L[[j, al]] D[lk, l0[j, g]]) /. pt, {g, 2}], {i, 2, 4}, {j, 1, i - 1}], {al, 2}];
      target = 2 (L[[2]] eta[[2]] + L[[4]] eta[[4]]); printed === target && direct === target], 3]];

section["7. Tree-level and one-loop four-point amplitude"];
report["parametrisation t, x, y: brackets, q^2, and d^4q/q^2 = t dt dx dy dtau/tau",
  Module[{l = {{t1, t1 x1}, {t2, t2 x2}}, lt = {{1, y1}, {1, y2}}, q},
    q = t Outer[Times, {1, x}, {1, y}] + tau tt Outer[Times, {1, xx}, {1, yy}];
    Simplify[ang[l[[1]], l[[2]]] - t1 t2 (x2 - x1)] === 0 && Simplify[ang[lt[[1]], lt[[2]]] - (y2 - y1)] === 0 &&
     Simplify[Det[q] - t tt tau (x - xx) (y - yy)] === 0 && Simplify[Det[D[Flatten[q], {{t, x, y, tau}}]]^2 - (t/tau Det[q])^2] === 0]];
report["deformed four-point tree: the two printed forms agree, and agree with the n-point formula",
  And @@ Table[Module[{la, b, tt = RandomSample[Range[40], 4]/7, xx = RandomSample[Range[40], 4]/9, z, z1, z2, z3, z4, z8, f1, f2, f3, p},
      la = N[Transpose[{tt, tt xx}], 40]; b[i_, j_] := Abs[ang[la[[i]], la[[j]]]];
      z = Association[# -> rnd/10 & /@ zetas[4, 2]];
      {z1, z2, z3, z4, z8} = {z[{0}] - z[{1, 3}], z[{1, 3}] - z[{2, 3}], z[{2, 3}] - z[{2, 4}], z[{2, 4}] - z[{0}], z[{1, 4}] - z[{1, 3}]};
      p[i_, j_] := Abs[xx[[i]] - xx[[j]]];
      f1 = Times @@ (tt^-{z1, z2, z3, z4}) p[1, 2]^(-z8 - z2) p[2, 3]^z8 p[3, 4]^(-z8 + z1) p[4, 1]^(z8 - z1 - z4) p[1, 3]^(z2 + z4);
      f2 = (b[2, 3] b[4, 1]/(b[1, 2] b[3, 4]))^z8 (b[3, 4]/b[4, 1])^z1 (b[1, 3]/b[1, 2])^z2 (b[1, 3]/b[4, 1])^z4;
      f3 = (b[3, 4]/b[1, 3])^z[{0}] (b[1, 3]/b[2, 3])^z[{1, 3}] (b[1, 2]/b[1, 3])^z[{2, 3}] (b[2, 3] b[1, 4]/(b[3, 4] b[1, 2]))^z[{1, 4}] (b[1, 3]/b[1, 4])^z[{2, 4}];
      closeQ[f1, f2] && closeQ[f2, f3]], 5]];
loopZeta = {0, 4, 0, -4, -2, 3, -2, -3, 0};
report["face parameters of the one-loop diagram: all propagators are raised to 1 - eps and the unwanted factors drop out",
  With[{z = loopZeta}, {z[[3]] - z[[5]] + z[[8]] - z[[7]], z[[5]] - z[[8]], z[[8]] - z[[4]], z[[7]] - z[[8]], z[[5]] + z[[7]] - z[[6]] - z[[8]], z[[4]] - z[[3]],
      z[[4]] + z[[9]] - z[[5]] - z[[7]], z[[6]] - z[[9]] - z[[1]] + z[[8]], z[[1]] - z[[3]], z[[6]] + z[[8]] - z[[3]] - z[[9]], z[[2]] + z[[5]] + z[[7]] - z[[3]] - z[[6]] - z[[8]]}] ===
   {1, 1, 1, 1, -4, -4, 0, 0, 0, 0, 0}];
(* box integral with propagators 1/(k^2)^(1-e) in D = 4 - 2 d, times s23 s12^(1-4e+..), x = s23/s12, as a Mellin-Barnes integral *)
mbPrefactor[e_, d_] := x/(Gamma[1 - e]^4 Gamma[4 - 2 d - 4 (1 - e)]);
mbSmooth[w_, e_, d_] := x^w Gamma[2 - 4 e + d + w] Gamma[1 - e + w]^2 Gamma[-w];
mbPole[e_, d_] := -1 + 3 e - d;                (* the double pole of Gamma[mbPole - w]^2, to be crossed *)
mbResidue[e_, d_] := -(D[mbSmooth[w, e, d] Gamma[1 + mbPole[e, d] - w]^2, w] /. w -> mbPole[e, d]);
mbValue[e_, d_, xv_] := (mbPrefactor[e, d] /. x -> xv) ((mbResidue[e, d] /. x -> xv) +
     NIntegrate[mbSmooth[-1/2 + I y, e, d] Gamma[mbPole[e, d] + 1/2 - I y]^2 /. x -> xv, {y, -40, 40}, WorkingPrecision -> 25, PrecisionGoal -> 10, AccuracyGoal -> 6, MaxRecursion -> 15]/(2 Pi));
regulated = Normal@Series[mbPrefactor[e, 0] mbResidue[e, 0], {e, 0, 0}];
report["regulated box integral: 1/eps^2 (s12/s23)^(-2 eps) - log^2(s12/s23)/2 - 7 Pi^2/6",
  FullSimplify[regulated - Normal@Series[1/e^2 x^(2 e) - Log[x]^2/2 - 7 Pi^2/6, {e, 0, 0}], x > 0] === 0,
  "analytic expansion of the Mellin-Barnes representation; the remaining integral is of order eps"];
report["the remaining Mellin-Barnes integral vanishes for eps -> 0, and the full value approaches the expansion",
  And @@ Table[Abs[mbValue[10^-6, 0, xv] - (regulated /. {e -> 10^-6, x -> xv})] < 10^-3, {xv, {3/10, 1, 5/2}}]];
feynman[e_, xv_] := Module[{a = 1 - e}, xv Gamma[4 a - 2]/Gamma[a]^4 NIntegrate[
      (u (1 - u))^(2 a - 1) (r (1 - r) v (1 - v))^(a - 1) (u^2 r (1 - r) + xv (1 - u)^2 v (1 - v))^(2 - 4 a), {u, 0, 1}, {r, 0, 1/2, 1}, {v, 0, 1/2, 1},
      PrecisionGoal -> 4, MaxRecursion -> 30, Method -> {"GlobalAdaptive", "SymbolicProcessing" -> 0}]] // Quiet;
mbDirect[e_, xv_, c_] := (mbPrefactor[e, 0] /. x -> xv) NIntegrate[mbSmooth[c + I y, e, 0] Gamma[mbPole[e, 0] - c - I y]^2 /. x -> xv, {y, -40, 40},
     WorkingPrecision -> 25, PrecisionGoal -> 10, AccuracyGoal -> 6, MaxRecursion -> 15]/(2 Pi);
report["at finite eps the Mellin-Barnes representation agrees with the integral over Feynman parameters",
  And @@ (Abs[feynman[3/10, #]/mbDirect[3/10, #, -2/5] - 1] < 10^-3 & /@ {3/2, 2/5}) &&
   Abs[mbDirect[1/10, 3/2, -4/5]/mbValue[1/10, 0, 3/2] - 1] < 10^-7, "eps = 3/10; crossing the pole is checked at eps = 1/10"];
report["the quoted result in dimensional regularization, with the factor Exp[eps gamma] removed",
  FullSimplify[Normal@Series[Exp[EulerGamma d] mbPrefactor[0, d] mbResidue[0, d], {d, 0, 0}] -
      Normal@Series[2/d^2 (1 + x^-d) - Log[x]^2 - 4 Pi^2/3, {d, 0, 0}], x > 0] === 0];

Print["\nSummary: ", passed, " passed, ", failed, " failed   (", Round[AbsoluteTime[] - start], " s)"];
End[];
If[Global`runAsScript, Exit[If[Check13083494`failed == 0, 0, 1]]];
