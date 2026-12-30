(* ::Package:: *)
(* SPDX-License-Identifier: MIT -- Copyright (c) 2026 Tomasz Lukowski *)

(* =====================================================================
   Checks for arXiv:1212.0850
   L. Ferro, T. Lukowski, C. Meneghelli, J. Plefka, M. Staudacher,
   "Harmonic R-matrices for Scattering Amplitudes and Spectral Regularization"

   Command line:  wolframscript -file check_1212.0850.wl
                  wolframscript -file check_1212.0850.wl 9   (more particles)
   Notebook:      Get["check_1212.0850.wl"]
                  maxPoints = 9; Get["check_1212.0850.wl"]

   maxPoints (4, 5, 6, 7, 8 or 9, default 7) is the largest number of particles n in the check of the general lattice.
   ===================================================================== *)

Global`runAsScript = Length[$ScriptCommandLine] > 0 &&
  StringEndsQ[First[$ScriptCommandLine], "check_1212.0850.wl"];
If[Global`runAsScript && Length[$ScriptCommandLine] > 1,
  Global`maxPoints = If[StringMatchQ[$ScriptCommandLine[[2]], DigitCharacter ..],
    ToExpression[$ScriptCommandLine[[2]]], $Failed]];
If[! ValueQ[Global`maxPoints], Global`maxPoints = 7];

Begin["Check12120850`"];

nmax = Global`maxPoints;
If[! MemberQ[{4, 5, 6, 7, 8, 9}, nmax], Print["maxPoints must be 4, 5, 6, 7, 8 or 9."];
  If[Global`runAsScript, Exit[2], Abort[]]];
start = AbsoluteTime[];
passed = 0; failed = 0;
section[t_] := Print["\n", t];
report[name_, ok_, detail_: ""] := (
  If[TrueQ[ok], passed++, failed++];
  Print[If[TrueQ[ok], "  PASS  ", "  FAIL  "], name];
  If[detail =!= "", Print["          ", detail]]);
Print["arXiv:1212.0850  -  checks"];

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

sym = {0, 0, 0, 0, 1, 1, 1, 1}; symdot = Range[3, 8];
SeedRandom[12120850];
rnd := RandomInteger[{1, 40}]/RandomInteger[{1, 9}];
ang[a_, b_] := a[[1]] b[[2]] - a[[2]] b[[1]];
closeQ[a_, b_] := Abs[a/b - 1] < 10^-20;

section["1. Four-point harmonic R-matrix"];
(* Acting on oscillator states with N oscillators, the kernel with F(C;z) gives harmonic actions. The integrals over all c_ai but one are residues.
   With v = c13 c24/(c14 c23) the coefficient of Hop_I is the integral of
      (v/(v-1))^(N/2 - I) (1/(v-1))^I * F * dv/(v (v-1)),   F = (v/(v-1))^p.
   The sign (-1)^I comes from the lambda variables, which transform with the inverse matrix. *)
hopIntegrand[v_, i_, n_, p_] := (v/(v - 1))^(n/2 - i) (v - 1)^-i (v/(v - 1))^p/(v (v - 1));
hopValue[i_, n_, p_] := Gamma[-p - n/2] Gamma[1 + i]/Gamma[1 - p - n/2 + i];
rOf[p_][s_] := harmonic[Function[{i, n}, FullSimplify[(-1)^i hopValue[i, n, p]/hopValue[0, 0, p]]]][s];
report["integral over C with the function F(C;z): coefficient of each harmonic action",
  And @@ Flatten@Table[Abs[NIntegrate[hopIntegrand[1/u, i, n, p]/u^2, {u, 0, 1}, WorkingPrecision -> 30, PrecisionGoal -> 12] - hopValue[i, n, p]] < 10^-10,
    {n, 0, 4, 2}, {i, 0, n/2}, {p, {-n/2 - 1/3, -n/2 - 3/4}}], "contour 0 < 1/v < 1, where v = c13 c24/(c14 c23)"];
z0 = 2/7;
scalars = <|{0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1} -> 1|>;
fermions = <|{1, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1} -> 1|>;
gauginos = <|{0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0} -> 1|>;
derivative = <|{1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1} -> 1|>;
setFock[2, sym, symdot];
helicity[s_] := Table[sameQ[plus@Table[J[i, a, a][s], {a, KK}], <||>], {i, 2}];
report["the test states are N = 4 fields with physical helicity: vanishing central charge at both sites",
  And @@ Flatten[helicity /@ {scalars, fermions, gauginos, derivative}]];
report["R(z) solves the Yang-Baxter equation: two scalars", solvesYBE[rOf[z0], z0, scalars]];
report["R(z) solves the Yang-Baxter equation: fermion and scalar", solvesYBE[rOf[z0], z0, fermions]];
report["R(z) solves the Yang-Baxter equation: two gluinos", solvesYBE[rOf[z0], z0, gauginos]];
report["R(z) solves the Yang-Baxter equation: covariant derivative of a scalar, and a scalar", solvesYBE[rOf[z0], z0, derivative]];
report["the exponent of F must be z: other exponents do not solve the equation", And @@ Table[! intertwineQ[rOf[p], z0, scalars], {p, {-z0, z0 + 1, 2 z0, 1/3}}]];
permute[s_] := substitute[{{3 - #1, 1}} &][s];
hop0[s_] := harmonic[Function[{i, n}, Limit[FunctionExpand[(-1)^i hopValue[i, n, p]/hopValue[0, 0, p]], p -> 0]]][s];
report["at z = 0 it becomes the graded permutation", And @@ (sameQ[hop0[#], permute[#]] & /@ {scalars, fermions, gauginos, derivative})];
report["it is the one-loop R-matrix: eigenvalues proportional to (-1)^J Gamma(J+1-z)/Gamma(J+1+z), J = 0, 1, 2",
  Module[{basis, m},   (* scalar fields without derivatives: J = 0, 1, 2 for the 20', 15 and singlet *)
    basis = Keys[NestWhile[Function[s, Association[# -> 1 & /@ Union[Keys[s], Flatten[Table[Keys[J[i, a, b][J[3 - i, b, a][<|k -> 1|>]]], {k, Keys[s]}, {i, 2}, {a, 5, 8}, {b, 5, 8}], 4]]]], scalars, Length[#1] =!= Length[#2] &, 2]];
    m = Transpose[Table[With[{im = rOf[z0][<|b -> 1|>]}, Lookup[im, Key[#], 0] & /@ basis], {b, basis}]];
    ev = Union[Eigenvalues[m]]; Sort[ev] === Sort[Table[(-1)^j Pochhammer[1 - z0, j]/Pochhammer[1 + z0, j], {j, 0, 2}]]]];
report["four-point amplitude: F(C;z) = (<23><41>/(<12><34>))^z, and the measure gives the MHV amplitude",
  And @@ Table[Module[{la = Table[{rnd, rnd}, 4], c, det},
      c[i_] := {ang[la[[i]], la[[2]]]/ang[la[[1]], la[[2]]], ang[la[[i]], la[[1]]]/ang[la[[2]], la[[1]]]};
      det = c[3][[1]] c[4][[2]] - c[4][[1]] c[3][[2]];
      c[3][[1]] c[4][[2]]/det === ang[la[[2]], la[[3]]] ang[la[[4]], la[[1]]]/(ang[la[[1]], la[[2]]] ang[la[[3]], la[[4]]]) &&
       1/(c[3][[1]] c[4][[2]] det) ang[la[[1]], la[[2]]]^-2 === ang[la[[1]], la[[2]]]/(ang[la[[2]], la[[3]]] ang[la[[3]], la[[4]]] ang[la[[4]], la[[1]]])], 5]];

section["2. Three-point R-matrices"];
bl = {{{0, 0}, 2, 1, <|{1, 1, 1, 0, 0, 0} -> 1|>}, {{0, 1, 0}, 2, 2, <|{1, 1, 0, 1, 0, 1, 0, 0, 0} -> 1|>}, {sym, 1, 2, <|Join[UnitVector[8, 1], UnitVector[8, 2] + UnitVector[8, 6], ConstantArray[0, 8]] -> 1|>}};
wh = {{{0, 0}, 2, 1, <|{0, 0, 0, 0, 2, 1} -> 1|>}, {{0, 1, 0}, 1, 2, <|{0, 0, 0, 0, 0, 0, 1, 1, 1} -> 1|>}, {sym, 1, 2, <|Join[ConstantArray[0, 16], UnitVector[8, 1] + UnitVector[8, 2] + UnitVector[8, 6]] -> 1|>}};
report["black vertex: R(z1,z2) R13(0) R23(z1) = z1 R13(0) R(z1,z2), for gl(2), gl(2|1), gl(4|4)", And @@ Table[setFock[3, k[[1]]]; blackQ[1, 2, k[[2]], k[[4]]], {k, bl}]];
report["black vertex: the second equation, with spaces 1 and 2 exchanged, holds with z2", And @@ Table[setFock[3, k[[1]]]; blackQ[2, 1, k[[3]], k[[4]]], {k, bl}]];
report["white vertex: R23(z1) R13(0) R(z1,z2) = z1 R(z1,z2) R13(0)", And @@ Table[setFock[3, k[[1]]]; whiteQ[2, 1, k[[2]], k[[4]], k[[{2, 3}]]], {k, wh}]];
report["white vertex: the second equation, with spaces 1 and 2 exchanged, holds with z2", And @@ Table[setFock[3, k[[1]]]; whiteQ[1, 2, k[[3]], k[[4]], k[[{2, 3}]]], {k, wh}]];
report["the equations fix the parameters: no other integer between -3 and 5 works", And @@ Table[setFock[3, k[[1]]];
    Select[Range[-3, 5], blackQ[1, 2, #, k[[4]]] &] === {k[[2]]}, {k, Most[bl]}] && And @@ Table[setFock[3, k[[1]]];
    Select[Range[-3, 5], whiteQ[2, 1, #, k[[4]], k[[{2, 3}]]] &] === {k[[2]]}, {k, Most[wh]}]];
charge[i_][s_] := times[1/2, plus@Table[J[i, a, a][s], {a, KK}]];
report["central charges z1/2, z2/2 and (z1+z2)/2 of the white vertex", And @@ Table[setFock[3, k[[1]]]; With[{w = white @@ k[[{2, 3}]], s = k[[4]]},
      sameQ[charge[1][w[s]], times[k[[2]]/2, w[s]]] && sameQ[charge[2][w[s]], times[k[[3]]/2, w[s]]] && sameQ[w[charge[3][s]], times[(k[[2]] + k[[3]])/2, w[s]]]], {k, wh}]];
report["integration over c1, c2 gives <12>^(-1-z3) <23>^(-1-z1) <31>^(-1-z2), and the same with square brackets",
  And @@ Table[Module[{l = N[Table[{rnd, rnd}, 3], 40], z1 = rnd/10, z2 = rnd/10, c, b}, b[i_, j_] := Abs[ang[l[[i]], l[[j]]]];
      (* spinor 3 = c1 spinor 1 + c2 spinor 2; the delta functions give delta^4(p) delta^8(q) or delta^4(p) delta^4(q) divided by b[1,2]^3 *)
      c = {ang[l[[3]], l[[2]]]/ang[l[[1]], l[[2]]], ang[l[[3]], l[[1]]]/ang[l[[2]], l[[1]]]};
      Max[Abs[l[[3]] - c . l[[{1, 2}]]]] < 10^-20 && closeQ[Abs[c[[1]]]^(-1 - z1) Abs[c[[2]]]^(-1 - z2)/b[1, 2]^3, b[1, 2]^(-1 + z1 + z2) b[2, 3]^(-1 - z1) b[3, 1]^(-1 - z2)]], 5]];
report["the fermionic delta functions: delta^8(q) for the black vertex, delta^4(q~)/[12]^4 for the white one",
  Module[{lt, c, eta = {e1, e2, e3}},
    lt = Table[{rnd, rnd}, 2]; lt = Append[lt, {5, 7} . lt]; c = {5, 7};   (* tilde lambda_3 = 5 tilde lambda_1 + 7 tilde lambda_2 *)
    Expand[ang[lt[[1]], lt[[2]]] (e3 - c . {e1, e2}) - (ang[lt[[2]], lt[[3]]] e1 + ang[lt[[3]], lt[[1]]] e2 + ang[lt[[1]], lt[[2]]] e3)] === 0 &&
     (* black: eta_1 = c1 eta_3, eta_2 = c2 eta_3 against lambda_3 = c1 lambda_1 + c2 lambda_2, legs 1, 2 incoming *)
     Expand[{e1, e2} . lt[[{1, 2}]] - e3 lt[[3]] - ({e1 - 5 e3, e2 - 7 e3} . lt[[{1, 2}]])] === {0, 0}]];

section["3. Gluing"];
report["four vertices glued as in the four-point diagram give R(z), with four variables decoupled",
  And @@ Table[Module[{e = {c15, c18, c26, c56, c63, c67, c74, c84}, z = rnd/10, cc, det, pt},
      cc = {c15 c56 c63, c18 c84 + c15 c56 c67 c74, c26 c63, c26 c67 c74}; det = cc[[1]] cc[[4]] - cc[[2]] cc[[3]]; pt = Thread[e -> N[Table[rnd, 8], 40]];
      {c15 c56 (c63 Z3 + c67 c74 Z4) + c18 c84 Z4, c26 (c63 Z3 + c67 c74 Z4)} - {cc[[1]] Z3 + cc[[2]] Z4, cc[[3]] Z3 + cc[[4]] Z4} // Expand // (# === {0, 0} &) &&
      closeQ[Abs[Times @@ (e^-{1 - z, 1 + z, 1, 1 - z, 1, 1 - z, 1 - z, 1 + z}) /. pt],
        Abs[Det[D[cc, {{c15, c18, c26, c67}}]]/(c56 c63 c74 c84) Abs[cc[[1]] cc[[4]]/det]^z/(cc[[1]] cc[[4]] det) /. pt]]], 4]];
paths[k_, a_, j_, i_] := paths[k, a, j, i] = If[j == i, 1, Sum[x[b, j + 1] paths[k, b, j + 1, i], {b, a, k}]];
cmat[n_, k_] := Table[Which[j <= k, KroneckerDelta[a, j], True, x[a, k + 1] paths[k, a, k + 1, j]], {a, k}, {j, n}];
faceOf[k_, a_, i_] := x[a, i]/If[a < k, x[a + 1, i], 1];
minor[c_, l_] := Det[c[[All, Mod[l, Length[c[[1]]], 1]]]];
cyc[c_] := Product[minor[c, Range[i, i + Length[c] - 1]], {i, Length[c[[1]]]}];
pairs = Flatten[Table[{n, k}, {n, 3, nmax}, {k, 1, n - 1}], 1];
report["lattice for any n and k: k(n-k) independent faces, and Product df/f = dC/(M_1 ... M_n)",
  And @@ Table[Module[{n = p[[1]], k = p[[2]], c, e, f, pt},
      c = cmat[n, k]; e = Flatten[Table[x[a, i], {a, k}, {i, k + 1, n}]]; f = Flatten[Table[faceOf[k, a, i], {a, k}, {i, k + 1, n}]]; pt = Thread[e -> Table[rnd, Length[e]]];
      Length[f] === k (n - k) && Abs[Det[D[Log[f], {e}] /. pt]/Det[D[Flatten[c[[All, k + 1 ;;]]], {e}] /. pt]] Abs[cyc[c /. pt]] === 1], {p, pairs}],
  "all k for n = 3, ..., " <> ToString[nmax]];

section["4. One-loop amplitude and spectral regularization"];
report["parametrisation of on-shell momenta, and d^4q/q^2 = t dt dx dy dtau/tau",
  Module[{q = t Outer[Times, {1, x0}, {1, y0}] + tau Outer[Times, {l1, l2}, {m1, m2}]},
    Simplify[Det[D[Flatten[q], {{t, x0, y0, tau}}]]^2 - (t/tau Det[q])^2] === 0]];
face = {0, 4, 0, -4, -2, 3, -2, -3, 0};
report["the assignment of face parameters raises every propagator to the power 1 - eps, with overall factor (<34>[21])^(-4 eps)",
  With[{z = face}, {z[[3]] - z[[5]] + z[[8]] - z[[7]], z[[5]] - z[[8]], z[[8]] - z[[4]], z[[7]] - z[[8]], z[[5]] + z[[7]] - z[[6]] - z[[8]],
      z[[4]] + z[[9]] - z[[5]] - z[[7]], z[[6]] - z[[9]] - z[[1]] + z[[8]], z[[1]] - z[[3]], z[[6]] + z[[8]] - z[[3]] - z[[9]], z[[2]] + z[[5]] + z[[7]] - z[[3]] - z[[6]] - z[[8]]}] ===
   {1, 1, 1, 1, -4, 0, 0, 0, 0, 0}, "exponents taken from the general formula in arXiv:1308.3494"];

(* box integral with propagators 1/(k^2)^(1-e) in D = 4 - 2 d, times s23 s12^(1-4e+..), x = s23/s12, as a Mellin-Barnes integral *)
mbPrefactor[e_, d_] := x/(Gamma[1 - e]^4 Gamma[4 - 2 d - 4 (1 - e)]);
mbSmooth[w_, e_, d_] := x^w Gamma[2 - 4 e + d + w] Gamma[1 - e + w]^2 Gamma[-w];
mbPole[e_, d_] := -1 + 3 e - d;                (* the double pole of Gamma[mbPole - w]^2, to be crossed *)
mbResidue[e_, d_] := -(D[mbSmooth[w, e, d] Gamma[1 + mbPole[e, d] - w]^2, w] /. w -> mbPole[e, d]);
mbValue[e_, d_, xv_] := (mbPrefactor[e, d] /. x -> xv) ((mbResidue[e, d] /. x -> xv) +
     NIntegrate[mbSmooth[-1/2 + I y, e, d] Gamma[mbPole[e, d] + 1/2 - I y]^2 /. x -> xv, {y, -40, 40}, WorkingPrecision -> 25, PrecisionGoal -> 10, AccuracyGoal -> 6, MaxRecursion -> 15]/(2 Pi));
regulated = Normal@Series[mbPrefactor[e, 0] mbResidue[e, 0], {e, 0, 0}];
report["regulated box integral: finite for eps > 0, with the expansion 1/eps^2 (s12/s23)^(-2 eps) - log^2(s12/s23)/2 - 7 Pi^2/6",
  FullSimplify[regulated - Normal@Series[1/e^2 x^(2 e) - Log[x]^2/2 - 7 Pi^2/6, {e, 0, 0}], x > 0] === 0,
  "the value was published in arXiv:1308.3494"];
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
report["the divergence is recovered for eps -> 0: eps^2 times the integral tends to 1",
  And @@ Table[Abs[e^2 mbValue[e, 0, 3/2] - 1] < 3 e, {e, {10^-2, 10^-3, 10^-4}}]];

Print["\nSummary: ", passed, " passed, ", failed, " failed   (", Round[AbsoluteTime[] - start], " s)"];
End[];
If[Global`runAsScript, Exit[If[Check12120850`failed == 0, 0, 1]]];
