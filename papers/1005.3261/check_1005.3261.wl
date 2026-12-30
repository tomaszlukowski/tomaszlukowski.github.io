(* ::Package:: *)
(* SPDX-License-Identifier: MIT -- Copyright (c) 2026 Tomasz Lukowski *)

(* =====================================================================
   Checks for arXiv:1005.3261
   V. V. Bazhanov, T. Lukowski, C. Meneghelli, M. Staudacher,
   "A Shortcut to the Q-Operator"

   Command line:  wolframscript -file check_1005.3261.wl
                  wolframscript -file check_1005.3261.wl 5     (longer chains, slower)
   Notebook:      Get["check_1005.3261.wl"]
                  maxLength = 3; Get["check_1005.3261.wl"]

   maxLength (3, 4 or 5, default 4) is the largest chain length used for operator identities.
   Conventions follow the paper: z = -I u, twist phi, f = 2 I Sin[phi/2]. The variable
   x = Exp[I phi/2] is used throughout; Tr Exp[-I phi h] converges for x > 1.
   ===================================================================== *)

Global`runAsScript = Length[$ScriptCommandLine] > 0 &&
  StringEndsQ[First[$ScriptCommandLine], "check_1005.3261.wl"];
If[Global`runAsScript && Length[$ScriptCommandLine] > 1,
  Global`maxLength = If[StringMatchQ[$ScriptCommandLine[[2]], DigitCharacter ..],
    ToExpression[$ScriptCommandLine[[2]]], $Failed]];
If[! ValueQ[Global`maxLength], Global`maxLength = 4];

Begin["Check10053261`"];

lmax = Global`maxLength;
If[! MemberQ[{3, 4, 5}, lmax], Print["The largest length must be 3, 4 or 5."];
  If[Global`runAsScript, Exit[2], Abort[]]];
start = AbsoluteTime[];
passed = 0; failed = 0;
section[t_] := Print["\n", t];
report[name_, ok_, detail_: ""] := (
  If[TrueQ[ok], passed++, failed++];
  Print[If[TrueQ[ok], "  PASS  ", "  FAIL  "], name];
  If[detail =!= "", Print["          ", detail]]);
zeroQ[m_] := AllTrue[Flatten[{m}], Together[#] === 0 &];
sci[y_] := If[y == 0, "0", ToString[NumberForm[N[y], 3, NumberFormat -> (If[#3 == "", #1, #1 <> "e" <> #3] &)], OutputForm]];
Print["arXiv:1005.3261  -  checks"];

(* ---------- oscillator operators ----------
   On v_n (several oscillators: v_n1 v_n2) an operator is a sum of terms v_n -> p(n) v_(n+s),
   stored as <|s -> p|>. *)
vars = {n1, n2};
clean[op_] := DeleteCases[Expand /@ op, 0];
plus[ops__] := clean[Merge[{ops}, Total]];
scale[c_, op_] := clean[(c #) & /@ op];
times[a_, b_] := clean[Merge[Flatten[Table[
     <|sa + sb -> b[sb] (a[sa] /. Thread[vars -> vars + sb])|>, {sa, Keys[a]}, {sb, Keys[b]}]], Total]];
times[a_, b_, c__] := times[times[a, b], c];
one = <|{0, 0} -> 1|>;
number[c_] := scale[c, one];
up[1] = <|{1, 0} -> 1|>; up[2] = <|{0, 1} -> 1|>;                 (* a^+ *)
down[1] = <|{-1, 0} -> n1|>; down[2] = <|{0, -1} -> n2|>;         (* a^- *)
osc[k_] := plus[times[up[k], down[k]], number[1/2]];              (* h *)
sameOp[a_, b_] := plus[a, scale[-1, b]] === <||>;
dot[a_, b_] := Table[plus @@ Table[times[a[[i, k]], b[[k, j]]], {k, 2}], {i, 2}, {j, 2}];
sameMat[a_, b_] := And @@ Flatten[Table[sameOp[a[[i, j]], b[[i, j]]], {i, 2}, {j, 2}]];
scaleRow[m_, c_] := Table[scale[c[[i]], m[[i, j]]], {i, 2}, {j, 2}];
scaleCol[m_, c_] := Table[scale[c[[j]], m[[i, j]]], {i, 2}, {j, 2}];

lPlus[z_, k_: 1] := {{plus[number[z], scale[-1, osc[k]]], up[k]}, {scale[-1, down[k]], one}};
lMinus[z_, k_: 1] := {{one, up[k]}, {down[k], plus[number[z], osc[k]]}};
spin3[j_, k_: 1] := plus[number[j], scale[-1, times[up[k], down[k]]]];
twoj[j_, k_: 1] := plus[number[2 j], scale[-1, times[up[k], down[k]]]];
lower["first", j_, k_: 1] := up[k];
raise["first", j_, k_: 1] := times[twoj[j, k], down[k]];
lower["second", j_, k_: 1] := times[up[k], twoj[j, k]];
raise["second", j_, k_: 1] := down[k];
lax[real_, z_, j_, k_: 1] := {{plus[number[z], spin3[j, k]], lower[real, j, k]},
   {raise[real, j, k], plus[number[z], scale[-1, spin3[j, k]]]}};

(* ===================================================================== *)
section["1. L-operators"];
comm[a_, b_] := plus[times[a, b], scale[-1, times[b, a]]];
report["both Holstein-Primakoff realizations satisfy the sl(2) relations with Casimir j(j+1)",
  And @@ Table[With[{p = raise[r, j], m = lower[r, j], t = spin3[j]},
     sameOp[comm[t, p], p] && sameOp[comm[t, m], scale[-1, m]] && sameOp[comm[p, m], scale[2, t]] &&
      sameOp[plus[times[t, t], scale[1/2, times[p, m]], scale[1/2, times[m, p]]], number[j (j + 1)]]],
    {r, {"first", "second"}}]];
(* R(x-y) (L(x) x 1)(1 x L(y)) = (1 x L(y))(L(x) x 1) R(x-y) on C^2 x C^2, R(z) = z + P *)
yangBaxter[l_] := Module[{lx = l[xx], ly = l[yy], left, right, r},
   r[a_, b_, c_, d_] := (xx - yy) Boole[a == c && b == d] + Boole[a == d && b == c];
   And @@ Flatten[Table[
      left = plus @@ Flatten[Table[If[r[a, b, e, g] === 0, <||>,
            scale[r[a, b, e, g], times[lx[[e, c]], ly[[g, d]]]]], {e, 2}, {g, 2}]];
      right = plus @@ Flatten[Table[If[r[e, g, c, d] === 0, <||>,
            scale[r[e, g, c, d], times[ly[[b, g]], lx[[a, e]]]]], {e, 2}, {g, 2}]];
      sameOp[left, right], {a, 2}, {b, 2}, {c, 2}, {d, 2}]]];
report["Yang-Baxter equation with R(z) = z + P for the sl(2) L-operator, any spin j",
  yangBaxter[lax["first", #, j] &] && yangBaxter[lax["second", #, j] &]];
report["Yang-Baxter equation for the oscillator L-operators L_+ and L_-",
  yangBaxter[lPlus[#] &] && yangBaxter[lMinus[#] &]];
limitOp[m_] := Map[clean[Map[Limit[Together[#], jj -> Infinity] &, #]] &, m, {2}];
report["L_+ and L_- as limits j -> Infinity of the sl(2) L-operator",
  sameMat[limitOp[scaleRow[lax["first", z - jj - 1/2, jj], {1, -1/(2 jj)}]], lPlus[z]] &&
   sameMat[limitOp[scaleCol[lax["first", z + jj + 1/2, jj], {1/(2 jj), 1}]], lMinus[z]]];
(* Exp[X] B Exp[-X] with X = a_1^+ a_2^-: the series of commutators terminates *)
conjugate[b_] := Module[{xop = times[up[1], down[2]], term = b, sum = b, k = 0},
   While[term =!= <||>, k++; term = scale[1/k, comm[xop, term]]; sum = plus[sum, term]]; sum];
bMinus[k_] := {{one, <||>}, {down[k], one}};
bPlus[k_] := {{one, up[k]}, {<||>, one}};
report["factorization L_-(z-j-1/2) L_+(z+j+1/2) = e^X B_- L_j(z) e^-X,  X = a1^+ a2^-",
  sameMat[dot[lMinus[z - j - 1/2, 1], lPlus[z + j + 1/2, 2]],
   Map[conjugate, dot[bMinus[1], lax["first", z, j, 2]], {2}]]];
(* Here the second realization is needed with J^+- -> -J^+- (see the list of misprints), an automorphism of sl(2) *)
flip[{{a_, b_}, {c_, d_}}] := {{a, scale[-1, b]}, {scale[-1, c], d}};
report["factorization L_+(z+j+1/2) L_-(z-j-1/2) = e^X L_j(z) B_+ e^-X  (with J^+- -> -J^+-)",
  sameMat[dot[lPlus[z + j + 1/2, 1], lMinus[z - j - 1/2, 2]],
   Map[conjugate, dot[flip[lax["second", z, j, 1]], bPlus[2]], {2}]]];

(* ===================================================================== *)
section["2. T- and Q-operators for chains of length L = 1 ... " <> ToString[lmax] <> " (exact)"];
(* Matrix elements of L(z) x ... x L(z) in the quantum space; only zero-weight words have a trace. *)
states[len_] := Tuples[{1, 2}, len];
words[lop_, len_] := words[lop, len] = Module[{l = lop},
   Table[If[Total[a] != Total[b], 0,
     Lookup[Fold[times, one, MapThread[l[[#1, #2]] &, {a, b}]], Key[{0, 0}], 0]],
    {a, states[len]}, {b, states[len]}]];
(* Sum_n q^n n^k with q = Exp[-I phi] = x^-2 *)
moment[0] = 1/(1 - q); moment[k_] := moment[k] = Factor[q D[moment[k - 1], q]];
fockTrace[p_, xv_] := If[p === 0, 0,
   CoefficientList[p, n1] . Table[moment[k] /. q -> xv^-2, {k, 0, Exponent[p, n1]}]];
zNorm[xv_] := 1/(xv - 1/xv);                                     (* Z(phi) = Tr Exp[-I phi h] *)
(* Q_+-(z) = x^(+-z) A_+-(z); the exponentials are kept apart *)
aPoly["+", len_, xv_] := aPoly["+", len, xv] =
   Map[Expand[xv^-1 fockTrace[#, xv]/zNorm[xv]] &, words[lPlus[zz], len], {2}];
aPoly["-", len_, xv_] := aPoly["-", len, xv] =
   Map[Expand[xv^-1 fockTrace[#, xv]/zNorm[xv]] &, words[lMinus[zz], len], {2}];
tPlusPoly[len_, xv_] := tPlusPoly[len, xv] =                     (* without the factor x^(2j) *)
   Map[Expand[fockTrace[#, xv]] &, words[lax["first", zz, jj], len], {2}];
tFinite[len_, spin_, xv_] := tFinite[len, spin, xv] = Map[If[# === 0, 0,
      Expand[Sum[xv^(2 (spin - n)) (# /. {n1 -> n, jj -> spin}), {n, 0, 2 spin}]]] &,
    words[lax["first", zz, jj], len], {2}];
(* x^e for e linear in the formal variables, with x = r^2 *)
formal = {z, w, j, k};
pow[r_, e_] := r^(2 (e /. Thread[formal -> 0])) Times @@ (exp[#]^Coefficient[Expand[e], #] & /@ formal);
qOp[s_, len_, r_, arg_] := pow[r, If[s == "+", 1, -1] arg] (aPoly[s, len, r^2] /. zz -> arg);
tPlus[len_, r_, spin_, arg_] := pow[r, 2 spin] (tPlusPoly[len, r^2] /. {zz -> arg, jj -> spin});
twistF[r_] := r^2 - r^-2;                                        (* 2 I Sin[phi/2] *)
(* T_j for any complex spin from the fundamental relation *)
tOp[len_, r_, spin_, arg_] := (qOp["+", len, r, arg + spin + 1/2] . qOp["-", len, r, arg - spin - 1/2] -
     qOp["-", len, r, arg + spin + 1/2] . qOp["+", len, r, arg - spin - 1/2])/twistF[r];
rValues = {3/2, 7/5};
all[test_] := And @@ Flatten[Table[test[len, r], {len, lmax}, {r, rValues}]];
half = 1/2;
report["f T_j^+(z) = Q_+(z+j+1/2) Q_-(z-j-1/2) for any complex spin j",
  all[Function[{len, r}, zeroQ[twistF[r] tPlus[len, r, j, z] -
       qOp["+", len, r, z + j + half] . qOp["-", len, r, z - j - half]]]]];
report["f T_j(z) = Q_+ Q_- - Q_- Q_+ with T_j a trace over 2j+1 states, j = 0 ... 2",
  all[Function[{len, r}, zeroQ[Table[(tFinite[len, s, r^2] /. zz -> z) - tOp[len, r, s, z], {s, 0, 2, half}]]]]];
report["[T(z), Q_+-(w)] = 0,  [Q_+(z), Q_-(w)] = 0,  [Q_+-(z), Q_+-(w)] = 0",
  all[Function[{len, r}, Module[{t = tFinite[len, half, r^2] /. zz -> z, ap, am, bp, bm},
      {ap, am} = aPoly[#, len, r^2] & /@ {"+", "-"}; {bp, bm} = {ap, am} /. zz -> w; {ap, am} = {ap, am} /. zz -> z;
      zeroQ[{t . bp - bp . t, t . bm - bm . t, ap . bm - bm . ap, ap . bp - bp . ap, am . bm - bm . am}]]]]];
report["quantum Wronskian Q_+(z+1/2) Q_-(z-1/2) - Q_-(z+1/2) Q_+(z-1/2) = f z^L",
  all[Function[{len, r}, zeroQ[tOp[len, r, 0, z] - z^len IdentityMatrix[2^len]]]]];
report["Baxter equation T(z) Q(z) = (z+1/2)^L Q(z-1) + (z-1/2)^L Q(z+1) for Q_+ and Q_-",
  all[Function[{len, r}, And @@ Table[zeroQ[(tFinite[len, half, r^2] /. zz -> z) . qOp[s, len, r, z] -
         (z + half)^len qOp[s, len, r, z - 1] - (z - half)^len qOp[s, len, r, z + 1]], {s, {"+", "-"}}]]]];
report["fusion T_j(z+1/2) T_j(z-1/2) = (z+j+1/2)^L (z-j-1/2)^L + T_(j+1/2)(z) T_(j-1/2)(z), j = 1/2, 1, 3/2",
  all[Function[{len, r}, Module[{t = Function[{s, v}, tFinite[len, s, r^2] /. zz -> v]},
      zeroQ[Table[t[s, z + half] . t[s, z - half] - ((z + s + half) (z - s - half))^len IdentityMatrix[2^len] -
          t[s + half, z] . t[s - half, z], {s, half, 3/2, half}]]]]]];
report["Q_+(z,phi) = R Q_-(z,-phi) R with the spin reversal R", all[Function[{len, r},
    zeroQ[aPoly["+", len, r^2] - Reverse[Reverse[aPoly["-", len, r^-2]], 2]]]]];
report["trace over B_- is Z(phi) times the identity", And @@ Table[
    zeroQ[Map[fockTrace[#, 9/4] &, words[bMinus[1], len], {2}] 4/9 - zNorm[9/4] IdentityMatrix[2^len]], {len, lmax}]];
(* Appendix A: numbers for the arguments, exact arithmetic (integer powers of r) *)
numQ[s_, len_, r_, v_] := r^(If[s == "+", 2, -2] v) (aPoly[s, len, r^2] /. zz -> v);
numT[len_, r_, s_, v_] := (numQ["+", len, r, v + s + half] . numQ["-", len, r, v - s - half] -
     numQ["-", len, r, v + s + half] . numQ["+", len, r, v - s - half])/twistF[r];
report["Appendix A: generalized Baxter equation T_j(z+z') Q(z) = ...", all[Function[{len, r},
    With[{z0 = 5/2, z1 = 4, s = 3/2}, And @@ Table[zeroQ[numT[len, r, s, z0 + z1] . numQ[sg, len, r, z0] -
         numT[len, r, (s - z1 - half)/2, z0 + (z1 - s - half)/2] . numQ[sg, len, r, z0 + z1 + s + half] -
         numT[len, r, (s + z1 - half)/2, z0 + (z1 + s + half)/2] . numQ[sg, len, r, z0 + z1 - s - half]],
       {sg, {"+", "-"}}]]]]];
report["Appendix A: generalized fusion relation T_j(z) T_j'(z') = ...", all[Function[{len, r},
    With[{z0 = 5/2, z1 = 9, s = 3/2, t = 2}, zeroQ[numT[len, r, s, z0] . numT[len, r, t, z1] -
       numT[len, r, (z0 - z1 + s - t - 1)/2, (z0 + z1 + s + t + 1)/2] .
        numT[len, r, (z0 - z1 - s + t - 1)/2, (z0 + z1 - s - t - 1)/2] -
       numT[len, r, (z1 - z0 + t + s)/2, (z1 + z0 + t - s)/2] .
        numT[len, r, (z0 - z1 + s + t)/2, (z0 + z1 + s - t)/2]]]]]];

(* ===================================================================== *)
section["3. Explicit results for L = 1 and L = 2 (Appendix B)"];
cot = Cot[phi/2];
(* A_+-(u) = I^p A_+-(z) with p the degree, i.e. the number of diagonal L-entries that contain z.
   From here on the auxiliary product is L_L ... L_2 L_1, as in Eqs. (monodromy) and (Baxteru). *)
degree["-", len_] := (Count[#, 2] & /@ states[len]); degree["+", len_] := (Count[#, 1] & /@ states[len]);
reversal[len_] := Table[Boole[b === Reverse[a]], {a, states[len]}, {b, states[len]}];
inU[s_, len_, xv_] := Map[Expand, reversal[len] . ((aPoly[s, len, xv] /. zz -> -I u) (I^degree[s, len])) . reversal[len], {2}];
same[a_, b_] := AllTrue[Flatten[a - b], PossibleZeroQ[FullSimplify[ExpToTrig[TrigToExp[# /. X -> Exp[I phi/2]]]]] &];
quad = u^2 - 1/4 + 1/(2 Sin[phi/2]^2);
qm1 = DiagonalMatrix[{1, u + cot/2}]; qp1 = DiagonalMatrix[{u - cot/2, 1}];
t1 = DiagonalMatrix[2 u Cos[phi/2] + {-1, 1} Sin[phi/2]];
qm2 = {{1, 0, 0, 0}, {0, u + cot/2, cot/2 + I/2, 0}, {0, cot/2 - I/2, u + cot/2, 0}, {0, 0, 0, quad + u cot}};
qp2 = {{quad - u cot, 0, 0, 0}, {0, u - cot/2, -cot/2 - I/2, 0}, {0, -cot/2 + I/2, u - cot/2, 0}, {0, 0, 0, 1}};
t2 = {{(2 u^2 - 1/2) Cos[phi/2] - 2 u Sin[phi/2], 0, 0, 0}, {0, (2 u^2 + 1/2) Cos[phi/2], -Exp[I phi/2], 0},
   {0, -Exp[-I phi/2], (2 u^2 + 1/2) Cos[phi/2], 0}, {0, 0, 0, (2 u^2 - 1/2) Cos[phi/2] + 2 u Sin[phi/2]}};
tU[len_, xv_] := Map[Expand, I^len reversal[len] . tFinite[len, half, xv] . reversal[len] /. zz -> -I u, {2}];
report["L = 1: Q_-(u), Q_+(u), T(u)", same[inU["-", 1, X], qm1] && same[inU["+", 1, X], qp1] && same[tU[1, X], t1]];
report["L = 2: Q_-(u)", same[inU["-", 2, X], qm2]];
report["L = 2: Q_+(u)", same[inU["+", 2, X], qp2]];
report["L = 2: T(u)", same[tU[2, X], t2]];
eigenOK[m_, list_] := PossibleZeroQ[FullSimplify[TrigToExp[CharacteristicPolynomial[m, y] - Times @@ (list - y)]]];
report["L = 2: lists of eigenvalues",
  eigenOK[qm2, {1, u + Cot[phi/4]/2, u - Tan[phi/4]/2, quad + u cot}] &&
   eigenOK[qp2, {1, u - Cot[phi/4]/2, u + Tan[phi/4]/2, quad - u cot}] &&
   eigenOK[t2, {t2[[1, 1]], (2 u^2 + 1/2) Cos[phi/2] + 1, (2 u^2 + 1/2) Cos[phi/2] - 1, t2[[4, 4]]}]];

(* ===================================================================== *)
section["4. Hamiltonian and shift operator, L = 2 ... 5, phi = 7/10"];
prec = 60; tol = 10^-25;
small[m_] := Max[Abs[Flatten[{N[m, prec]}]]] < tol;
phi0 = N[7/10, prec]; x0 = Exp[I phi0/2];
pauli3 = {{1, 0}, {0, -1}}/2; sp = {{0, 1}, {0, 0}}; sm = {{0, 0}, {1, 0}}; id2 = IdentityMatrix[2];
site[m_, l_, len_] := KroneckerProduct @@ Join[{{{1}}}, ReplacePart[ConstantArray[id2, len], l -> m]];
hTwist[len_, ph_] := Sum[With[{n = Mod[l, len] + 1}, IdentityMatrix[2^len] - 4 site[pauli3, l, len] . site[pauli3, n, len] -
      2 Exp[I ph/len] site[sp, l, len] . site[sm, n, len] - 2 Exp[-I ph/len] site[sm, l, len] . site[sp, n, len]], {l, len}];
(* the original Hamiltonian with S^+-_(L+1) = Exp[-+ I phi] S^+-_1 *)
hBoundary[len_, ph_] := Sum[With[{n = Mod[l, len] + 1, c = If[l == len, ph, 0]},
     IdentityMatrix[2^len] - 4 site[pauli3, l, len] . site[pauli3, n, len] -
      2 Exp[I c] site[sp, l, len] . site[sm, n, len] - 2 Exp[-I c] site[sm, l, len] . site[sp, n, len]], {l, len}];
gauge[len_, a_] := DiagonalMatrix[Exp[I a Sum[l Diagonal[site[pauli3, l, len]], {l, len}]]];
(* T(u) from the 2 x 2 Lax matrices: Tr diag(x, 1/x) L_L(u) ... L_1(u) *)
laxU[l_, len_, v_] := {{v IdentityMatrix[2^len] + I site[pauli3, l, len], I site[sm, l, len]},
   {I site[sp, l, len], v IdentityMatrix[2^len] - I site[pauli3, l, len]}};
tLax[len_, v_, xv_] := Module[{m = laxU[len, len, v]},
   Do[m = Table[Sum[m[[a, c]] . laxU[l, len, v][[c, b]], {c, 2}], {a, 2}, {b, 2}], {l, len - 1, 1, -1}];
   xv m[[1, 1]] + m[[2, 2]]/xv];
lens = Range[2, 5];
v0 = N[31/100, prec];
report["T(u) from the monodromy of Lax operators equals I^L T_(1/2)(z)",
  And @@ Table[small[tLax[len, v0, x0] - (tU[len, x0] /. u -> v0)], {len, lens}]];
report["the twisted Hamiltonians H_phi and H~_phi are related by the similarity transformation C(phi/L)",
  And @@ Table[small[gauge[len, phi0/len] . hTwist[len, phi0] . Inverse[gauge[len, phi0/len]] - hBoundary[len, phi0]], {len, lens}]];
i2 = I/2;
logT[len_] := 2 len IdentityMatrix[2^len] - 2 I Inverse[tLax[len, i2, x0]] . (D[tLax[len, y, x0], y] /. y -> i2);
hamOK[s_] := And @@ Table[small[logT[len] - hBoundary[len, s phi0]], {len, lens}];
report["2L - 2I d/du log T(u) at u = I/2 is the twisted Hamiltonian H~ (twist -phi for the order L_L ... L_1)", hamOK[-1],
  "equal to H~_phi: " <> ToString[hamOK[1]] <> ",  equal to H~_(-phi): " <> ToString[hamOK[-1]]];
shift[len_] := Table[Boole[a === RotateRight[b]] , {a, states[len]}, {b, states[len]}];
uOp[len_, s_] := I^-len tLax[len, i2, x0] . MatrixExp[-I s phi0 site[pauli3, len, len]];
shiftOK[s_] := And @@ Table[small[uOp[len, s] - shift[len]] || small[uOp[len, s] - Transpose[shift[len]]], {len, lens}];
report["I^-L T(I/2) Exp[-I phi S^3_L] is the lattice translation by one site", shiftOK[1],
  If[shiftOK[1], "", "with the opposite sign of phi: " <> ToString[shiftOK[-1]]]];

(* ===================================================================== *)
section["5. Bethe equations from the eigenvalues of Q_+-, L = 2 ... 5, phi = 7/10"];
eigenPolys[len_, xv_] := eigenPolys[len, xv] = Module[{t, vecs, inv, d, out = {}},
   (* diagonalize T(u) in every magnon sector, then read off A_+-(u) *)
   Do[Module[{pos = Flatten[Position[degree["-", len], m]]},
     t = (tU[len, xv] /. u -> N[137/100, prec])[[pos, pos]];
     vecs = Transpose[Eigenvectors[t]]; inv = Inverse[vecs];
     d = Function[a, Diagonal[inv . a[[pos, pos]] . vecs]];
     out = Join[out, Transpose[{ConstantArray[m, Length[pos]], Expand[d[inU["-", len, xv]]], Expand[d[inU["+", len, xv]]],
         Expand[d[tU[len, xv]]], Expand[d[hBoundary[len, -phi0]]]}]]], {m, 0, len}];
   out];
rootsOf[p_] := If[FreeQ[p, u], {}, u /. NSolve[Chop[p, 10^-40] == 0, u, WorkingPrecision -> prec - 15]];
bethe[us_, len_, tw_] := Max[0, Table[Abs[((us[[a]] + i2)/(us[[a]] - i2))^len tw -
      Product[If[a == b, 1, (us[[a]] - us[[b]] + I)/(us[[a]] - us[[b]] - I)], {b, Length[us]}]], {a, Length[us]}]];
energy[us_] := Total[2/(us^2 + 1/4)];
data = Table[eigenPolys[len, x0], {len, lens}];
rootData = Table[{rootsOf[s[[2]]], rootsOf[s[[3]]]}, {set, data}, {s, set}];
flat = Flatten[Table[{lens[[a]], data[[a, b]], rootData[[a, b]]}, {a, Length[lens]}, {b, Length[data[[a]]]}], 1];
report["all 2^L eigenvalues: A_-(u) has M and A_+(u) has L-M roots, leading coefficient 1",
  Length /@ data === 2^lens && AllTrue[flat, Function[f, Length[f[[3, 1]]] == f[[2, 1]] && Length[f[[3, 2]]] == f[[1]] - f[[2, 1]] &&
      small[Coefficient[f[[2, 2]], u, f[[2, 1]]] - 1] && small[Coefficient[f[[2, 3]], u, f[[1]] - f[[2, 1]]] - 1]]]];
(* every eigenspace of T is one-dimensional, so the off-diagonal elements must vanish *)
worst = Max[bethe[#[[3, 1]], #[[1]], Exp[I phi0]] & /@ flat];
report["roots of A_-: ((u+I/2)/(u-I/2))^L e^(I phi) = Prod (u_k-u_j+I)/(u_k-u_j-I)", worst < 10^-15];
worst = Max[bethe[#[[3, 2]], #[[1]], Exp[-I phi0]] & /@ flat];
report["roots of A_+: the dual Bethe equations with e^(-I phi)", worst < 10^-15];
report["energies E = 2 Sum 1/(u_k^2+1/4) from both sets of roots equal the eigenvalues of the Hamiltonian",
  AllTrue[flat, Abs[energy[#[[3, 1]]] - #[[2, 5]]] < 10^-15 && Abs[energy[#[[3, 2]]] - #[[2, 5]]] < 10^-15 &]];
baxterA[f_, e_, a_] := With[{len = f[[1]], tt = f[[2, 4]], p = f[[2, a]], y0 = N[1/3 + I/5, prec]}, small[((tt p) /. u -> y0) -
     x0^e (y0 + i2)^len (p /. u -> y0 - I) - x0^-e (y0 - i2)^len (p /. u -> y0 + I)]];
report["T(u) A_-+(u) = e^(+-I phi/2) (u+I/2)^L A_-+(u-I) + e^(-+I phi/2) (u-I/2)^L A_-+(u+I)",
  AllTrue[flat, baxterA[#, 1, 2] && baxterA[#, -1, 3] &]];
report["T(u) = 2 Cos[phi/2] Prod (u - w_k)", AllTrue[flat, small[Coefficient[#[[2, 4]], u, #[[1]]] - 2 Cos[phi0/2]] &]];

(* ===================================================================== *)
section["6. Limit of vanishing twist, L = 2 ... 4"];
(* phi = 10^-100 with 600 digits: corrections are at most of order Sqrt[phi] *)
eps = 10^-100; xe = SetPrecision[Exp[I eps/2], 600]; fe = xe - 1/xe;
near[m_] := Max[Abs[Flatten[{m}]]] < 10^-25;
qe[s_, len_, v_] := Exp[If[s == "+", 1, -1] I eps v/2] (aNum[s, len] /. zz -> v);
aNum[s_, len_] := aNum[s, len] = aPoly[s, len, xe];
total[m_, len_] := Sum[site[m, l, len], {l, len}];
invariant[m_, len_] := And @@ (near[total[#, len] . m - m . total[#, len]] & /@ {pauli3, sp, sm});
(* T_j at phi = 0 for complex j: Tr (J^3)^k = k! [t^k] Sinh[t nu]/Sinh[t/2], nu = j + 1/2 *)
traceMoment[k_] := traceMoment[k] = Expand[k! SeriesCoefficient[Sinh[t (jj + 1/2)]/Sinh[t/2], {t, 0, k}]];
tZero[len_] := tZero[len] = Map[If[# === 0, 0, With[{c = CoefficientList[Expand[# /. n1 -> jj - m3], m3]},
       Expand[c . Table[traceMoment[k], {k, 0, Length[c] - 1}]]]] &, words[lax["first", zz, jj], len], {2}];
tZeroAt[len_, s_, v_] := tZero[len] /. {jj -> s, zz -> v};
pZero[len_, z0_, v_] := tZeroAt[len, (z0 - v - 1)/2, (z0 + v)/2];
zlens = {2, 3, 4};
report["T_j(z) at phi = 0 from the fundamental relation and from the continued trace, j = 1/2, 3/7, -2/5+I",
  And @@ Flatten[Table[near[(qe["+", len, v + s + half] . qe["-", len, v - s - half] -
         qe["-", len, v + s + half] . qe["+", len, v - s - half])/fe - tZeroAt[len, s, v]],
     {len, zlens}, {s, {1/2, 3/7, -2/5 + I}}, {v, {2/7}}]]];
(* total spin operator J *)
casimir[len_] := total[pauli3, len] . total[pauli3, len] + (total[sp, len] . total[sm, len] + total[sm, len] . total[sp, len])/2;
spins[len_] := Range[Mod[len, 2]/2, len/2];
projector[len_, s_] := projector[len, s] = Dot @@ Append[Table[(casimir[len] - t (t + 1) IdentityMatrix[2^len])/(s (s + 1) - t (t + 1)),
      {t, DeleteCases[spins[len], s]}], IdentityMatrix[2^len]];
s3proj[len_, m_] := DiagonalMatrix[Boole[# == m] & /@ Diagonal[total[pauli3, len]]];
functionOf[f_, len_] := Sum[If[m >= -s && m <= s, f[s, m] projector[len, s] . s3proj[len, m], 0], {s, spins[len]}, {m, -len/2, len/2}];
report["Q_+- diverge as phi^-(J +- S^3)", And @@ Flatten[Table[
     10^-6 < Max[Abs[qe[sg, len, 2/7] . functionOf[Function[{s, m}, eps^(s + If[sg == "+", 1, -1] m)], len]]] < 10^6,
     {len, zlens}, {sg, {"+", "-"}}]]];
(* in the z convention the factors are (-+ I phi)^((J +- S^3)/2), see the list of misprints *)
renormalized[sg_, len_, v_] := With[{e = If[sg == "+", 1, -1]},
   With[{h = functionOf[Function[{s, m}, SetPrecision[(-e I eps)^((s + e m)/2), 600]], len],
      c = functionOf[Function[{s, m}, (s - e m)!/(2 s)!], len]}, c . h . qe[sg, len, v] . h]];
limits = Table[{renormalized["+", len, v], renormalized["-", len, v]}, {len, zlens}, {v, {2/7, 5/3}}];
report["renormalized Q(z): both signs give the same, su(2) invariant operator",
  And @@ Flatten[Table[near[limits[[a, b, 1]] - limits[[a, b, 2]]] && invariant[limits[[a, b, 1]], zlens[[a]]], {a, 3}, {b, 2}]]];
(* leading power of z in the multiplet of spin J *)
big = 10^30; powers = Table[{s, Module[{m = renormalized["-", len, big], p = projector[len, s]},
      Tr[p . m]/Tr[p]/big^(len/2 - s)]}, {len, zlens}, {s, spins[len]}];
report["its eigenvalues are z^(L/2-J) + ... = z^M + ... on multiplets of spin J", near[Flatten[powers[[All, All, 2]]] - 1]];
subtracted[sg_, len_, z0_, v_] := qe[sg, len, v] . Inverse[qe[sg, len, z0]];
za = 3/11; zb = -7/5; zc = 2/7; zd = 9/4;
qz = Table[subtracted["+", len, za, zc], {len, zlens}];
report["Q_(z0)(z) = lim Q_+-(z) Q_+-(z0)^-1: finite, same for both signs, su(2) invariant", And @@ Table[
    near[qz[[a]] - subtracted["-", zlens[[a]], za, zc]] && invariant[qz[[a]], zlens[[a]]] && Max[Abs[qz[[a]]]] < 10^6, {a, 3}]];
report["Q_(z0)(z1) Q_(z0')(z2) = Q_(z0)(z2) Q_(z0')(z1)", And @@ Table[near[
     qz[[a]] . subtracted["+", zlens[[a]], zb, zd] - subtracted["+", zlens[[a]], za, zd] . subtracted["+", zlens[[a]], zb, zc]], {a, 3}]];
baxterZero[fun_, len_] := near[tZeroAt[len, half, zc] . fun[zc] - (zc + half)^len fun[zc - 1] - (zc - half)^len fun[zc + 1]];
report["P_(z0)(z) = T_((z0-z-1)/2)((z0+z)/2) and Q_(z0)(z) solve the Baxter equation; P is su(2) invariant", And @@ Table[
    baxterZero[pZero[len, za, #] &, len] && baxterZero[subtracted["+", len, za, #] &, len] && invariant[pZero[len, za, zc], len], {len, zlens}]];
(* the sign is opposite to the printed one, see the list of misprints *)
report["T_j(z) = P(z-j-1/2) Q(z+j+1/2) - P(z+j+1/2) Q(z-j-1/2) at phi = 0, any z0 and j", And @@ Flatten[Table[
     near[tZeroAt[len, s, zc] + pZero[len, z0, zc + s + half] . subtracted["+", len, z0, zc - s - half] -
        pZero[len, z0, zc - s - half] . subtracted["+", len, z0, zc + s + half]], {len, zlens}, {s, {0, 1/2, 3/7}}, {z0, {za, zb}}]]];
(* finite twist, exact: P, Q and N of Section 4.4 with x = 9/4 *)
(rr = 3/2; pt[len_, z0_, v_] := (numQ["-", len, rr, v] . numQ["+", len, rr, z0] - numQ["+", len, rr, v] . numQ["-", len, rr, z0])/twistF[rr];
 qt[len_, z0_, v_] := (numQ["-", len, rr, v] . Inverse[numQ["-", len, rr, z0]] + numQ["+", len, rr, v] . Inverse[numQ["+", len, rr, z0]])/2;
 nt[len_, z0_, v_] := twistF[rr]/4 (Inverse[numQ["-", len, rr, z0] . numQ["+", len, rr, v]] - Inverse[numQ["-", len, rr, v] . numQ["+", len, rr, z0]]);
 {t1p, t2p, y1, y2} = {3, 5/2, 7/2, 2};
 report["finite twist: Wronskian relation, SL(2) rotation from z0 to z0' and the relation N P = Q Q - Q Q", And @@ Table[
    zeroQ[numT[len, rr, 1/2, y1] + pt[len, t1p, y1 + 1] . qt[len, t1p, y1 - 1] - pt[len, t1p, y1 - 1] . qt[len, t1p, y1 + 1]] &&
    zeroQ[pt[len, t2p, y1] - qt[len, t1p, t2p] . pt[len, t1p, y1] - pt[len, t2p, t1p] . qt[len, t1p, y1]] &&
    zeroQ[qt[len, t2p, y1] - nt[len, t2p, t1p] . pt[len, t1p, y1] - qt[len, t2p, t1p] . qt[len, t1p, y1]] &&
    zeroQ[qt[len, t1p, t2p] . qt[len, t2p, t1p] - pt[len, t2p, t1p] . nt[len, t2p, t1p] - IdentityMatrix[2^len]] &&
    zeroQ[nt[len, t1p, t2p] . pt[len, y2, y1] - qt[len, t1p, y1] . qt[len, t2p, y2] + qt[len, t1p, y2] . qt[len, t2p, y1]], {len, 3}]]);
(* eigenvalues of P for highest weight states: leading coefficient times Prod (z0 - z_k) *)
prefactor = Flatten[Table[Module[{m = pZero[len, za, big], qm = subtracted["+", len, za, big], p = projector[len, s]},
     (* P Q ~ c z^(L-M+1) z^M, where Prod (z0 - z_k) drops out *)
     near[p . (m . qm/big^(len + 1) + IdentityMatrix[2^len]/(2 s + 1))]], {len, zlens}, {s, spins[len]}]];
report["P_(z0)(z) = -Prod (z0-z_k)/(L-2M+1) z^(L-M+1) + ... on multiplets with M = L/2 - J", And @@ prefactor];
covariant[len_] := With[{g = 3/7}, near[Inverse[qe["-", len, za]] . MatrixExp[g total[sm, len]] . qe["-", len, za] - IdentityMatrix[2^len]] &&
    near[Inverse[qe["+", len, za]] . MatrixExp[g total[sp, len]] . qe["+", len, za] - IdentityMatrix[2^len]]];
report["Appendix D: Exp[g S^-] Q_- = Q_- (1 + O(phi)) and Exp[g S^+] Q_+ = Q_+ (1 + O(phi))", And @@ (covariant /@ zlens)];

(* ===================================================================== *)
section["7. Traces for complex spin (Appendix C)"];
report["regularized trace: Sum_n (e^(-I phi(n-nu)) - e^(-I phi(n+nu))) = e^(I phi/2) Sin[nu phi]/Sin[phi/2]",
  PossibleZeroQ[FullSimplify[TrigToExp[(Exp[I phi nu] - Exp[-I phi nu])/(1 - Exp[-I phi]) - Exp[I phi/2] Sin[nu phi]/Sin[phi/2]]]]];
report["trace functional equals the ordinary trace of (J^3)^k for spin 0, 1/2, ..., 3 and k = 0 ... 6", And @@ Flatten[Table[
     (traceMoment[k] /. jj -> s) == Sum[If[k == 0, 1, m^k], {m, -s, s}], {k, 0, 6}, {s, 0, 3, 1/2}]]];
(* after the angular integrations the measure is Exp[-r1 - r2] dr1 dr2 with r_k = gamma^k gammabar_k *)
pronko[n_] := Total[Last[#] Times @@ (First[#]!) & /@
     CoefficientRules[(Exp[t/2] r1 + Exp[-t/2] r2)^(n - 1), {r1, r2}]]/(n - 1)!;
report["Pronko's integral gives Sinh[t nu]/Sinh[t/2]  (2 nu = 1 ... 6)", And @@ Table[
    PossibleZeroQ[Simplify[TrigToExp[pronko[n] Sinh[t/2] - Sinh[t n/2]]]], {n, 6}]];

(* ===================================================================== *)
section["8. Two-cut root distributions (Section 4.5 and Appendix F)"];
half2[us_] := Join[us, -us];
(* M/2 roots with positive real part and mode number 1; the other half is their mirror image *)
logBethe[us_, len_] := Module[{all = half2[us]}, Table[-I (len Log[(us[[a]] + i2)/(us[[a]] - i2)] -
      Sum[If[a == b, 0, Log[(us[[a]] - all[[b]] + I)/(us[[a]] - all[[b]] - I)]], {b, Length[all]}]), {a, Length[us]}]];
jacobian[us_, len_] := Module[{m = Length[us], kern = 2/(#^2 + 1) &}, Table[
    If[a == b, -len/(us[[a]]^2 + 1/4) + Sum[If[c == a, 0, kern[us[[a]] - us[[c]]]], {c, m}] + Sum[If[c == a, 2, 1] kern[us[[a]] + us[[c]]], {c, m}],
     -kern[us[[a]] - us[[b]]] + kern[us[[a]] + us[[b]]]], {a, m}, {b, m}]];
(* the logarithms are used modulo 2 Pi, so that the products of the Bethe equations are solved *)
newton[start_, len_, dig_] := Module[{v = start, f, n = 0, d = 1},
   While[d > 10^(5 - dig) && n < 60, f = logBethe[v, len]; f = f - 2 Pi Round[Re[f]/(2 Pi)]; d = Max[Abs[f]];
    If[d > 10^(5 - dig), v = SetPrecision[v - LinearSolve[jacobian[v, len], f], dig + 5]]; n++]; {v, n < 60}];
(* start from Hermite roots at large L, then lower L in steps of about 5 percent *)
solveChain[m_, len_] := Module[{zk, v, l = 20 m, lnew, ok = True},
   zk = y /. NSolve[HermiteH[m/2, y] == 0, y, WorkingPrecision -> 25];
   {v, ok} = newton[(l + I zk Sqrt[2 l])/(2 Pi), l, 15];
   While[ok && l > len, lnew = Max[len, l - Max[2, 2 Floor[l/40]]]; {v, ok} = newton[v lnew/l, lnew, 15]; l = lnew];
   {v, ok} = newton[SetPrecision[v, 140], len, 130]; {v, ok}];
(* Linear equations for P(u) = Sum c_k u^k. The equation from u^(k+M-1) starts with I (k-M) c_k, so that they are
   triangular; c_M is free, because P + alpha Q is also a solution, and is fixed by P(u0) = 0. The equations not
   used in the solution are then a test. *)
wronskianP[us_, len_, u0_] := Module[{m = 2 Length[us], qf, qa, qb, ks, col, mat, rhs, rows, sol, p, res},
   qf = Expand[Times @@ (u^2 - us^2)]; qa = Expand[qf /. u -> u - i2]; qb = Expand[qf /. u -> u + i2];
   ks = DeleteCases[Range[0, len - m + 1], m];
   col[k_] := PadRight[CoefficientList[Expand[(u + i2)^k qa - (u - i2)^k qb], u], len + 2][[;; len + 2]];
   mat = Transpose[col /@ ks]; rhs = N[UnitVector[len + 2, len + 1], 140]; rows = ks + m;
   sol = LinearSolve[mat[[rows]], rhs[[rows]]];
   res = Max[Abs[mat . sol - rhs]]; p = sol . u^ks;
   {Collect[Expand[p - (p /. u -> u0)/(qf /. u -> u0) qf], u], qf, res}];
dualBethe[ws_, len_] := Max[Table[Abs[((ws[[a]] + i2)/(ws[[a]] - i2))^len/
       Product[If[a == b, 1, (ws[[a]] - ws[[b]] + I)/(ws[[a]] - ws[[b]] - I)], {b, Length[ws]}] - 1], {a, Length[ws]}]];
polyRoots[p_] := u /. NSolve[p == 0, u, WorkingPrecision -> 60];
Do[Module[{us, ok, modes, p0, q0, r0, p1, r1, w0, w1, alpha, im},
   {us, ok} = solveChain[m, 60];
   modes = Re[logBethe[us, 60]/(2 Pi)];
   report["L = 60, M = " <> ToString[m] <> ": two-cut solution, all roots with Re u > 0 have mode number 1",
    ok && Min[Re[us]] > 0 && Max[Abs[modes - 1]] < 10^-20 && Max[Abs[Im[logBethe[us, 60]]]] < 10^-20];
   {p0, q0, r0} = wronskianP[us, 60, 0]; {p1, q0, r1} = wronskianP[us, 60, 1];
   w0 = polyRoots[p0]; w1 = polyRoots[p1];
   report["  P(u+I/2) Q(u-I/2) - P(u-I/2) Q(u+I/2) = u^L has a solution with P(u0) = 0 for u0 = 0 and 1",
    r0 < 10^-20 && r1 < 10^-20 && Length[w0] == 61 - m];
   alpha = Coefficient[p1 - p0, u, m]/Coefficient[q0, u, m];
   report["  the two solutions differ by a multiple of Q(u)", Max[Abs[CoefficientList[p1 - p0 - alpha q0, u]]] < 10^-15 Abs[alpha]];
   report["  the L-M+1 roots of P (u0 = 1) satisfy the Bethe equations and give the same energy",
    dualBethe[w1, 60] < 10^-10 && Abs[energy[w1] - energy[half2[us]]] < 10^-15, "E = " <> ToString[NumberForm[Re[N[energy[half2[us]], 12]], 10], OutputForm]];
   im = Select[w0, Abs[Re[#]] < 10^-15 &];
   report["  u0 = 0: u = +-I/2 are exact roots of P; the imaginary roots form a condensate near half integers",
    Abs[p0 /. u -> i2] < 10^-20 && Abs[p0 /. u -> -i2] < 10^-20 && Count[im, _?(Abs[2 Im[#] - Round[2 Im[#]]] < 1/10 &)] >= 5,
    ToString[Length[im]] <> " imaginary roots, positive ones: " <>
     StringRiffle[ToString[NumberForm[#, {6, 4}], OutputForm] & /@ Sort[Select[N[Im[im]], # > 0.01 &]], ", "]]], {m, {22, 16}}];
Module[{us, ok, p0, q0, r0}, {us, ok} = solveChain[16, 61]; {p0, q0, r0} = wronskianP[us, 61, 0];
  report["odd length (L = 61, M = 16), u0 = 0: P is even, so that u = 0 is a double root",
   ok && r0 < 10^-20 && Max[Abs[CoefficientList[p0 - (p0 /. u -> -u), u]]] < 10^-15 && Abs[Coefficient[p0, u, 2]] > 10^-30]];

Print["\nSummary: ", passed, " passed, ", failed, " failed   (", Round[AbsoluteTime[] - start], " s)"];
End[];
If[Global`runAsScript, Exit[If[Check10053261`failed > 0, 1, 0]]];
