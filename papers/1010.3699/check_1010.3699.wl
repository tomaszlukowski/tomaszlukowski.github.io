(* ::Package:: *)
(* SPDX-License-Identifier: MIT -- Copyright (c) 2026 Tomasz Lukowski *)

(* =====================================================================
   Checks for arXiv:1010.3699
   V. V. Bazhanov, R. Frassek, T. Lukowski, C. Meneghelli, M. Staudacher,
   "Baxter Q-Operators and Representations of Yangians"

   Command line:  wolframscript -file check_1010.3699.wl
                  wolframscript -file check_1010.3699.wl 4     (longer chains, slower)
   Notebook:      Get["check_1010.3699.wl"]
                  maxLength = 2; Get["check_1010.3699.wl"]

   maxLength (2, 3 or 4, default 3) is the largest length of the gl(3) chain for operator
   identities. The twist enters through x_a = Exp[I Phi_a/2], with Product x_a = 1.
   ===================================================================== *)

Global`runAsScript = Length[$ScriptCommandLine] > 0 &&
  StringEndsQ[First[$ScriptCommandLine], "check_1010.3699.wl"];
If[Global`runAsScript && Length[$ScriptCommandLine] > 1,
  Global`maxLength = If[StringMatchQ[$ScriptCommandLine[[2]], DigitCharacter ..],
    ToExpression[$ScriptCommandLine[[2]]], $Failed]];
If[! ValueQ[Global`maxLength], Global`maxLength = 3];

Begin["Check10103699`"];

lmax = Global`maxLength;
If[! MemberQ[{2, 3, 4}, lmax], Print["The largest length must be 2, 3 or 4."];
  If[Global`runAsScript, Exit[2], Abort[]]];
start = AbsoluteTime[];
passed = 0; failed = 0;
section[t_] := Print["\n", t];
report[name_, ok_, detail_: ""] := (
  If[TrueQ[ok], passed++, failed++];
  Print[If[TrueQ[ok], "  PASS  ", "  FAIL  "], name];
  If[detail =!= "", Print["          ", detail]]);
zeroQ[m_] := AllTrue[Flatten[{m}], Together[#] === 0 &];
Print["arXiv:1010.3699  -  checks"];

(* ---------- oscillator operators ----------
   For k oscillators an operator is a sum of terms v_n -> p(n) v_(n+s), stored as <|s -> p|>,
   where n = (m[1],...,m[k]) and s are lists of length nosc. *)
nosc = 1;
clean[op_] := DeleteCases[Expand /@ op, 0];
plus[ops__] := clean[Merge[{ops}, Total]];
scale[c_, op_] := clean[(c #) & /@ op];
shiftBy[p_, s_] := If[FreeQ[p, m], p, p /. m[k_] :> m[k] + s[[k]]];
times[a_, b_] := clean[Merge[Flatten[Table[
     <|sa + sb -> b[sb] shiftBy[a[sa], sb]|>, {sa, Keys[a]}, {sb, Keys[b]}]], Total]];
times[a_, b_, c__] := times[times[a, b], c];
number[c_] := clean[<|ConstantArray[0, nosc] -> c|>];
zeroOp = <||>;
up[k_] := <|UnitVector[nosc, k] -> 1|>;             (* a^+ *)
down[k_] := <|-UnitVector[nosc, k] -> m[k]|>;       (* a   *)
sameOp[a_, b_] := plus[a, scale[-1, b]] === <||>;
comm[a_, b_] := plus[times[a, b], scale[-1, times[b, a]]];
sum[list_] := If[list === {}, zeroOp, plus @@ list];
dot[a_, b_] := Table[sum[Table[If[a[[i, k]] === <||> || b[[k, j]] === <||>, Nothing, times[a[[i, k]], b[[k, j]]]],
      {k, Length[b]}]], {i, Length[a]}, {j, Length[b[[1]]]}];
dot[a_, b_, c__] := dot[dot[a, b], c];
sameMat[a_, b_] := And @@ MapThread[sameOp, {Flatten[a, 1], Flatten[b, 1]}];
unit[n_] := Table[If[i == j, number[1], zeroOp], {i, n}, {j, n}];
matPlus[ms__] := MapThread[plus, {ms}, 2];
(* Exp[X] B Exp[-X]: the series of commutators must terminate *)
conjugate[x_, b_] := Module[{term = b, total = b, k = 0},
   While[term =!= <||> && k < 30, k++; term = scale[1/k, comm[x, term]]; total = plus[total, term]];
   If[term === <||>, total, $Failed]];
conjugateMat[x_, mat_] := Map[conjugate[x, #] &, mat, {2}];
inverseUnipotent[u_] := Module[{n = Length[u], minus, term, total},
   minus = matPlus[unit[n], Map[scale[-1, #] &, u, {2}]]; total = term = unit[n];
   Do[term = dot[term, minus]; total = matPlus[total, term], {n}]; total];

(* ---------- highest weight representation of gl(p) (Eq. for L^+ in Appendix B) ----------
   Entry [[a,b]] is the operator J_ba. The oscillators a^+_bc, a_cb (b < c) have numbers pos[b,c]. *)
pairs[p_] := Flatten[Table[{b, c}, {b, p}, {c, b + 1, p}], 1];
verma[p_, weights_, offset_: 0] := Module[{pos, u1, d},
   pos[b_, c_] := offset + First[FirstPosition[pairs[p], {b, c}]];
   u1 = Table[Which[a == b, number[1], a < b, scale[-1, up[pos[a, b]]], True, zeroOp], {a, p}, {b, p}];
   d = Table[Which[a == b, number[weights[[a]] - a + 1],
       a > b, sum[Prepend[Table[times[up[pos[a, c]], down[pos[b, c]]], {c, a + 1, p}], scale[-1, down[pos[b, a]]]]],
       True, zeroOp], {a, p}, {b, p}];
   dot[inverseUnipotent[u1], d, u1]];
(* ---------- the canonical L-operator L_I(z) ----------
   gen[[a,b]] = J_ba acts in a representation of gl(p); oscillator (a, c) with a in I and c not in I. *)
canon[n_, set_, z_, gen_, offset_: 0] := Module[{rest = Complement[Range[n], set], p = Length[set], num, at},
   at[a_] := First[FirstPosition[set, a]];
   num[a_, c_] := offset + (at[a] - 1) Length[rest] + First[FirstPosition[rest, c]];
   Table[Which[
      MemberQ[set, a] && MemberQ[set, b], sum[Join[{number[If[a == b, z - (n - p)/2, 0]], gen[[at[a], at[b]]]},
         Table[scale[-1, times[up[num[a, c]], down[num[b, c]]]], {c, rest}]]],
      MemberQ[set, a], up[num[a, b]],
      MemberQ[set, b], scale[-1, down[num[b, a]]],
      True, number[Boole[a == b]]], {a, n}, {b, n}]];
trivial[p_] := ConstantArray[zeroOp, {p, p}];
vermaCount[p_] := p (p - 1)/2;
weightList[p_, s_] := Table[s[k], {k, p}];

(* ===================================================================== *)
section["1. First-order L-operators (Section 2)"];
glRelations[j_] := With[{p = Length[j]}, And @@ Flatten[Table[      (* j[[b,a]] = J_ab *)
      sameOp[comm[j[[b, a]], j[[d, c]]], plus[If[c == b, j[[d, a]], zeroOp], If[a == d, scale[-1, j[[b, c]]], zeroOp]]],
      {a, p}, {b, p}, {c, p}, {d, p}]]];
apply0[op_] := clean[(# /. m[_] -> 0) & /@ op];             (* action on the vacuum *)
highest[j_, w_] := With[{p = Length[j]}, And @@ Flatten[Table[Which[a < b, apply0[j[[b, a]]] === <||>,
       a == b, sameOp[apply0[j[[a, a]]], number[w[[a]]]], True, True], {a, p}, {b, p}]]];
report["highest weight representations of gl(2), gl(3), gl(4) for any weights: relations and highest weight vector",
  And @@ Table[Block[{nosc = vermaCount[p]}, With[{j = verma[p, weightList[p, lam]]},
      glRelations[j] && highest[j, weightList[p, lam]]]], {p, 2, 4}]];
(* R(x-y) (L(x) x 1)(1 x L(y)) = (1 x L(y))(L(x) x 1) R(x-y), R(z) = z + P *)
yangBaxter[l_] := Module[{lx = l[xx], ly = l[yy], n},
   n = Length[lx];
   And @@ Flatten[Table[sameOp[
       plus[scale[xx - yy, times[lx[[a, c]], ly[[b, d]]]], times[lx[[b, c]], ly[[a, d]]]],
       plus[scale[xx - yy, times[ly[[b, d]], lx[[a, c]]]], times[ly[[b, c]], lx[[a, d]]]]], {a, n}, {b, n}, {c, n}, {d, n}]]];
generic[n_, p_] := generic[n, p, Range[p]];
generic[n_, p_, set_] := Function[z, canon[n, set, z, verma[p, weightList[p, lam], p (n - p)]]];
Do[report["Yang-Baxter equation for the canonical L-operators of gl(" <> ToString[n] <> "), p = 1 ... " <> ToString[n],
   And @@ Table[Block[{nosc = p (n - p) + vermaCount[p]}, yangBaxter[generic[n, p]]], {p, n}]], {n, 2, 4}];
report["Yang-Baxter equation for every index set I of gl(3)",
  And @@ Table[Block[{nosc = Length[s] (3 - Length[s]) + vermaCount[Length[s]]}, yangBaxter[generic[3, Length[s], s]]],
    {s, Subsets[Range[3], {1, 3}]}]];
report["commutation relations of the blocks A, B, C, D, for gl(4) and p = 1, 2, 3", And @@ Table[
    Block[{nosc = p (4 - p) + vermaCount[p]}, Module[{l = generic[4, p][0], dl = KroneckerDelta, u = Range[p], v = Range[p + 1, 4]},
      And @@ Flatten[{
         Table[sameOp[comm[l[[a, b]], l[[g, e]]], plus[scale[dl[a, e], l[[g, b]]], scale[-dl[g, b], l[[a, e]]]]], {a, u}, {b, u}, {g, u}, {e, u}],
         Table[sameOp[comm[l[[a, b]], l[[g, d]]], scale[-dl[b, g], l[[a, d]]]], {a, u}, {b, u}, {g, u}, {d, v}],
         Table[sameOp[comm[l[[a, b]], l[[d, g]]], scale[dl[a, g], l[[d, b]]]], {a, u}, {b, u}, {g, u}, {d, v}],
         Table[sameOp[comm[l[[a, d]], l[[e, b]]], scale[dl[a, b], l[[e, d]]]], {a, u}, {b, u}, {d, v}, {e, v}]}]]], {p, 3}]];
report["Yangian relations for the coefficients L^(r), tested on a product of two L-operators of gl(2)",
  Block[{nosc = 2}, Module[{prod, co, l},
    prod = dot[canon[2, {1}, zz, trivial[1], 0], canon[2, {1}, zz + 3/7, trivial[1], 1]];
    co = Table[Map[clean[Coefficient[#, zz, 2 - r] & /@ #] &, prod, {2}], {r, 0, 2}];
    l[r_, i_, j_] := If[r > 2, zeroOp, co[[r + 1, i, j]]];
    And @@ Flatten[Table[sameOp[comm[l[r, i, j], l[s, k, t]], sum[Flatten[Table[{times[l[r + s - a, k, j], l[a - 1, i, t]],
            scale[-1, times[l[a - 1, k, j], l[r + s - a, i, t]]]}, {a, Min[r, s]}]]]],
       {r, 0, 3}, {s, 0, 3}, {i, 2}, {j, 2}, {k, 2}, {t, 2}]]]]];

(* ===================================================================== *)
section["2. Fusion and factorization (Section 3, Appendices A and B)"];
fusion[n_, p1_, p2_] := Block[{nosc = p1 (n - p1) + p2 (n - p2) + vermaCount[p1] + vermaCount[p2]},
   Module[{is = Range[p1], js = Range[p1 + 1, p1 + p2], ks = Range[p1 + p2 + 1, n], n1, n2, gen1, gen2, li, lj, x1, x2, g, jj, fused, conj, off,
      up1, dn1, up2, dn2, ok},
     off = p1 (n - p1);
     n1[a_, c_] := (a - 1) (n - p1) + (c - p1);                                  (* a in I, c not in I *)
     n2[a_, c_] := off + (a - p1 - 1) (n - p2) + If[c <= p1, c, c - p2];         (* a in J, c not in J *)
     up1[a_, c_] := up[n1[a, c]]; dn1[c_, a_] := down[n1[a, c]];
     up2[a_, c_] := up[n2[a, c]]; dn2[c_, a_] := down[n2[a, c]];
     off = p1 (n - p1); gen1 = verma[p1, weightList[p1, lam], off + p2 (n - p2)];
     gen2 = verma[p2, weightList[p2, mu], off + p2 (n - p2) + vermaCount[p1]];
     li = canon[n, is, z + la + p2/2, gen1, 0]; lj = canon[n, js, z - p1/2, gen2, off];
     x1 = sum[Flatten[Table[times[up1[c, d], up2[d, c]], {c, is}, {d, js}]]];
     x2 = sum[Flatten[Table[times[up1[c, d], up2[d, e], dn1[e, c]], {c, is}, {d, js}, {e, ks}]]];
     conj[b_] := conjugate[x1, conjugate[x2, b]];
     g = Table[Which[a == b, number[1], a <= p1 && MemberQ[js, b], scale[-1, dn2[a, b]], True, zeroOp], {a, n}, {b, n}];
     (* entry [[a,b]] = J_ba; the last two lines of the paper's formula hold for J without the bar *)
     jj = Table[Which[
        a <= p1 && b <= p1, sum[Join[{gen1[[a, b]], number[If[a == b, la, 0]]}, Table[scale[-1, times[up1[a, d], dn1[d, b]]], {d, js}]]],
        a > p1 && b > p1, sum[Prepend[Table[times[up1[c, b], dn1[a, c]], {c, is}], gen2[[a - p1, b - p1]]]] ,
        a > p1, scale[-1, dn1[a, b]],
        True, sum[Join[Flatten[Table[times[up1[c, b], up1[a, d], dn1[d, c]], {c, is}, {d, js}]], {scale[-la, up1[a, b]]},
           Table[times[gen2[[d - p1, b - p1]], up1[a, d]], {d, js}], Table[scale[-1, times[up1[c, b], gen1[[a, c]]]], {c, is}]]]],
       {a, p1 + p2}, {b, p1 + p2}];
     fused = Table[Which[
        a <= p1 + p2 && b <= p1 + p2, sum[Join[{number[If[a == b, z - Length[ks]/2, 0]], jj[[a, b]]},
           Table[scale[-1, times[If[a <= p1, up1[a, e], up2[a, e]], If[b <= p1, dn1[e, b], dn2[e, b]]]], {e, ks}]]],
        a <= p1 + p2, If[a <= p1, up1[a, b], up2[a, b]],
        b <= p1 + p2, scale[-1, If[b <= p1, dn1[a, b], dn2[a, b]]],
        True, number[Boole[a == b]]], {a, n}, {b, n}];
     {sameMat[dot[li, lj], Map[conj, dot[fused, g], {2}]],
      glRelations[jj] && highest[jj, Join[weightList[p1, lam] + la, weightList[p2, mu]]],
      And @@ Flatten[Table[comm[f, h] === <||>, {f, Flatten[fused, 1]}, {h, Flatten[g, 1]}]],
      And @@ Flatten[{
         Table[sameOp[conjugate[x1, dn1[d, b]], plus[dn1[d, b], scale[-1, up2[d, b]]]] &&
           sameOp[conjugate[x1, dn2[b, d]], plus[dn2[b, d], scale[-1, up1[b, d]]]] &&
           sameOp[conjugate[x2, dn1[d, b]], sum[Prepend[Table[scale[-1, times[up2[d, e], dn1[e, b]]], {e, ks}], dn1[d, b]]]], {d, js}, {b, is}],
         Table[sameOp[conjugate[x2, dn2[e, d]], sum[Prepend[Table[scale[-1, times[up1[c, d], dn1[e, c]]], {c, is}], dn2[e, d]]]], {d, js}, {e, ks}],
         Table[sameOp[conjugate[x2, up1[b, e]], sum[Prepend[Table[times[up1[b, c], up2[c, e]], {c, js}], up1[b, e]]]], {b, is}, {e, ks}]}],
      (* twists: D_I D_J is Exp[I charge], with charge linear in the number operators; it commutes with S *)
      Module[{charge}, charge = sum[Join[
           Flatten[Table[scale[-(ph[a] - ph[c]), times[up1[a, c], dn1[c, a]]], {a, is}, {c, Complement[Range[n], is]}]],
           Flatten[Table[scale[-(ph[a] - ph[c]), times[up2[a, c], dn2[c, a]]], {a, js}, {c, Complement[Range[n], js]}]],
           Table[scale[ph[a], gen1[[a, a]]], {a, is}], Table[scale[ph[a], gen2[[a - p1, a - p1]]], {a, js}]]];
        comm[charge, x1] === <||> && comm[charge, x2] === <||> &&
         (* D_I D_J = D_(I u J) D_G: the remainder must act on G only *)
         With[{rest = plus[charge, scale[-1, sum[Join[Table[scale[ph[a], jj[[a, a]]], {a, p1 + p2}],
                Flatten[Table[scale[-(ph[a] - ph[e]), times[If[a <= p1, up1[a, e], up2[a, e]], If[a <= p1, dn1[e, a], dn2[e, a]]]],
                  {a, p1 + p2}, {e, ks}]]]]], number[la Sum[ph[a], {a, is}]]]},
          sameOp[rest, sum[Flatten[Table[scale[-(ph[a] - ph[c]), times[up2[a, c], dn2[c, a]]], {a, js}, {c, is}]]]]]]}]];
cases = {{2, 1, 1}, {3, 1, 1}, {3, 1, 2}, {3, 2, 1}, {4, 1, 1}, {4, 1, 2}, {4, 2, 1}, {4, 2, 2}, {4, 1, 3}};
fus = fusion @@@ cases;
report["L_I(z+lambda+p2/2) L_J(z-p1/2) = S (L_(I u J)(z) G) S^-1 for gl(2), gl(3), gl(4), nine choices of p1, p2", And @@ fus[[All, 1]]];
report["the combined generators satisfy the gl(p1+p2) relations, with highest weight (Lambda_1+lambda, Lambda_2)", And @@ fus[[All, 2]]];
report["the entries of G commute with all entries of L_(I u J)", And @@ fus[[All, 3]]];
report["Appendix A: action of S_1 and S_2 on the oscillators", And @@ fus[[All, 4]]];
report["twists: [D_I D_J, S] = 0 and D_I D_J = D_(I u J) D_G", And @@ fus[[All, 5]]];
(* Appendix B: a^+_ab and a_ba belong to L_a *)
appendixB[n_] := Block[{nosc = n (n - 1)}, Module[{num, ua, dn, l, uInv, uMat, dt, dd, mid, prod, low, sa, conjAll, lplus, w, u1, un},
    num[a_, b_] := (a - 1) (n - 1) + If[b < a, b, b - 1];
    ua[a_, b_] := up[num[a, b]]; dn[b_, a_] := down[num[a, b]];
    w = Table[lam[a] + (n - 2 a + 1)/2, {a, n}];
    l[a_] := canon[n, {a}, z + w[[a]], trivial[1], (a - 1) (n - 1)];
    uMat[a_] := dot[inverseUnipotent[Table[Which[b == c, number[1], b < c < a, dn[b, c], True, zeroOp], {b, n}, {c, n}]],
      Table[Which[b == c, number[1], b < a <= c, zeroOp, c < a <= b, scale[-1, ua[b, c]], True, zeroOp], {b, n}, {c, n}],
      Table[Which[b == c, number[1], a <= b < c, scale[-1, ua[b, c]], True, zeroOp], {b, n}, {c, n}]];
    (* the sign of a^+_ab is opposite to the printed one, see the list of misprints *)
    dt[a_, b_] := sum[Join[{ua[a, b], scale[-1, dn[a, b]]}, Table[times[ua[a, c], dn[c, b]], {c, b - 1}],
       Table[times[ua[a, c], dn[c, b]], {c, a + 1, n}]]];
    dd[a_, b_] := sum[Prepend[Table[times[ua[a, c], dn[c, b]], {c, a + 1, n}], scale[-1, dn[a, b]]]];
    mid[a_] := Table[Which[b == c == a, number[z + w[[a]] - (n - 1)/2], b == c, number[1], c == a && b > a, dt[b, a], True, zeroOp], {b, n}, {c, n}];
    low[f_] := Table[Which[b == c, number[z + w[[b]] - (n - 1)/2], b > c, f[b, c], True, zeroOp], {b, n}, {c, n}];
    sa[a_] := sum[Table[times[plus[ua[b, a], sum[Table[times[ua[c, a], dn[b, c]], {c, b + 1, a - 1}]]], ua[a, b]], {b, a - 1}]];
    conjAll[b_] := Fold[If[sa[#2] === <||>, #1, conjugate[sa[#2], #1]] &, b, Range[n]];
    u1 = uMat[1]; un = uMat[n + 1];
    prod = dot @@ Table[l[a], {a, n}];
    lplus = dot[inverseUnipotent[u1], low[dd], u1];
    {And @@ Table[sameMat[dot[uMat[a], l[a]], dot[mid[a], uMat[a + 1]]], {a, n}],
     sameMat[dot[u1, prod], dot[low[dt], un]],
     sameMat[Map[conjAll, un, {2}], dot[inverseUnipotent[u1], un]] && sameMat[Map[conjAll, u1, {2}], u1],
     sameMat[prod, Map[conjAll, dot[lplus, un], {2}]],
     With[{j = lplus /. z -> 0}, glRelations[Map[clean, j, {2}]] && highest[Map[clean, j, {2}], weightList[n, lam]]]}]];
appB = appendixB /@ {2, 3, 4};
report["Appendix B: decomposition of each partonic L-operator L_a, gl(2), gl(3), gl(4)", And @@ appB[[All, 1]]];
report["Appendix B: triangular form of the product L_1 L_2 ... L_n", And @@ appB[[All, 2]]];
report["Appendix B: S_L acts as S U_(n+1) S^-1 = U_1^-1 U_(n+1) and leaves U_1 unchanged", And @@ appB[[All, 3]]];
report["factorization L_1(z+lambda'_1) ... L_n(z+lambda'_n) = S L^+(z|Lambda) G S^-1 for any weights", And @@ appB[[All, 4]]];
report["L^+ contains the highest weight representation with weights Lambda", And @@ appB[[All, 5]]];

(* ===================================================================== *)
section["3. Transfer matrices and Q-operators (Sections 4 and 5), exact"];
(* normalized trace of n^k with weight q^n *)
moment[0] = 1; raw[0] = 1/(1 - q); raw[k_] := raw[k] = Factor[q D[raw[k - 1], q]];
moment[k_] := moment[k] = Factor[raw[k]/raw[0]];
(* the representation F_-: a^+ a = -(k+1) on the state k *)
rawMinus[k_] := rawMinus[k] = Factor[Sum[(-j - 1)^k q^(-j - 1), {j, 0, Infinity}, Assumptions -> Abs[q] > 1]];
report["normalized traces over F_+ and F_- agree, powers 0 ... 5 of the number operator",
  zeroQ[Table[rawMinus[k]/rawMinus[0] - moment[k], {k, 0, 5}]]];
normTrace[p_, qs_] := If[qs === {}, p, Total[(Last[#] Product[moment[First[#][[k]]] /. q -> qs[[k]], {k, Length[qs]}]) & /@
     CoefficientRules[p, Array[m, Length[qs]]]]];
states[n_, len_] := states[n, len] = Tuples[Range[n], len];
traceWords[l_, n_, len_, qs_] := Module[{null = ConstantArray[0, nosc]}, Table[If[Sort[a] =!= Sort[b], 0,
     Expand[normTrace[Lookup[Fold[times, number[1], MapThread[l[[#1, #2]] &, {a, b}]], Key[null], 0], qs]]],
    {a, states[n, len]}, {b, states[n, len]}]];
xs[2] = {3/2, 2/3}; xs[3] = {3/2, 5/4, 8/15}; xs[4] = {3/2, 5/4, 7/3, 8/35};
oscTwists[n_, set_, x_] := Flatten[Table[x[[c]]^2/x[[a]]^2, {a, set}, {c, Complement[Range[n], set]}]];
(* Q_I(z) = (Prod_(a in I) x_a)^(2z) A_I(z) *)
aPoly[n_, set_, len_, x_] := aPoly[n, set, len, x] = If[set === {}, IdentityMatrix[n^len],
    Block[{nosc = Length[set] (n - Length[set])}, traceWords[canon[n, set, zz, trivial[Length[set]]], n, len, oscTwists[n, set, x]]]];
at[a_, v_] := a /. zz -> v;
(* X_I^+ for any weights without the factor Prod x_a^(2 z + 2 lambda_a) *)
vermaTwists[set_, x_] := x[[set[[#[[2]]]]]]^2/x[[set[[#[[1]]]]]]^2 & /@ pairs[Length[set]];
xPlus[n_, set_, len_, x_, w_] := With[{p = Length[set]}, Block[{nosc = p (n - p) + vermaCount[p]},
    Times @@ (1/(1 - vermaTwists[set, x])) traceWords[canon[n, set, zz, verma[p, w, p (n - p)]], n, len,
       Join[oscTwists[n, set, x], vermaTwists[set, x]]]]];
delta[set_, x_] := Times @@ ((x[[#[[1]]]]/x[[#[[2]]]] - x[[#[[2]]]]/x[[#[[1]]]]) & /@ Subsets[set, {2}]);
sizes = Join[Table[{2, len}, {len, 4}], Table[{3, len}, {len, lmax}], {{4, 1}, {4, 2}}];
sets[n_] := Subsets[Range[n]];
all[f_] := And @@ (f[#[[1]], #[[2]], xs[#[[1]]]] & /@ sizes);
eUnit[n_, a_, b_] := Table[Boole[i == a && j == b], {i, n}, {j, n}];
(* e_ab at site L+1 is Exp[I (Phi_a - Phi_b)] e_ab at site 1 *)
hamiltonian[n_, len_, x_] := 2 len IdentityMatrix[n^len] - 2 Table[Sum[With[{r = Mod[l, len] + 1},
       If[ReplacePart[b, {l -> b[[r]], r -> b[[l]]}] === a,
        (* e_ab at site l and e_ba at site l+1; the twist enters when site l+1 is beyond the chain *)
        If[l == len, x[[a[[r]]]]^2/x[[b[[r]]]]^2, 1], 0]], {l, len}], {a, states[n, len]}, {b, states[n, len]}];
commuting[s_] := all[Function[{n, len, x}, len == 1 || With[{h = hamiltonian[n, len, x^s]}, And @@ (zeroQ[h . aPoly[n, #, len, x] - aPoly[n, #, len, x] . h] & /@ sets[n])]]];
report["all Q-operators commute with the Hamiltonian with twist -Phi: gl(2) L=2...4, gl(3) L=2..." <> ToString[lmax] <> ", gl(4) L=2", commuting[-1],
  "with twist +Phi, as printed: " <> ToString[commuting[1]]];
reflection[n_, len_] := Outer[Boole[#1 === Reverse[#2]] &, states[n, len], states[n, len], 1];
report["reflection of the chain maps H(Phi) to H(-Phi), so both have the same energies", all[Function[{n, len, x}, len == 1 ||
     With[{r = reflection[n, len]}, r . hamiltonian[n, len, x] . r === hamiltonian[n, len, 1/x]]]]];
report["[Q_I(z), Q_J(w)] = 0 for all index sets",
  all[Function[{n, len, x}, And @@ (Module[{a = aPoly[n, #[[1]], len, x], b = at[aPoly[n, #[[2]], len, x], ww]}, zeroQ[a . b - b . a]] & /@
       Join[Subsets[sets[n], {2}], {#, #} & /@ sets[n]])]]];
report["Q_I(z) is a monic polynomial of degree m_I times Exp[I z Sum Phi_a]; Q_{1...n} = z^L",
  all[Function[{n, len, x}, aPoly[n, Range[n], len, x] === zz^len IdentityMatrix[n^len] && And @@ Table[
       With[{a = aPoly[n, s, len, x], deg = Count[#, _?(MemberQ[s, #] &)] & /@ states[n, len]},
        And @@ Table[Exponent[a[[i, i]], zz] == deg[[i]] && And @@ Table[Coefficient[a[[i, j]] + 0, zz, deg[[i]]] === Boole[i == j] &&
             (a[[i, j]] === 0 || Exponent[a[[i, j]], zz] <= deg[[i]]), {j, Length[deg]}], {i, Length[deg]}]], {s, DeleteCases[sets[n], {}]}]]]];
report["Delta_I X_I^+(z, Lambda) = Q_a1(z+lambda'_1) ... Q_ap(z+lambda'_p) for any weights and all I (p = n: T^+)",
  And @@ Table[With[{n = c[[1]], len = c[[2]]}, With[{x = xs[n]}, And @@ Table[With[{p = Length[s], w = weightList[Length[s], lam]},
        zeroQ[delta[s, x] xPlus[n, s, len, x, w] - Times @@ Table[x[[s[[k]]]]^(p - 2 k + 1), {k, p}] *
           Dot @@ Table[at[aPoly[n, {s[[k]]}, len, x], zz + w[[k]] + (p - 2 k + 1)/2], {k, p}]]], {s, DeleteCases[sets[n], {}]}]]],
    {c, {{2, 1}, {2, 2}, {2, 3}, {3, 1}, {3, 2}, {4, 1}}}]];
(* fusion of two X^+: Lambda = (Lambda_1 + lambda, Lambda_2) *)
report["Delta_I X_I^+(z+lambda+p2/2) Delta_J X_J^+(z-p1/2) = Delta_(I u J) X_(I u J)^+(z), I and J disjoint, gl(3), L = 1, 2",
  And @@ Flatten[Table[With[{x = xs[3], p1 = Length[c[[1]]], p2 = Length[c[[2]]]}, Module[{w1 = weightList[p1, lam], w2 = weightList[p2, mu], lhs, rhs},
       lhs = delta[c[[1]], x] delta[c[[2]], x] at[xPlus[3, c[[1]], len, x, w1], zz + la + p2/2] . at[xPlus[3, c[[2]], len, x, w2], zz - p1/2];
       rhs = delta[Join @@ c, x] xPlus[3, Join @@ c, len, x, Join[w1 + la, w2]];
       (* powers of x_a from the shifted arguments z *)
       zeroQ[(Times @@ x[[c[[1]]]])^p2 (Times @@ x[[c[[2]]]])^-p1 lhs - rhs]]],
     {len, 2}, {c, {{{1}, {2}}, {{1}, {3}}, {{2}, {3}}, {{1}, {2, 3}}, {{1, 2}, {3}}, {{2}, {1, 3}}}}]]];
(* finite-dimensional representations of gl(p), generated from the highest weight vector in a product of fundamental ones *)
rep[w_] := rep[w] = Module[{p = Length[w], boxes, len, v0, gens, basis, queue, v, new, cols, mats},
    len = Total[w]; If[len == 0, Return[Table[{{0}}, {p}, {p}]]];
    cols = Table[Count[w, _?(# >= k &)], {k, Max[w]}];
    v0 = Fold[Flatten[KroneckerProduct[{#1}, {#2}]] &, {1}, Table[Flatten[Table[If[DuplicateFreeQ[t] && Max[t] <= c, Signature[t], 0],
          {t, Tuples[Range[p], c]}]], {c, cols}]];
    gens = Table[Sum[KroneckerProduct[IdentityMatrix[p^(k - 1)], eUnit[p, a, b], IdentityMatrix[p^(len - k)]], {k, len}], {a, p}, {b, p}];
    basis = {v0}; queue = {v0};
    While[queue =!= {}, v = First[queue]; queue = Rest[queue];
      Do[new = gens[[a + 1, a]] . v; If[MatrixRank[Append[basis, new]] > Length[basis], AppendTo[basis, new]; AppendTo[queue, new]], {a, p - 1}]];
    mats = Table[Transpose[LinearSolve[Transpose[basis], gens[[a, b]] . #] & /@ basis], {a, p}, {b, p}];
    mats];
(* operators with values in d x d matrices *)
timesM[a_, b_] := DeleteCases[Expand /@ Merge[Flatten[Table[<|sa + sb -> shiftBy[a[sa], sb] . b[sb]|>, {sa, Keys[a]}, {sb, Keys[b]}]], Total],
   _?(Union[Flatten[#]] === {0} &)];
xFinite[n_, set_, len_, x_, w_] := Module[{p = Length[set], g = rep[w], d, l, tw, qs},
   d = Length[g[[1, 1]]]; tw = Times @@ Table[x[[set[[a]]]]^(2 Diagonal[g[[a, a]]]), {a, p}]; qs = oscTwists[n, set, x];
   Block[{nosc = p (n - p)}, With[{null = ConstantArray[0, p (n - p)]},
     l = Map[(# IdentityMatrix[d]) & /@ # &, canon[n, set, zz, trivial[p]], {2}];
     Do[l[[set[[a]], set[[b]]]] = Merge[{l[[set[[a]], set[[b]]]], <|null -> g[[b, a]]|>}, Total], {a, p}, {b, p}];
     Table[If[Sort[a] =!= Sort[b], 0, With[{op = Lookup[Fold[timesM, <|null -> IdentityMatrix[d]|>, MapThread[l[[#1, #2]] &, {a, b}]], Key[null], 0]},
         If[op === 0, 0, Expand[normTrace[Expand[tw . Diagonal[op]], qs]]]]], {a, states[n, len]}, {b, states[n, len]}]]]];
detQ[n_, set_, len_, x_, shifts_] := With[{p = Length[set]}, Sum[Signature[s] *
     Times @@ Table[x[[set[[i]]]]^(2 shifts[[s[[i]]]]), {i, p}] *
     Dot @@ Table[at[aPoly[n, {set[[i]]}, len, x], zz + shifts[[s[[i]]]]], {i, p}], {s, Permutations[Range[p]]}]];
primed[w_] := With[{p = Length[w]}, Table[w[[j]] + (p - 2 j + 1)/2, {j, p}]];
report["Delta_I Q_I(z) = det Q_ai(z-j+(p+1)/2) for all I",
  all[Function[{n, len, x}, And @@ (zeroQ[delta[#, x] aPoly[n, #, len, x] - detQ[n, #, len, x, primed[0 #]]] & /@ DeleteCases[sets[n], {}])]]];
finite = Join[Table[{2, 3, {1, 2}, w}, {w, {{0, 0}, {1, 0}, {2, 0}, {2, 1}, {3, 0}}}],
   Table[{3, 2, {1, 2, 3}, w}, {w, {{1, 0, 0}, {1, 1, 0}, {2, 0, 0}, {2, 1, 0}, {1, 1, 1}}}],
   Flatten[Table[{3, 2, s, w}, {s, {{1, 2}, {1, 3}, {2, 3}}}, {w, {{1, 0}, {2, 0}, {2, 1}}}], 1], {{4, 1, {1, 2, 3}, {2, 1, 0}}, {4, 1, {2, 4}, {2, 0}}}];
report["Delta_I X_I(z, Lambda) = det Q_ai(z+lambda'_j) with X_I a trace over finite-dimensional representations",
  And @@ (Function[{n, len, s, w}, With[{x = xs[n]}, zeroQ[delta[s, x] xFinite[n, s, len, x, w] - detQ[n, s, len, x, primed[w]]]]] @@@ finite),
  "dimensions of the gl(3) representations: " <> StringRiffle[Length[rep[#][[1, 1]]] & /@ {{1, 0, 0}, {1, 1, 0}, {2, 0, 0}, {2, 1, 0}}, ", "]];
report["X_I(z, Lambda) is the alternating sum of X_I^+ over the Weyl group (gl(2) and gl(3), L = 2)",
  And @@ Table[Module[{n = Length[w], x, rho}, x = xs[n]; rho = Table[(n - 2 j + 1)/2, {j, n}];
     zeroQ[xFinite[n, Range[n], 2, x, w] - Sum[With[{v = (w + rho)[[s]] - rho}, Signature[s] Times @@ (x^(2 v)) *
           xPlus[n, Range[n], 2, x, v]], {s, Permutations[Range[n]]}]]], {w, {{1, 0}, {3, 1}, {1, 0, 0}, {2, 1, 0}}}]];
hirota[sign_][n_, len_, x_] := And @@ Flatten[Table[If[Intersection[s, ab] =!= {}, True,
     With[{a = ab[[1]], b = ab[[2]]}, With[{r = x[[b]]/x[[a]], q = aPoly[n, Union[#], len, x] &},
       zeroQ[sign (1/r - r) q[Join[s, ab]] . q[s] - r at[q[Append[s, a]], zz - 1/2] . at[q[Append[s, b]], zz + 1/2] +
         1/r at[q[Append[s, b]], zz - 1/2] . at[q[Append[s, a]], zz + 1/2]]]]], {s, sets[n]}, {ab, Subsets[Range[n], {2}]}]];
report["Delta_ab Q_(I u a u b)(z) Q_I(z) = Q_(I u a)(z+1/2) Q_(I u b)(z-1/2) - Q_(I u b)(z+1/2) Q_(I u a)(z-1/2)", all[hirota[-1]],
  "with the sign printed in the paper: " <> ToString[all[hirota[1]]]];
report["the trace over G gives the identity", And @@ Table[Block[{nosc = 1},
     traceWords[{{number[1], scale[-1, down[1]]}, {zeroOp, number[1]}}, 2, len, {9/4}] === IdentityMatrix[2^len]], {len, 3}]];

(* ===================================================================== *)
section["4. Bethe equations and energies (Section 6 and Appendix D), real twists"];
prec = 60; angles[2] = {7/10, -7/10}; angles[3] = {7/10, -1/5, -1/2}; angles[4] = {7/10, -1/5, 3/10, -4/5};
xn[n_] := xn[n] = Exp[I N[angles[n], prec]/2];
spectrum[n_, len_] := spectrum[n, len] = Module[{x = xn[n], st = states[n, len], h, blocks, mix},
    h = hamiltonian[n, len, 1/x];
    mix = Sum[at[aPoly[n, {a}, len, x], N[(3 a + 1)/7, prec]]/a, {a, n}];
    blocks = Values[PositionIndex[Sort /@ st]];
    Flatten[Table[Module[{vecs, inv, diag}, vecs = Transpose[Eigenvectors[mix[[b, b]]]]; inv = Inverse[vecs];
       diag = Function[a, Module[{r = inv . a[[b, b]] . vecs}, worstOff = Max[worstOff, Max[Abs[Flatten[{(r - DiagonalMatrix[Diagonal[r]]) /. zz -> N[1/3, prec]}]]]];
          Expand[Diagonal[r]]]];
       Transpose[{diag[h], Transpose[Table[diag[aPoly[n, s, len, x]], {s, sets[n]}]]}]], {b, blocks}], 1]];
worstOff = 0;
chains = {{2, 5}, {3, 3}, {3, 4}, {4, 3}};
data = Association[(# -> spectrum @@ #) & /@ chains];
qOf[n_, state_, s_] := state[[2, First[FirstPosition[sets[n], Union[s]]]]];
rootsOf[p_] := If[FreeQ[p, zz], {}, zz /. NSolve[Chop[p, 10^-40] == 0, zz, WorkingPrecision -> prec - 15]];
report["the Q-operators and the Hamiltonian have common eigenvectors: gl(2) L=5, gl(3) L=3, 4, gl(4) L=3", worstOff < 10^-25,
  "number of eigenstates: " <> StringRiffle[ToString /@ Values[Length /@ data], ", "]];
rootTable = Association[KeyValueMap[Function[{k, v}, k -> Table[Association[Table[s -> rootsOf[qOf[k[[1]], st, s]], {s, Rest[sets[k[[1]]]]}]], {st, v}]], data]];
(* Bethe equations for a path {a1, ..., an} on the Hasse diagram *)
residual[n_, len_, roots_, path_] := Max[0, Table[Module[{here = roots[Sort[path[[;; i]]]], below, above, ph = angles[n]},
     below = If[i == 1, {}, roots[Sort[path[[;; i - 1]]]]]; above = If[i == n - 1, ConstantArray[0, len], roots[Sort[path[[;; i + 1]]]]];
     Table[Abs[Exp[I (ph[[path[[i + 1]]]] - ph[[path[[i]]]])] - Times @@ ((here[[l]] - below - 1/2)/(here[[l]] - below + 1/2)) *
         Times @@ ((# + 1)/(# - 1) & /@ (here[[l]] - Delete[here, l])) Times @@ ((here[[l]] - above - 1/2)/(here[[l]] - above + 1/2))],
      {l, Length[here]}]], {i, n - 1}]];
Do[report["nested Bethe equations for all " <> ToString[n!] <> " paths, gl(" <> ToString[n] <> ")", And @@ Flatten[Table[
     Max[residual[n, k[[2]], #, path] & /@ rootTable[k]] < 10^-15, {k, Select[chains, First[#] == n &]}, {path, Permutations[Range[n]]}]]], {n, 2, 4}];
report["energies E = 2 Sum 1/(1/4 - z_k^2) from the roots of every Q_I with n-1 indices equal the eigenvalues of H",
  And @@ Flatten[Table[With[{n = k[[1]]}, Table[Abs[Total[2/(1/4 - rootTable[k][[i]][s]^2)] - data[k][[i, 1]]] < 10^-15,
      {i, Length[data[k]]}, {s, Subsets[Range[n], {n - 1}]}]], {k, chains}]]];
(* Appendix D *)
report["Appendix D: the relation between X_(I_k) and X_(I_(k-1)), k = 2 ... 5, for determinants with arbitrary entries", And @@ Table[
    Module[{f, x}, SeedRandom[k]; f = RandomInteger[{-9, 9}, {k, k + 1}];
     x[r_, cols_] := If[r == 0, 1, Det[f[[;; r, cols + 1]]]];
     x[k, Join[{0}, Range[2, k]]]/x[k, Range[k]] == x[k, Range[0, k - 1]]/x[k, Range[k]] x[k - 1, Range[2, k]]/x[k - 1, Range[k - 1]] +
        x[k - 1, Join[{0}, Range[2, k - 1]]]/x[k - 1, Range[k - 1]]], {k, 2, 5}]];
fundamental[n_, len_] := fundamental[n, len] = xFinite[n, Range[n], len, xn[n], UnitVector[n, 1]];
qValue[n_, st_, s_, v_] := If[s === {}, 1, Exp[I v Total[N[angles[n], prec][[s]]]] (qOf[n, st, s] /. zz -> v)];
report["Appendix D: T_box(z)/z^L as a sum of n ratios of Q-functions, for every path", And @@ Flatten[Table[
     With[{n = k[[1]], len = k[[2]], v = N[2/7, prec]}, Module[{t = fundamental[n, len] /. zz -> v, x = xn[n], mix, vals},
       (* T commutes with the Q-operators; compare characteristic data through the trace of T times a Q-operator *)
       vals = Table[v^len Sum[With[{s = Sort[path[[;; n - j]]], r = Sort[path[[;; n - j - 1]]]},
            qValue[n, st, s, v + 1 + j/2]/qValue[n, st, s, v + j/2] qValue[n, st, r, v - 1/2 + j/2]/qValue[n, st, r, v + 1/2 + j/2]], {j, 0, n - 1}],
          {path, Permutations[Range[n]]}, {st, data[k]}];
       mix = at[aPoly[n, {1}, len, x], N[3/5, prec]];
       Table[Abs[Tr[t . mix] - vals[[p]] . (qOf[n, #, {1}] /. zz -> N[3/5, prec] & /@ data[k])] < 10^-20 &&
         Abs[Tr[t . t] - Total[vals[[p]]^2]] < 10^-20, {p, n!}]]], {k, {{2, 5}, {3, 3}, {4, 3}}}]]];
report["H = 2L - 2 d/dz log T_box(z) at z = 0", And @@ Table[With[{n = k[[1]], len = k[[2]]}, Module[{t = fundamental[n, len]},
      Max[Abs[Flatten[hamiltonian[n, len, 1/xn[n]] - 2 len IdentityMatrix[n^len] + 2 Inverse[t /. zz -> 0] . (D[t, zz] /. zz -> 0)]]] < 10^-40]],
    {k, {{2, 5}, {3, 3}, {4, 3}}}]];

Print["\nSummary: ", passed, " passed, ", failed, " failed   (", Round[AbsoluteTime[] - start], " s)"];
End[];
If[Global`runAsScript, Exit[If[Check10103699`failed == 0, 0, 1]]];
