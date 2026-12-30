(* ::Package:: *)
(* SPDX-License-Identifier: MIT -- Copyright (c) 2026 Tomasz Lukowski *)

(* =====================================================================
   Checks for arXiv:1012.6021
   R. Frassek, T. Lukowski, C. Meneghelli, M. Staudacher,
   "Oscillator Construction of su(n|m) Q-Operators"

   Command line:  wolframscript -file check_1012.6021.wl
                  wolframscript -file check_1012.6021.wl 4     (longer chains, slower)
   Notebook:      Get["check_1012.6021.wl"]
                  maxLength = 2; Get["check_1012.6021.wl"]

   maxLength (2, 3 or 4, default 3) is the largest length of the gl(2|1) and gl(1|2) chains for
   operator identities. The twist enters through x_A = Exp[I Phi_A/2].
   ===================================================================== *)

Global`runAsScript = Length[$ScriptCommandLine] > 0 &&
  StringEndsQ[First[$ScriptCommandLine], "check_1012.6021.wl"];
If[Global`runAsScript && Length[$ScriptCommandLine] > 1,
  Global`maxLength = If[StringMatchQ[$ScriptCommandLine[[2]], DigitCharacter ..],
    ToExpression[$ScriptCommandLine[[2]]], $Failed]];
If[! ValueQ[Global`maxLength], Global`maxLength = 3];

Begin["Check10126021`"];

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
Print["arXiv:1012.6021  -  checks"];

(* ---------- superoscillators ----------
   An operator is a sum of terms v_n -> p(n) v_(n+s), stored as <|s -> p|>, with n = (m[1], m[2], ...).
   A fermionic mode has n = 0, 1, so that n^2 = n. The signs between fermionic modes are the factors
   1 - 2 n of all fermionic modes with a smaller number.
   A mode has the label {copy, A, D}: dag[copy, A, D] = xi^+_(A D), low[copy, D, A] = xi_(D A). *)
grade = {0, 0, 1};                                       (* p(A) for A = 1, 2, ... *)
sg[a__] := (-1)^Total[grade[[{a}]]];                     (* (-1)^(A+B+...) *)
sgp[a_, b_] := (-1)^(a b);
nosc = 0; ferm = {}; pos = <||>;
SetAttributes[withModes, HoldRest];
withModes[labels_, body_] := Block[{nosc = Length[labels], pos = AssociationThread[labels, Range[Length[labels]]],
    ferm = Flatten[Position[labels, _?(OddQ[grade[[#[[2]]]] + grade[[#[[3]]]]] &), {1}, Heads -> False]]}, body];
reduce[p_] := If[ferm === {}, Expand[p], Expand[p] /. (m[#]^_ -> m[#] & /@ ferm)];
clean[op_] := DeleteCases[reduce /@ op, 0];
plus[ops__] := clean[Merge[{ops}, Total]];
scale[c_, op_] := clean[(c #) & /@ op];
shiftBy[p_, s_] := If[FreeQ[p, m], p, p /. m[k_] :> m[k] + s[[k]]];
times[a_, b_] := clean[Merge[Flatten[Table[
     <|sa + sb -> b[sb] shiftBy[a[sa], sb]|>, {sa, Keys[a]}, {sb, Keys[b]}]], Total]];
times[a_, b_, c__] := times[times[a, b], c];
number[c_] := clean[<|ConstantArray[0, nosc] -> c|>];
zeroOp = <||>;
string[k_] := Product[If[j < k, 1 - 2 m[j], 1], {j, ferm}];
dag[label__] := With[{k = pos[{label}]}, If[MemberQ[ferm, k],
    clean[<|UnitVector[nosc, k] -> (1 - m[k]) string[k]|>], <|UnitVector[nosc, k] -> 1|>]];
low[copy_, d_, a_] := With[{k = pos[{copy, a, d}]}, clean[<|-UnitVector[nosc, k] -> m[k] If[MemberQ[ferm, k], string[k], 1]|>]];
sameOp[a_, b_] := plus[a, scale[-1, b]] === <||>;
sum[list_] := With[{l = DeleteCases[Flatten[{list}], <||>]}, If[l === {}, zeroOp, plus @@ l]];
superComm[a_, b_, pa_, pb_] := plus[times[a, b], scale[-sgp[pa, pb], times[b, a]]];
dot[a_, b_] := Table[sum[Table[If[a[[i, k]] === <||> || b[[k, j]] === <||>, zeroOp, times[a[[i, k]], b[[k, j]]]],
      {k, Length[b]}]], {i, Length[a]}, {j, Length[b[[1]]]}];
sameMat[a_, b_] := And @@ MapThread[sameOp, {Flatten[a, 1], Flatten[b, 1]}];
conjugate[x_, b_] := Module[{term = b, total = b, k = 0},     (* Exp[X] B Exp[-X], X even; the series must terminate *)
   While[term =!= <||> && k < 30, k++; term = scale[1/k, plus[times[x, term], scale[-1, times[term, x]]]]; total = plus[total, term]];
   If[term === <||>, total, $Failed]];
conjugateMat[x_, mat_] := If[x === <||>, mat, Map[conjugate[x, #] &, mat, {2}]];
kd = KroneckerDelta;
full := Range[Length[grade]];
labels[copy_, set_] := Flatten[Table[{copy, a, d}, {a, set}, {d, Complement[full, set]}], 1];
(* H^I_AB of Eq. (Hdefinition), with the operators of one copy *)
hOp[copy_, set_, a_, b_] := sum[Table[plus[times[dag[copy, a, d], low[copy, d, b]], number[sg[a, d] kd[a, b]/2]], {d, Complement[full, set]}]];
(* the canonical L-operator L_I(z); gen[A, B] = E_AB *)
canon[set_, z_, gen_, copy_] := Table[Which[
    MemberQ[set, a] && MemberQ[set, b], plus[number[z kd[a, b]], scale[-sg[b], plus[gen[a, b], hOp[copy, set, a, b]]]],
    MemberQ[set, a], dag[copy, a, b],
    MemberQ[set, b], scale[-sg[b], low[copy, a, b]],
    True, number[kd[a, b]]], {a, full}, {b, full}];
singlet[a_, b_] := zeroOp;
(* generators of gl(I u J) from those of gl(I) and gl(J), Eq. (inducedrep); modes {copy, A, B} with A in I, B in J *)
induced[e1_, e2_, is_, js_, la_, copy_] := Module[{e},
   Do[e[a, b] = plus[e1[a, b], sum[Table[times[dag[copy, a, c], low[copy, c, b]], {c, js}]]], {a, is}, {b, is}];
   Do[e[a, b] = sum[{scale[sg[b] la, dag[copy, a, b]],
       Table[scale[-sgp[grade[[b]] + grade[[d]], grade[[b]] + grade[[c]]], times[dag[copy, a, d], dag[copy, c, b], low[copy, d, c]]], {c, is}, {d, js}],
       Table[times[dag[copy, a, c], e2[c, b]], {c, js}],
       Table[scale[-sg[b, c], times[e1[a, c], dag[copy, c, b]]], {c, is}]}], {a, is}, {b, js}];
   Do[e[a, b] = low[copy, a, b], {a, js}, {b, is}];
   Do[e[a, b] = sum[{e2[a, b], number[la sg[b] kd[a, b]],
       Table[scale[-sgp[grade[[a]] + grade[[b]], grade[[b]] + grade[[c]]], times[dag[copy, c, b], low[copy, a, c]]], {c, is}]}], {a, js}, {b, js}];
   e];
(* highest weight representation with E_AA = -(-1)^A lambda_A on the vacuum, for an ordered set *)
vermaLabels[copy_, set_] := Flatten[Table[{copy, set[[i]], set[[j]]}, {i, Length[set]}, {j, i + 1, Length[set]}], 1];
verma[set_, w_, copy_] := Module[{e}, If[Length[set] == 0, singlet, If[Length[set] == 1,
     e[a_, b_] := number[-sg[a] w[[1]]]; e,
     induced[verma[set[[;; 1]], w[[;; 1]], copy], verma[set[[2 ;;]], w[[2 ;;]], copy], set[[;; 1]], set[[2 ;;]], 0, copy]]]];
weightList[set_, s_] := s /@ set;

(* ===================================================================== *)
section["1. Graded Yang-Baxter equation (Section 2)"];
glRelations[e_, set_] := And @@ Flatten[Table[sameOp[
     superComm[e[a, b], e[c, d], grade[[a]] + grade[[b]], grade[[c]] + grade[[d]]],
     plus[scale[kd[c, b], e[a, d]], scale[-sgp[grade[[a]] + grade[[b]], grade[[c]] + grade[[d]]] kd[a, d], e[c, b]]]],
    {a, set}, {b, set}, {c, set}, {d, set}]];
apply0[op_] := clean[(# /. m[_] -> 0) & /@ op];
highest[e_, set_, w_] := And @@ Flatten[Table[Which[i > j, apply0[e[set[[i]], set[[j]]]] === <||>,
     i == j, sameOp[apply0[e[set[[i]], set[[i]]]], number[-sg[set[[i]]] w[[i]]]], True, True], {i, Length[set]}, {j, Length[set]}]];
gradings = {{0, 1}, {1, 0}, {0, 0, 1}, {0, 1, 1}, {1, 0, 1}, {0, 0, 1, 1}, {0, 1, 0, 1}};
report["gl(p|q) relations of the highest weight representations, seven gradings with up to four indices",
  And @@ Table[Block[{grade = g}, withModes[vermaLabels[0, full], With[{e = verma[full, weightList[full, lam], 0]},
       glRelations[e, full] && highest[e, full, weightList[full, lam]]]]], {g, gradings}]];
(* (z1-z2) [L_AB(z1), L_CD(z2)} = (-1)^(AB+AC+BC) (L_CB(z2) L_AD(z1) - L_CB(z1) L_AD(z2)) *)
yangian[l_] := Module[{lx = l[xx], ly = l[yy]}, And @@ Flatten[Table[With[{pa = grade[[a]], pb = grade[[b]], pc = grade[[c]], pd = grade[[d]]},
      sameOp[scale[xx - yy, superComm[lx[[a, b]], ly[[c, d]], pa + pb, pc + pd]],
       scale[(-1)^(pa pb + pa pc + pb pc), plus[times[ly[[c, b]], lx[[a, d]]], scale[-1, times[lx[[c, b]], ly[[a, d]]]]]]]],
     {a, full}, {b, full}, {c, full}, {d, full}]]];
yangianAll[g_, sets_] := Block[{grade = g}, And @@ Table[
    withModes[Join[labels[1, s], vermaLabels[0, s]], With[{e = verma[s, weightList[s, lam], 0]}, yangian[canon[s, #, e, 1] &]]], {s, sets}]];
report["canonical L-operators for gl(1|1), gl(2|1), gl(1|2): Yangian relations for every set I and any weights",
  And @@ (yangianAll[#, Subsets[Range[Length[#]], {1, 3}]] & /@ {{0, 1}, {0, 0, 1}, {0, 1, 1}})];
report["canonical L-operators for gl(2|2), sets with one, two, three and four indices",
  yangianAll[{0, 0, 1, 1}, {{1}, {3}, {1, 2}, {1, 3}, {2, 3, 4}, {1, 2, 3, 4}}]];
(* the same as an operator equation on V x C^(n|m) x C^(n|m): entries of L are odd or even, and odd matrix units anticommute with them *)
graded4[l1_, l2_, {a1_, a2_}, {b1_, b2_}, order_] := Module[{p = grade, f, s1, s2},
   (* coefficient of |a1 a2><b1 b2| in L(z1) L(z2) (order 1) or L(z2) L(z1) (order 2), site 1 carries l1, site 2 carries l2 *)
   s1 = (-1)^(p[[a1]] p[[b1]] + p[[b1]]); s2 = (-1)^(p[[a2]] p[[b2]] + p[[b2]]);
   f = {p[[a1]] + p[[b1]], p[[a2]] + p[[b2]]};
   If[order == 1, scale[s1 s2 (-1)^(f[[1]] f[[2]] + f[[2]] p[[b1]]), times[l1[[a1, b1]], l2[[a2, b2]]]],
    scale[s1 s2 (-1)^(f[[1]] f[[2]] + f[[2]] p[[a1]]), times[l2[[a2, b2]], l1[[a1, b1]]]]]];
operatorYBE[l_] := Module[{lx = l[xx], ly = l[yy], r},
   r[{a1_, a2_}, {b1_, b2_}] := (xx - yy) kd[a1, b1] kd[a2, b2] + sgp[grade[[a1]], grade[[a2]]] kd[a1, b2] kd[a2, b1];
   And @@ Flatten[Table[With[{a = {a1, a2}, b = {b1, b2}}, sameOp[
        sum[Table[If[r[a, c] === 0, zeroOp, scale[r[a, c], graded4[lx, ly, c, b, 1]]], {c, DeleteDuplicates[{a, Reverse[a]}]}]],
        sum[Table[If[r[c, b] === 0, zeroOp, scale[r[c, b], graded4[lx, ly, a, c, 2]]], {c, DeleteDuplicates[{b, Reverse[b]}]}]]]],
      {a1, full}, {a2, full}, {b1, full}, {b2, full}]]];
report["the operator form R(z1-z2) L(z1) L(z2) = L(z2) L(z1) R(z1-z2) with R = z + P (graded), gl(1|1), gl(2|1), gl(1|2)",
  And @@ Flatten[Table[Block[{grade = g}, Table[withModes[Join[labels[1, s], vermaLabels[0, s]],
        With[{e = verma[s, weightList[s, lam], 0]}, operatorYBE[canon[s, #, e, 1] &]]], {s, Subsets[full, {1, 3}]}]],
     {g, {{0, 1}, {0, 0, 1}, {0, 1, 1}}}]]];

(* ===================================================================== *)
section["2. Fusion of L-operators (Section 3 and Appendix A)"];
fusion[g_, is_, js_] := Block[{grade = g}, Module[{ks, set = Join[is, js], ls},
    ks = Complement[full, set];
    withModes[Join[labels[1, is], labels[2, js], vermaLabels[3, is], vermaLabels[4, js]],
     Module[{e1, e2, l1, l2, x, gm, et, fused, up, dn},
      e1 = verma[is, weightList[is, lam], 3]; e2 = verma[js, weightList[js, lam], 4];
      l1 = canon[is, z + Total[sg /@ js]/2, e1, 1]; l2 = canon[js, z - la - Total[sg /@ is]/2, e2, 2];
      x = sum[Table[plus[scale[sg[a], times[dag[1, a, b], dag[2, b, a]]],
          sum[Table[times[dag[1, a, b], dag[2, b, c], low[1, c, a]], {c, ks}]]], {a, is}, {b, js}]];
      gm = Table[Which[a == b, number[1], MemberQ[is, a] && MemberQ[js, b], scale[-sg[b], low[2, a, b]], True, zeroOp], {a, full}, {b, full}];
      et = induced[e1, e2, is, js, la, 1];
      up[a_, c_] := dag[If[MemberQ[is, a], 1, 2], a, c]; dn[c_, a_] := low[If[MemberQ[is, a], 1, 2], c, a];
      fused = Table[Which[
         MemberQ[set, a] && MemberQ[set, b], plus[number[z kd[a, b]], scale[-sg[b], sum[{et[a, b],
              Table[plus[times[up[a, d], dn[d, b]], number[sg[a, d] kd[a, b]/2]], {d, ks}]}]]],
         MemberQ[set, a], up[a, b], MemberQ[set, b], scale[-sg[b], dn[a, b]], True, number[kd[a, b]]], {a, full}, {b, full}];
      {sameMat[dot[l1, l2], conjugateMat[x, dot[fused, gm]]], glRelations[et, set],
       And @@ Flatten[Table[superComm[fused[[a, b]], gm[[c, d]], grade[[a]] + grade[[b]], grade[[c]] + grade[[d]]] === <||>,
          {a, full}, {b, full}, {c, full}, {d, full}]]}]]]];
fusionCases = Join[Flatten[Table[{g, c[[1]], c[[2]]}, {g, {{0, 0, 1}, {0, 1, 1}}},
     {c, {{{1}, {2}}, {{1}, {3}}, {{2}, {3}}, {{3}, {1}}, {{1}, {2, 3}}, {{1, 2}, {3}}, {{1, 3}, {2}}}}], 1],
   {{{0, 1}, {1}, {2}}, {{0, 1}, {2}, {1}}, {{0, 0, 1, 1}, {1}, {3}}, {{0, 0, 1, 1}, {1, 3}, {2, 4}}, {{0, 0, 1, 1}, {3, 4}, {1}}}];
fus = fusion @@@ fusionCases;
report["L_I L_J = S L_(I u J)(z) G S^-1 for disjoint sets, " <> ToString[Length[fusionCases]] <> " cases with up to four indices", And @@ fus[[All, 1]]];
report["the generators of gl(I u J) obtained by fusion satisfy the gl(p|q) relations", And @@ fus[[All, 2]]];
report["the entries of G supercommute with those of L_(I u J)", And @@ fus[[All, 3]]];
(* L_(I u J)(z+w1) L_(I u K)(z+w2) with trivial gl representations; rest = indices in no set *)
gens[js_, ks_, w1_, w2_, copy_] := Module[{e, a1 = w1 - Total[sg /@ ks]/2, a2 = w2 + Total[sg /@ js]/2},
   Do[e[a, b] = sum[{Table[times[dag[copy, a, c], low[copy, c, b]], {c, ks}], number[-a1 sg[b] kd[a, b]]}], {a, js}, {b, js}];
   Do[e[a, b] = sum[{Table[scale[-sgp[grade[[b]] + grade[[c]], grade[[b]] + grade[[d]]], times[dag[copy, a, c], dag[copy, d, b], low[copy, c, d]]], {c, ks}, {d, js}],
       scale[(a1 - a2) sg[b], dag[copy, a, b]]}], {a, js}, {b, ks}];
   Do[e[a, b] = low[copy, a, b], {a, ks}, {b, js}];
   (* the sets 1 and 2 are interchanged in the printed formula, see the list of misprints *)
   Do[e[a, b] = sum[{Table[scale[-sgp[grade[[a]] + grade[[b]], grade[[b]] + grade[[c]]], times[dag[copy, c, b], low[copy, a, c]]], {c, js}],
       number[-a2 sg[b] kd[a, b]]}], {a, ks}, {b, ks}];
   e];
intersecting[g_, is_, js_, ks_, all_] := Block[{grade = g}, Module[{jk = Join[js, ks], rs},
    rs = Complement[full, is, jk];
    withModes[Join[labels[1, Sort[Join[is, js]]], labels[2, Sort[Join[is, ks]]]],
     Module[{x0, x1, x2, x3, nil, inv, prod, gInv, form, co, l1, l2, e, up, dn, ok1, ok2},
      prod = dot[canon[Sort[Join[is, js]], z + w1, singlet, 1], canon[Sort[Join[is, ks]], z + w2, singlet, 2]];
      x0 = sum[Table[scale[sg[a], times[dag[1, a, b], dag[2, b, a]]], {a, js}, {b, ks}]];
      (* no further signs in the last two terms, see the list of misprints *)
      x1 = sum[{Table[scale[-sg[c2], times[dag[2, a, c], low[2, c, c2], low[1, c2, a]]], {a, is}, {c, rs}, {c2, ks}],
         Table[scale[-1, times[dag[2, c, c1], dag[1, c1, c2], low[1, c2, c]]], {c, is}, {c1, js}, {c2, ks}],
         Table[scale[-1, times[dag[2, c, c1], dag[1, c1, r], low[1, r, c]]], {c, is}, {c1, js}, {r, rs}]}];
      form = conjugateMat[scale[-1, x1], conjugateMat[scale[-1, x0], prod]];
      If[all && rs =!= {},                                       (* here (1 - I)^2 = 0, so that I^-1 and log I are polynomials *)
       nil = Table[sum[Table[scale[sg[c], times[low[1, r, c], dag[2, c, s]]], {c, is}]], {r, rs}, {s, rs}];
       If[! AllTrue[Flatten[dot[nil, nil]], # === <||> &], Return[{False, False, False}, Module]];
       inv = Table[plus[number[kd[i, j]], nil[[i, j]]], {i, Length[rs]}, {j, Length[rs]}];
       x2 = sum[Table[times[dag[1, c1, c2], dag[2, c2, rs[[i]]], inv[[i, j]], low[1, rs[[j]], c1]], {c1, js}, {c2, ks}, {i, Length[rs]}, {j, Length[rs]}]];
       x3 = sum[Table[scale[-1, times[dag[1, a, rs[[i]]], nil[[i, j]], low[1, rs[[j]], a]]], {a, js}, {i, Length[rs]}, {j, Length[rs]}]];
       form = conjugateMat[scale[-1, x3], conjugateMat[scale[-1, x2], form]]];
      gInv = Table[Which[a == b, number[1], MemberQ[js, a] && MemberQ[ks, b], scale[sg[b], low[2, a, b]], True, zeroOp], {a, full}, {b, full}];
      form = dot[form, gInv];
      co[k_] := Map[clean[Coefficient[#, z, k] & /@ #] &, form, {2}];
      (* identification of the oscillators *)
      up[a_, c_] := Which[MemberQ[is, a] && MemberQ[ks, c], dag[1, a, c], MemberQ[is, a], dag[2, a, c], MemberQ[js, a], dag[1, a, c], True, dag[2, a, c]];
      dn[c_, a_] := Which[MemberQ[is, a] && MemberQ[ks, c], low[1, c, a], MemberQ[is, a], low[2, c, a], MemberQ[js, a], low[1, c, a], True, low[2, c, a]];
      l1 = Table[Which[
         MemberQ[is, a] && MemberQ[is, b], scale[-sg[b], sum[{Table[plus[times[up[a, d], dn[d, b]], number[sg[a, d] kd[a, b]/2]], {d, Join[jk, rs]}],
             hOp[1, full, a, b], Table[plus[times[dag[1, a, d], low[1, d, b]], number[sg[a, d] kd[a, b]/2]], {d, rs}], number[-(w1 + w2) kd[a, b] sg[b]]}]],
         MemberQ[is, a], up[a, b],
         MemberQ[jk, a] && MemberQ[is, b], scale[-sg[b], dn[a, b]],
         MemberQ[jk, a], If[a == b, number[1], zeroOp],
         MemberQ[is, b], scale[-sg[b], low[1, a, b]], True, zeroOp], {a, full}, {b, full}];
      ok1 = sameMat[co[2], Table[If[a == b && MemberQ[is, a], number[1], zeroOp], {a, full}, {b, full}]] && sameMat[co[1], l1];
      e = gens[js, ks, w1, w2, 1];
      l2[a_, b_] := Which[
        MemberQ[rs, a] && MemberQ[rs, b], sum[{number[kd[a, b]], Table[scale[-sg[c], times[low[1, a, c], up[c, b]]], {c, is}]}],
        MemberQ[jk, a] && MemberQ[rs, b], up[a, b],
        MemberQ[rs, a], sum[Table[scale[-sg[b], times[l2[a, c], dn[c, b]]], {c, rs}]],
        True, scale[-sg[b], sum[{e[a, b], Table[plus[times[up[a, c], dn[c, b]], number[sg[a, c] kd[a, b]/2]], {c, rs}]}]]];
      ok2 = If[all, With[{c0 = co[0]}, And @@ Flatten[Table[sameOp[c0[[a, b]], l2[a, b]], {a, Join[jk, rs]}, {b, Join[jk, rs]}]]], True];
      {ok1, ok2, glRelations[e, jk]}]]]];
noRest = Join[Table[{g, {1}, {2}, {3}, True}, {g, {{0, 0, 0}, {0, 0, 1}, {0, 1, 1}, {1, 0, 1}, {1, 0, 0}}}],
   {{{0, 0, 1}, {1}, {2, 3}, {}, True}, {{0, 0, 1, 1}, {1}, {2, 3}, {4}, True}, {{0, 0, 1, 1}, {1, 3}, {2}, {4}, True}}];
nilpotent = {{{0, 0, 0, 1}, {1}, {2}, {3}, True}, {{0, 0, 1, 1}, {1}, {2}, {3}, True}, {{0, 1, 0, 1}, {1}, {2}, {3}, True},
   {{0, 1, 1, 1}, {1}, {2}, {3}, True}, {{1, 0, 1, 0}, {1}, {2}, {3}, True}};
other = {{{0, 0, 0, 0}, {1}, {2}, {3}, False}, {{0, 1, 1, 0}, {1}, {2}, {3}, False}};
int1 = intersecting @@@ noRest; int2 = intersecting @@@ nilpotent; int3 = intersecting @@@ other;
report["L_(I u J) L_(I u K) = S (z^2 L0 + z L1 + L2) G S^-1: canonical form of L0 and L1, 15 cases", And @@ Join[int1, int2, int3][[All, 1]]];
report["blocks of L2 with gl(J u K) generators, no further indices", And @@ int1[[All, 2]]];
report["blocks of L2 with one further index of the opposite grading, including S_2 and S_3", And @@ int2[[All, 2]]];
report["the generators E of gl(J u K) satisfy the gl(p|q) relations", And @@ Join[int1, int2, int3][[All, 3]]];
two[g_] := Block[{grade = g}, withModes[{{1, 1, 2}}, Module[{e = gens[{1}, {2}, w1, w2, 1], n = times[dag[1, 1, 2], low[1, 2, 1]], s = sg[1], d = gens[{1, 2}, {}, w1, w2, 1]},
     {sameOp[e[1, 1], plus[n, number[If[g[[1]] == g[[2]], 1/2, -1/2] - s w1]]] && sameOp[e[2, 1], low[1, 2, 1]] &&
       sameOp[e[2, 2], plus[scale[-1, n], number[If[g[[1]] == g[[2]], -1/2 - s w2, 1/2 + s w2]]]],
      If[g[[1]] == g[[2]], sameOp[e[1, 2], times[dag[1, 1, 2], plus[number[s (w1 - w2) - 1], scale[-1, n]]]], sameOp[e[1, 2], scale[-s (w1 - w2), dag[1, 1, 2]]]],
      If[g[[1]] == g[[2]], True, sameOp[e[1, 2], scale[s (w1 - w2), dag[1, 1, 2]]]],
      sameOp[d[1, 1], number[-s w1]] && sameOp[d[2, 2], number[-sg[2] w1]] && d[1, 2] === <||> && d[2, 1] === <||>}]]];
twos = two /@ {{0, 0}, {1, 1}, {0, 1}, {1, 0}};
report["explicit gl(2) and gl(1|1) generators, cases (i) and (ii)", And @@ Flatten[twos[[All, {1, 2, 4}]]],
  "gl(1|1) generator E_AB with the printed sign: " <> ToString[And @@ twos[[All, 3]]]];
(* the gl(1|1) example, Eqs. (fact11) *)
report["gl(1|1): L_1(z1) L_2(z2) = S L_eps(z) G S^-1 with the printed 2 x 2 matrices", Block[{grade = {0, 1}},
   withModes[{{1, 1, 2}, {2, 2, 1}}, Module[{c1p = dag[1, 1, 2], c1 = low[1, 2, 1], c2p = dag[2, 2, 1], c2 = low[2, 1, 2], h1, h2, z1 = z + eps, z2 = z - eps, a, b, lhs},
     h1 = plus[times[c1p, c1], number[-1/2]]; h2 = plus[times[c2p, c2], number[-1/2]];
     a = {{plus[number[z1], scale[-1, h1]], c1p}, {scale[-1, c1], number[1]}}; b = {{number[1], c2}, {c2p, plus[number[z2], h2]}};
     lhs = dot[{{plus[number[z + eps], scale[-1, h1]], scale[-2 eps, c1p]}, {scale[-1, c1], plus[number[z - eps], scale[-1, h1]]}}, {{number[1], c2}, {zeroOp, number[1]}}];
     sameMat[a, canon[{1}, z1, singlet, 1]] && sameMat[b, canon[{2}, z2, singlet, 2]] && sameMat[dot[a, b], conjugateMat[times[c1p, c2p], lhs]]]]]];

(* ===================================================================== *)
section["3. Transfer matrices and Q-operators (Sections 4 to 6), exact"];
(* normalized supertrace of n^k with weight q^n *)
raw[0] = 1/(1 - q); raw[k_] := raw[k] = Factor[q D[raw[k - 1], q]];
moment[0, _] = 1; moment[k_, 0] := moment[k, 0] = Factor[raw[k]/raw[0]]; moment[k_, 1] := -q/(1 - q);
normTrace[p_, qs_, ps_] := If[qs === {}, p, Total[(Last[#] Product[moment[First[#][[k]], ps[[k]]] /. q -> qs[[k]], {k, Length[qs]}]) & /@
     CoefficientRules[p, Array[m, Length[qs]]]]];
states[n_, len_] := states[n, len] = Tuples[Range[n], len];
(* <a| L x ... x L |b>: the odd matrix units are moved to the right of the odd auxiliary operators and past the sites before them *)
wordSign[a_, b_] := Module[{pa = grade[[a]], pb = grade[[b]], f}, f = pa + pb;
   (-1)^(Total[pa pb + pb] + Sum[f[[j]] (Total[f[[;; j - 1]]] + Total[pb[[;; j - 1]]]), {j, 2, Length[f]}])];
traceWords[l_, len_, x_, labs_] := Module[{null = ConstantArray[0, nosc], n = Length[grade], qs, ps},
   qs = (x[[#[[3]]]]^2/x[[#[[2]]]]^2) & /@ labs; ps = Mod[grade[[#[[2]]]] + grade[[#[[3]]]], 2] & /@ labs;
   Table[If[Sort[a] =!= Sort[b], 0,
     Expand[wordSign[a, b] normTrace[Lookup[Fold[times, number[1], MapThread[l[[#1, #2]] &, {a, b}]], Key[null], 0], qs, ps]]],
    {a, states[n, len]}, {b, states[n, len]}]];
(* Q_I(z) = Prod_(A in I) x_A^(2 z (-1)^A) A_I(z) *)
aPoly[g_, set_, len_, x_] := aPoly[g, set, len, x] = If[set === {}, IdentityMatrix[Length[g]^len],
    Block[{grade = g}, With[{labs = labels[1, set]}, withModes[labs, traceWords[canon[set, zz, singlet, 1], len, x, labs]]]]];
at[a_, v_] := a /. zz -> v;
xPlus[g_, set_, len_, x_, w_] := Block[{grade = g}, With[{v = vermaLabels[0, set]}, With[{labs = Join[labels[1, set], v]},
     withModes[labs, Product[With[{qq = x[[l[[3]]]]^2/x[[l[[2]]]]^2}, If[OddQ[grade[[l[[2]]]] + grade[[l[[3]]]]], 1 - qq, 1/(1 - qq)]], {l, v}] *
       traceWords[canon[set, zz, verma[set, w, 0], 1], len, x, labs]]]]];
xv = {3/2, 5/4, 7/3, 8/5};
sizes = Join[Table[{{0, 1}, len}, {len, 4}], Flatten[Table[{g, len}, {g, {{0, 0, 1}, {0, 1, 1}}}, {len, lmax}], 1], {{{0, 0, 1, 1}, 1}, {{0, 0, 1, 1}, 2}}];
sets[n_] := Subsets[Range[n]];
all[f_] := And @@ (f[#[[1]], #[[2]], xv[[;; Length[#[[1]]]]]] & /@ sizes);
sizeText = "gl(1|1) L=1...4, gl(2|1) and gl(1|2) L=1..." <> ToString[lmax] <> ", gl(2|2) L=1, 2";
(* H = 2 Sum (1 - Sum (-1)^B e_AB e_BA) with odd matrix units; e_AB at site L+1 is Exp[I(Phi_A-Phi_B)] e_AB at site 1 *)
unitAct[g_, a_, b_, l_][{c_, s_}] := If[c == 0 || s[[l]] != b, {0, s},
   {c (-1)^((g[[a]] + g[[b]]) Total[g[[s[[;; l - 1]]]]]), ReplacePart[s, l -> a]}];
hamiltonian[g_, len_, x_] := Module[{n = Length[g], st, index, h}, st = states[n, len]; index = AssociationThread[st, Range[Length[st]]];
   h = 2 len IdentityMatrix[Length[st]];
   Do[With[{s = st[[i]], r = Mod[l, len] + 1}, Do[Module[{c, t},
        {c, t} = unitAct[g, a, b, l][unitAct[g, b, a, r][{1, s}]];
        If[c =!= 0, h[[index[t], i]] -= 2 (-1)^g[[b]] c If[l == len, x[[b]]^2/x[[a]]^2, 1]]], {a, n}, {b, n}]], {i, Length[st]}, {l, len}];
   h];
commuting[s_] := all[Function[{g, len, x}, len == 1 || With[{h = hamiltonian[g, len, x^s]}, And @@ (zeroQ[h . aPoly[g, #, len, x] - aPoly[g, #, len, x] . h] & /@ sets[Length[g]])]]];
report["all Q-operators commute with the graded Hamiltonian with twist -Phi; " <> sizeText, commuting[-1],
  "with twist +Phi, as printed: " <> ToString[commuting[1]]];
report["H |B> = 0 for bosonic and H |F> = 4 L |F> for fermionic vacuum states", all[Function[{g, len, x}, len == 1 ||
     With[{h = hamiltonian[g, len, x]}, And @@ Table[With[{i = FromDigits[ConstantArray[a - 1, len], Length[g]] + 1},
          h[[All, i]] === 4 len g[[a]] UnitVector[Length[g]^len, i]], {a, Length[g]}]]]]];
report["[Q_I(z), Q_J(w)] = 0 for all index sets", all[Function[{g, len, x},
    And @@ (Module[{a = aPoly[g, #[[1]], len, x], b = at[aPoly[g, #[[2]], len, x], ww]}, zeroQ[a . b - b . a]] & /@
       Join[Subsets[sets[Length[g]], {2}], {#, #} & /@ sets[Length[g]]])]]];
report["Q_I(z) is an exponential times a monic polynomial; Q_{1...n+m} = Exp[I z Sum (-1)^A Phi_A] z^L",
  all[Function[{g, len, x}, With[{n = Length[g]}, aPoly[g, Range[n], len, x] === zz^len IdentityMatrix[n^len] && And @@ Table[
       With[{a = aPoly[g, s, len, x], deg = Count[#, _?(MemberQ[s, #] &)] & /@ states[n, len]},
        And @@ Flatten[Table[Coefficient[a[[i, j]] + 0, zz, deg[[i]]] === Boole[i == j] && Exponent[a[[i, j]] + zz^deg[[i]]/7, zz] <= deg[[i]],
           {i, Length[deg]}, {j, Length[deg]}]]], {s, DeleteCases[sets[n], {}]}]]]]];
superDelta[g_, set_, x_] := Product[With[{a = set[[i]], b = set[[j]]}, (x[[a]]/x[[b]] - x[[b]]/x[[a]])^If[g[[a]] == g[[b]], 1, -1]],
   {i, Length[set]}, {j, i + 1, Length[set]}];
rho[g_, set_] := Table[(Sum[(-1)^g[[set[[b]]]], {b, a + 1, Length[set]}] - Sum[(-1)^g[[set[[b]]]], {b, a - 1}])/2, {a, Length[set]}];
report["Delta_I X_I^+(z, Lambda) = Q_A1(z+lambda'_1) ... Q_Ap(z+lambda'_p) for any weights and all I, with E_AA = -(-1)^A lambda_A",
  And @@ Table[With[{g = c[[1]], len = c[[2]]}, With[{x = xv[[;; Length[g]]]}, And @@ Table[With[{w = weightList[s, lam], rr = rho[g, s]},
        zeroQ[superDelta[g, s, x] xPlus[g, s, len, x, w] - Times @@ (x[[s]]^(2 rr (-1)^g[[s]])) *
           Dot @@ Table[at[aPoly[g, {s[[k]]}, len, x], zz + w[[k]] + rr[[k]]], {k, Length[s]}]]], {s, DeleteCases[sets[Length[g]], {}]}]]],
    {c, {{{0, 1}, 1}, {{0, 1}, 2}, {{0, 1}, 3}, {{0, 0, 1}, 1}, {{0, 0, 1}, 2}, {{0, 1, 1}, 1}, {{0, 1, 1}, 2}, {{0, 0, 1, 1}, 1}}}]];
report["gl(1|1): T^+_0(z) = T^singlet(z+1/2) - T^singlet(z-1/2), L = 1 ... 4", And @@ Table[
    zeroQ[xPlus[{0, 1}, {1, 2}, len, xv[[;; 2]], {1/2, 1/2}] - ((zz + 1/2)^len - (xv[[2]]/xv[[1]])^2 (zz - 1/2)^len) IdentityMatrix[2^len]], {len, 4}]];
(* Q-Q relations; r and 1/r come from the exponential factors *)
qq[same_] := all[Function[{g, len, x}, And @@ Flatten[Table[If[Intersection[s, ab] =!= {} || (g[[ab[[1]]]] == g[[ab[[2]]]]) =!= same, True,
       With[{a = ab[[1]], b = ab[[2]], qp = aPoly[g, Union[#], len, x] &}, With[{r = x[[a]]^((-1)^g[[a]]) x[[b]]^(If[same, -1, 1] (-1)^g[[b]]),
           f = (-1)^g[[a]] (x[[a]]/x[[b]] - x[[b]]/x[[a]]), one = qp[Append[s, a]], two = qp[Append[s, b]], top = qp[Join[s, ab]], bot = qp[s]},
         If[same, zeroQ[f top . bot - r at[one, zz + 1/2] . at[two, zz - 1/2] + 1/r at[one, zz - 1/2] . at[two, zz + 1/2]],
          zeroQ[f one . two - r at[top, zz + 1/2] . at[bot, zz - 1/2] + 1/r at[top, zz - 1/2] . at[bot, zz + 1/2]]]]]],
      {s, sets[Length[g]]}, {ab, Permutations[Range[Length[g]], {2}]}]]]];
report["Q-Q relation for two indices of the same grading, all I, A, B", qq[True]];
report["Q-Q relation for a bosonic and a fermionic index, all I, A, B", qq[False]];
(* values at integer and half-integer z, so that all exponentials are rational *)
qAt[g_, set_, len_, x_, v_] := Times @@ (x[[set]]^(2 v (-1)^g[[set]])) at[aPoly[g, set, len, x], v];
report["gl(2|1): Q_{1,2}(z) Q_3(z+1/2) Q_3(z-1/2) as a 3 x 3 determinant of Q_{1|3}, Q_{2|3} and Q_{} (bosonized Hasse diagram)",
  With[{g = {0, 0, 1}, x = xv[[;; 3]]}, And @@ Flatten[Table[With[{col = {{1, 3}, {2, 3}, {}}, sh = {1, 0, -1}},
       zeroQ[superDelta[{0, 0, 0}, {1, 2, 3}, x] qAt[g, {1, 2}, len, x, v] . qAt[g, {3}, len, x, v + 1/2] . qAt[g, {3}, len, x, v - 1/2] -
          Sum[Signature[s] Dot @@ Table[qAt[g, col[[i]], len, x, v + sh[[s[[i]]]]], {i, 3}], {s, Permutations[Range[3]]}]]],
      {len, 2}, {v, 0, 3, 1/2}]]]];

(* ===================================================================== *)
section["4. Bethe equations and energies (Sections 7 and 8), real twists"];
prec = 60; angles = {7/10, -1/5, 9/20, -9/10};
xn = Exp[I N[angles, prec]/2];
worstOff = 0;
spectrum[g_, len_] := Module[{n = Length[g], x, st, h, mix, blocks}, x = xn[[;; n]]; st = states[n, len];
   h = hamiltonian[g, len, 1/x]; mix = Sum[at[aPoly[g, {a}, len, x], N[(3 a + 1)/7, prec]]/a, {a, n}];
   blocks = Values[PositionIndex[Sort /@ st]];
   Flatten[Table[Module[{vecs, inv, diag}, vecs = Transpose[Eigenvectors[mix[[b, b]]]]; inv = Inverse[vecs];
      diag = Function[a, Module[{r = inv . a[[b, b]] . vecs}, worstOff = Max[worstOff, Max[Abs[Flatten[{(r - DiagonalMatrix[Diagonal[r]]) /. zz -> N[1/3, prec]}]]]];
         Expand[Diagonal[r]]]];
      Transpose[{diag[h], Transpose[Table[diag[aPoly[g, s, len, x]], {s, sets[n]}]]}]], {b, blocks}], 1]];
chains = {{{0, 1}, 5}, {{0, 0, 1}, 3}, {{0, 1, 1}, 3}, {{0, 0, 1, 1}, 2}};
data = Association[(# -> spectrum @@ #) & /@ chains];
rootsOf[p_] := If[FreeQ[p, zz], {}, zz /. NSolve[Chop[p, 10^-40] == 0, zz, WorkingPrecision -> prec - 15]];
report["the Q-operators and the Hamiltonian have common eigenvectors: gl(1|1) L=5, gl(2|1) and gl(1|2) L=3, gl(2|2) L=2", worstOff < 10^-25,
  "number of eigenstates: " <> StringRiffle[ToString /@ Values[Length /@ data], ", "]];
rootTable = Association[KeyValueMap[Function[{k, v}, k -> Table[AssociationThread[sets[Length[k[[1]]]], rootsOf /@ st[[2]]], {st, v}]], data]];
frac[z0_, zs_, s_] := Times @@ ((z0 - zs + s)/(z0 - zs - s));
residual[g_, len_, roots_, path_] := Max[0, Table[Module[{here, below, above, a = path[[i]], b = path[[i + 1]]},
     here = roots[Sort[path[[;; i]]]]; below = roots[Sort[path[[;; i - 1]]]]; above = roots[Sort[path[[;; i + 1]]]];
     Table[Abs[Exp[(-1)^g[[b]] I (angles[[b]] - angles[[a]])] - If[g[[a]] == g[[b]],
          frac[here[[l]], below, -1/2] frac[here[[l]], Delete[here, l], 1] frac[here[[l]], above, -1/2],
          frac[here[[l]], below, 1/2] frac[here[[l]], above, -1/2]]], {l, Length[here]}]], {i, Length[g] - 1}]];
Do[report["nested Bethe equations for all " <> ToString[Length[k[[1]]]!] <> " paths, gl(" <> ToString[Count[k[[1]], 0]] <> "|" <> ToString[Count[k[[1]], 1]] <> ")",
   And @@ Table[Max[residual[k[[1]], k[[2]], #, path] & /@ rootTable[k]] < 10^-15, {path, Permutations[Range[Length[k[[1]]]]]}]], {k, chains}];
report["energies: 2 Sum 1/(1/4-z^2) if a bosonic index is missing, 4L - 2 Sum 1/(1/4-z^2) if a fermionic one is missing",
  And @@ Flatten[Table[With[{g = k[[1]], n = Length[k[[1]]]}, Table[With[{e = Total[2/(1/4 - rootTable[k][[i]][Delete[Range[n], a]]^2)]},
       Abs[If[g[[a]] == 0, e, 4 k[[2]] - e] - data[k][[i, 1]]] < 10^-15], {i, Length[data[k]]}, {a, n}]], {k, chains}]]];
(* gl(2|1), path {} -> 3 -> 13 -> 123: the first equation needs a minus sign *)
signs = Module[{k = {{0, 0, 1}, 3}, qv}, qv[i_, s_, v_] := Exp[I v Total[(angles (-1)^PadRight[{0, 0, 1}, 4])[[s]]]] *
      (data[k][[i, 2, First[FirstPosition[sets[3], s]]]] /. zz -> v);
    Flatten[Table[Table[qv[i, {1, 2, 3}, v + 1/2]/qv[i, {1, 2, 3}, v - 1/2] qv[i, {3}, v + 1/2]/qv[i, {3}, v - 1/2] qv[i, {1, 3}, v - 1]/qv[i, {1, 3}, v + 1],
       {v, rootTable[k][[i]][{1, 3}]}], {i, 27}]]];
report["gl(2|1), third set: Q_123(z+1/2)/Q_123(z-1/2) = -Q_3(z-1/2)/Q_3(z+1/2) Q_13(z+1)/Q_13(z-1) at the zeros of Q_13", Max[Abs[signs + 1]] < 10^-15,
  "without the minus sign, as printed: " <> ToString[Max[Abs[signs - 1]] < 10^-15]];

Print["\nSummary: ", passed, " passed, ", failed, " failed   (", Round[AbsoluteTime[] - start], " s)"];
End[];
If[Global`runAsScript, Exit[If[Check10126021`failed == 0, 0, 1]]];
