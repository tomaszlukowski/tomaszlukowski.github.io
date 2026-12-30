(* ::Package:: *)
(* SPDX-License-Identifier: MIT -- Copyright (c) 2026 Tomasz Lukowski *)

(* =====================================================================
   Checks for arXiv:1112.3600
   R. Frassek, T. Lukowski, C. Meneghelli, M. Staudacher,
   "Baxter Operators and Hamiltonians for 'nearly all' Integrable Closed gl(n) Spin Chains"

   Command line:  wolframscript -file check_1112.3600.wl
                  wolframscript -file check_1112.3600.wl 3     (longer chains, slower)
   Notebook:      Get["check_1112.3600.wl"]
                  maxLength = 3; Get["check_1112.3600.wl"]

   maxLength (2 or 3, default 2) is the largest length of the gl(3) chains.
   J[w][[a,b]] is the generator J^a_b in the representation with highest weight w.
   The twist enters through x_a = Exp[I Phi_a/2].
   Identities are checked with exact rational numbers for z and x_a.
   ===================================================================== *)

Global`runAsScript = Length[$ScriptCommandLine] > 0 &&
  StringEndsQ[First[$ScriptCommandLine], "check_1112.3600.wl"];
If[Global`runAsScript && Length[$ScriptCommandLine] > 1,
  Global`maxLength = If[StringMatchQ[$ScriptCommandLine[[2]], DigitCharacter ..],
    ToExpression[$ScriptCommandLine[[2]]], $Failed]];
If[! ValueQ[Global`maxLength], Global`maxLength = 2];

Begin["Check11123600`"];

lmax = Global`maxLength;
If[! MemberQ[{2, 3}, lmax], Print["The largest length must be 2 or 3."];
  If[Global`runAsScript, Exit[2], Abort[]]];
start = AbsoluteTime[];
passed = 0; failed = 0;
section[t_] := Print["\n", t];
report[name_, ok_, detail_: ""] := (
  If[TrueQ[ok], passed++, failed++];
  Print[If[TrueQ[ok], "  PASS  ", "  FAIL  "], name];
  If[detail =!= "", Print["          ", detail]]);
Print["arXiv:1112.3600  -  checks"];
xs[2] = {3/2, 2/3}; xs[3] = {3/2, 5/4, 8/15}; xs[4] = {3/2, 5/4, 7/3, 8/35};
proper[n_] := Subsets[Range[n], {1, n - 1}];

zeroQ[m_] := AllTrue[Flatten[{m}], Together[#] === 0 &];
eUnit[n_, a_, b_] := Table[Boole[i == a && j == b], {i, n}, {j, n}];
(* J[w][[a,b]] = J^a_b, generators of gl(n) in the irreducible representation with highest weight w *)
J[w_] := J[w] = Module[{p = Length[w], cols, v0, gens, basis, queue, v, new, len = Total[w]},
    If[len == 0, Return[Table[{{0}}, {p}, {p}]]];
    cols = Table[Count[w, _?(# >= k &)], {k, Max[w]}];
    v0 = Fold[Flatten[KroneckerProduct[{#1}, {#2}]] &, {1}, Table[Flatten[Table[If[DuplicateFreeQ[t] && Max[t] <= c, Signature[t], 0],
          {t, Tuples[Range[p], c]}]], {c, cols}]];
    gens = Table[Sum[KroneckerProduct[IdentityMatrix[p^(k - 1), SparseArray], SparseArray[eUnit[p, a, b]], IdentityMatrix[p^(len - k), SparseArray]], {k, len}], {a, p}, {b, p}];
    basis = {v0}; queue = {v0};
    While[queue =!= {}, v = First[queue]; queue = Rest[queue];
      Do[new = Normal[gens[[a + 1, a]] . v]; If[MatrixRank[Append[basis, new]] > Length[basis], AppendTo[basis, new]; AppendTo[queue, new]], {a, p - 1}]];
    Module[{piv = Flatten[Position[#, _?(# != 0 &), {1}, 1] & /@ RowReduce[basis]], inv},
      inv = Inverse[Transpose[basis[[All, piv]]]];
      Table[Transpose[(inv . Normal[gens[[a, b]] . #][[piv]]) & /@ basis], {a, p}, {b, p}]]];
dim[w_] := Length[J[w][[1, 1]]];
(* Casimir operators C_k = J^a1_ak J^a2_a1 ... and their value on shifted weights, Eq. (Zhelobenko) *)
casimirs[g_, set_] := Module[{q = Length[set], pw = g[[set, set]]}, Table[
     Module[{r = Sum[pw[[a, a]], {a, q}]}, If[k < q, pw = Table[Sum[g[[set[[c]], set[[b]]]] . pw[[a, c]], {c, q}], {a, q}, {b, q}]]; r], {k, q}]];
casimirValue[l_, k_] := Sum[l[[i]]^k Product[1 + 1/(l[[i]] - l[[j]]), {j, DeleteCases[Range[Length[l]], i]}], {i, Length[l]}];
shifted[w_] := w - Range[Length[w]] + 1;
(* spectral decomposition: list of {shifted weights, projector} *)
decompose[g_, set_, max_, min_: 0] := Module[{q = Length[set], cs, c, d = Length[g[[1, 1]]], cand, vals, t, present},
    If[q == 0, Return[{{{}, IdentityMatrix[d]}}]];
    cs = casimirs[g, set]; t = Table[1/7^k, {k, 0, q - 1}]; c = t . cs;
    cand = Select[Tuples[Range[max, min, -1], q], OrderedQ[Reverse[#]] &];
    vals = (t . Table[casimirValue[shifted[#], k], {k, q}]) & /@ cand;
    present = Select[Range[Length[cand]], MatrixRank[c - vals[[#]] IdentityMatrix[d]] < d &];
    Table[{shifted[cand[[i]]], Fold[#1 . (c - vals[[#2]] IdentityMatrix[d])/(vals[[i]] - vals[[#2]]) &, IdentityMatrix[d], DeleteCases[present, i]]}, {i, present}]];
(* operators in Fock space with matrix coefficients: v_n -> p(n) v_(n+s) stored as <|s -> p|> *)
shiftBy[p_, s_] := If[FreeQ[p, m], p, p /. m[k_] :> m[k] + s[[k]]];
clean[op_] := DeleteCases[Expand /@ op, _?(Union[Flatten[{#}]] === {0} &)];
timesM[a_, b_] := clean[Merge[Flatten[Table[<|sa + sb -> shiftBy[a[sa], sb] . b[sb]|>, {sa, Keys[a]}, {sb, Keys[b]}]], Total]];
timesM[a_, b_, c__] := timesM[timesM[a, b], c];
timesK[a_, b_] := clean[Merge[Flatten[Table[<|sa + sb -> KroneckerProduct[shiftBy[a[sa], sb], b[sb]]|>, {sa, Keys[a]}, {sb, Keys[b]}]], Total]];
plusM[ops__] := clean[Merge[{ops}, Total]];
(* polynomial normalization of R_0: Product Gamma(y-l_k)/Gamma(y-lmax_k), y = z-q/2+1 *)
r0poly[w_, rest_, z_] := Module[{q = Length[rest], y, lmax}, y = z - q/2 + 1; lmax = shifted[w][[;; q]];
   Sum[Times @@ Table[Product[y - j, {j, d[[1, k]] + 1, lmax[[k]]}], {k, q}] d[[2]], {d, dec[w, rest]}]];
dec[w_, rest_] := dec[w, rest] = decompose[J[w], rest, w[[1]], Last[w]];
rOp[w_, set_, z_] := rOp[w, set, z] = Module[{n = Length[w], rest, pr, g = J[w], up, dn, id = IdentityMatrix[dim[w]], r0, nn, expo},
    rest = Complement[Range[n], set]; pr = Flatten[Table[{a, c}, {a, set}, {c, rest}], 1]; nn = Length[pr]; r0 = r0poly[w, rest, z];
    expo[mats_] := Module[{l = {{ConstantArray[0, nn], id}}},  (* multi-index, product/alpha! *)
      Do[l = Flatten[Table[Module[{mm = t[[2]], out = {}, k = 0}, While[Union[Flatten[mm]] =!= {0}, AppendTo[out, {t[[1]] + k UnitVector[nn, i], mm}]; k++; mm = mm . mats[[i]]/k]; out], {t, l}], 1], {i, nn}]; l];
    up = expo[g[[#[[1]], #[[2]]]] & /@ pr];          (* abar^c_a J^a_c *)
    dn = expo[-g[[#[[2]], #[[1]]]] & /@ pr];         (* -a^a_c J^c_a *)
    clean[Merge[Flatten[Table[<|u[[1]] - d[[1]] -> Times @@ MapIndexed[Product[m[#2[[1]]] - j, {j, 0, #1 - 1}] &, d[[1]]] (u[[2]] . r0 . d[[2]])|>, {u, up}, {d, dn}]], Total]]];
moment[0] = 1; raw[0] = 1/(1 - q); raw[k_] := raw[k] = Factor[q D[raw[k - 1], q]];
moment[k_] := moment[k] = Factor[raw[k]/raw[0]];
twists[n_, set_, x_] := Flatten[Table[x[[c]]^2/x[[a]]^2, {a, set}, {c, Complement[Range[n], set]}]];
traceMat[mat_, qs_] := If[qs === {} || FreeQ[mat, m], mat, Module[{vars = Array[m, Length[qs]], mo},
    mo[k_, i_] := mo[k, i] = moment[k] /. q -> qs[[i]];
    Map[If[# === 0 || FreeQ[#, m], #, Total[(Last[#] Product[mo[First[#][[i]], i], {i, Length[qs]}]) & /@ CoefficientRules[#, vars]]] &, mat, {2}]]];
(* Q_I(z) = (Prod x_a)^(2z) (Prod_(k<=q) Gamma(z-q/2-l_k+1))^L A_I(z) *)
qA[w_, set_, len_, x_, z_] := qA[w, set, len, x, z] = With[{r = rOp[w, set, z], n = Length[w]},
    traceMat[Expand[Lookup[Fold[timesK, ConstantArray[r, len]], Key[ConstantArray[0, Length[set] (n - Length[set])]], 0]], twists[n, set, x]]];
(* Gamma(y)/Gamma(frac) as an exact number; arguments must differ by integers *)
gam[y_] := With[{f = y - Floor[y]}, If[y >= 1, Product[f + j, {j, 0, Floor[y] - 1}], 1/Product[f + j, {j, Floor[y], -1}]]];
gI[w_, q_, z_] := Product[gam[z - q/2 - shifted[w][[k]] + 1], {k, q}];
delta[set_, x_] := Times @@ ((x[[#[[1]]]]/x[[#[[2]]]] - x[[#[[2]]]]/x[[#[[1]]]]) & /@ Subsets[set, {2}]);

(* ===================================================================== *)
section["1. Shifted weights and the non-commutative Cayley-Hamilton theorem (Section 2.2, Appendix A)"];
ch[w_]:=Module[{q=Length[w],g=J[w],l=shifted[w],d,id,mul,mulT,one,pw,cap},d=dim[w];id=IdentityMatrix[d];
 one=Table[Boole[a==b]id,{a,q},{b,q}];(* M[[A,B]] = M^A_B *)
 mul[M_]:=Table[Sum[g[[c,b]].M[[a,c]],{c,q}],{a,q},{b,q}];(* (J M)^A_B=J^C_B M^A_C *)
 mulT[M_]:=Table[Sum[g[[a,c]].M[[c,b]],{c,q}],{a,q},{b,q}];
 cap[z_]:=Sum[Signature[s]Dot@@Table[(z-k+1)Boole[s[[k]]==k]id+g[[s[[k]],k]],{k,q}],{s,Permutations[Range[q]]}];
 {cap[2/7]===Product[2/7+l[[i]],{i,q}]id, zeroQ[Fold[l[[#2]]#1-mul[#1]&,one,Range[q]]], zeroQ[Fold[(l[[#2]]+q-1)#1-mulT[#1]&,one,Range[q]]],
  Table[casimirs[g,Range[q]][[k]]===casimirValue[l,k]id,{k,q}],
  zeroQ[Nest[mul,one,q]-Sum[Nest[mul,one,k]((-1)^(q+k+1)SymmetricPolynomial[q-k,l]),{k,0,q-1}]]}];
chs = ch /@ {{1, 0}, {2, 0}, {1, 1, 0}, {2, 1, 0}, {3, 1, 0}};
report["Capelli determinant C(z) = (z+l_1) ... (z+l_q)", And @@ chs[[All, 1]], "gl(2) and gl(3), five representations"];
report["C(-J) = 0 and C(-J^T+q-1) = 0", And @@ Flatten[chs[[All, {2, 3}]]]];
report["J^q as a combination of lower powers with the coefficients a_k(l)", And @@ chs[[All, 5]]];
report["Casimir operators in terms of shifted weights", And @@ Flatten[chs[[All, 4]]]];
report["the operator-valued shifted weights are defined on the whole space, for every subalgebra", And @@ Flatten[Table[With[{d = dec[w, s]},
      Total[d[[All, 2]]] === IdentityMatrix[dim[w]] && And @@ (#[[2]] . #[[2]] === #[[2]] & /@ d)],
     {w, {{2, 0}, {2, 1, 0}, {2, 0, 0}, {1, 1, 0, 0}}}, {s, Subsets[Range[Length[w]]]}]]];
exch[w_,rest_]:=Module[{n=Length[w],q=Length[rest],set,g=J[w],ds=dec[w,rest],pw,c2,ok=True,ok2=True,ok3=True},set=Complement[Range[n],rest];
 Do[pw[1]=Table[g[[c,a]],{c,rest}];Do[pw[i]=Table[Sum[pw[1][[j]].g[[rest[[c]],rest[[j]]]],{j,q}],{c,q}],{i,2,q+1}];
  (* (J^k)^c_a = J^c1_a J^c2_c1 ... J^c_c(k-1) *)
  Do[pw[i]=Table[Sum[pw[i-1][[j]].g[[rest[[c]],rest[[j]]]],{j,q}],{c,q}],{i,2,q+1}];
  c2=casimirs[g,rest];If[q>=2,c2=c2[[2]],c2=c2[[1]].c2[[1]]];
  Do[ok2=ok2&&zeroQ[c2.pw[k][[c]]-2pw[k+1][[c]]-pw[k][[c]].(c2+q IdentityMatrix[dim[w]])],{k,q},{c,q}];
  Do[Module[{b=l[[2]].pw[1][[c]].r[[2]],dl=l[[1]]-r[[1]]},If[!zeroQ[b],If[Sort[dl]=!=UnitVector[q,q],ok=False,
     Do[ok3=ok3&&zeroQ[l[[2]].pw[i][[c]].r[[2]]-(r[[1]].dl)^(i-1)b],{i,2,q}]]]],{l,ds},{r,ds},{c,q}],{a,set}];{ok,ok2,ok3}];
exs = Flatten[Table[exch[w, r], {w, {{2, 1, 0}, {2, 0, 0}, {1, 1, 0, 0}}}, {r, {{1}, {2, 3}, {1, 3}}}], 1];
report["J^c_a changes exactly one shifted weight by one: l_i X^k = X^k (delta_ik + l_i)", And @@ exs[[All, 1]]];
report["commutator of the quadratic Casimir with (J^k)^c_a, and (J^i)^c_a in the basis X^k", And @@ Flatten[exs[[All, {2, 3}]]]];

(* ===================================================================== *)
section["2. New solutions of the Yang-Baxter equation (Sections 2.2 to 2.4)"];
ybe[w_,set_,z1_,z2_]:=Module[{n=Length[w],g=J[w],rest,pr,nn,id,null,L,LI,up,dn,r,pos,lhs,rhs},
 rest=Complement[Range[n],set];pr=Flatten[Table[{a,c},{a,set},{c,rest}],1];nn=Length[pr];id=IdentityMatrix[dim[w]];null=ConstantArray[0,nn];
 pos[a_,c_]:=First[FirstPosition[pr,{a,c}]];up[a_,c_]:=<|UnitVector[nn,pos[a,c]]->id|>;dn[a_,c_]:=<|-UnitVector[nn,pos[a,c]]->m[pos[a,c]] id|>;
 L=Table[<|null->If[a==b,z1 id,0 id]+g[[b,a]]|>,{a,n},{b,n}];
 LI=Table[Which[MemberQ[set,a]&&MemberQ[set,b],plusM[<|null->If[a==b,(z2-Length[rest]/2) id,0 id]|>,Sequence@@Table[-#&/@timesM[up[a,c],dn[b,c]],{c,rest}]],
   MemberQ[set,a],up[a,b],MemberQ[set,b],-#&/@dn[b,a],True,<|null->If[a==b,id,0 id]|>],{a,n},{b,n}];
 r=rOp[w,set,z2-z1];
 And@@Flatten[Table[lhs=plusM@@Table[timesM[L[[a,c]],LI[[c,b]],r],{c,n}];rhs=plusM@@Table[timesM[r,LI[[a,c]],L[[c,b]]],{c,n}];plusM[lhs,-#&/@rhs]===<||>,{a,n},{b,n}]]];
Do[report["L(z1) L_I(z2) R_I(z2-z1) = R_I(z2-z1) L_I(z2) L(z1) for all I, representations " <> ToString[ws],
   And @@ Flatten[Table[ybe[w, s, z[[1]], z[[2]]], {w, ws}, {s, proper[Length[w]]}, {z, {{2/7, 13/5}, {5/3, -4/11}}}]]],
  {ws, {{{1, 0}, {2, 0}, {3, 1}}, {{1, 0, 0}, {1, 1, 0}, {2, 0, 0}}, {{2, 1, 0}}}}];
sum1[l_]:=If[l==={},<||>,plusM@@l];
fus[w_,p1_,p2_,sgn_]:=Module[{n=Length[w],is=Range[p1],js=Range[p1+1,p1+p2],ks,nn,off,g=J[w],id=IdentityMatrix[dim[w]],n1,n2,up1,dn1,up2,dn2,one,x1,x2,com,cj,conj,ex,z=3/7,la=5/3,rI,rJ,r0I,r0J,lhs,rhs,fused},
 ks=Range[p1+p2+1,n];off=p1(n-p1);nn=off+p2(n-p2);
 n1[a_,c_]:=(a-1)(n-p1)+(c-p1);n2[a_,c_]:=off+(a-p1-1)(n-p2)+If[c<=p1,c,c-p2];
 up1[a_,c_]:=<|UnitVector[nn,n1[a,c]]->{{1}}|>;dn1[c_,a_]:=<|-UnitVector[nn,n1[a,c]]->{{m[n1[a,c]]}}|>;
 up2[a_,c_]:=<|UnitVector[nn,n2[a,c]]->{{1}}|>;dn2[c_,a_]:=<|-UnitVector[nn,n2[a,c]]->{{m[n2[a,c]]}}|>;
 x1=sum1[Flatten[Table[timesM[up1[c,d],up2[d,c]],{c,is},{d,js}]]];x2=sum1[Flatten[Table[timesM[up1[c,d],up2[d,e],dn1[e,c]],{c,is},{d,js},{e,ks}]]];
 com[a_,b_]:=plusM[timesM[a,b],-#&/@timesM[b,a]];
 cj[x_,b_]:=Module[{t=b,tot=b,k=0},While[t=!=<||>&&k<20,k++;t=#/k&/@com[x,t];tot=plusM[tot,t]];tot];conj[b_]:=cj[x1,cj[x2,b]];
 one=<|ConstantArray[0,nn]->id|>;
 ex[l_]:=Module[{x,t=one,tot=one,k=0},If[l==={},Return[one]];x=clean[Merge[Flatten[Table[KeyValueMap[<|#1->#2[[1,1]] y[[2]]|>&,y[[1]]],{y,l}]],Total]];
   While[t=!=<||>&&k<20,k++;t=#/k&/@timesM[t,x];tot=plusM[tot,t]];tot];
 r0I=<|ConstantArray[0,nn]->r0poly[w,Complement[Range[n],is],z+la+p2/2]|>;r0J=<|ConstantArray[0,nn]->r0poly[w,Complement[Range[n],js],z-p1/2]|>;
 rI=timesM[ex[Flatten[Table[{up1[a,c],g[[a,c]]},{a,is},{c,Join[js,ks]}],1]],r0I,ex[Flatten[Table[{dn1[c,a],-g[[c,a]]},{a,is},{c,Join[js,ks]}],1]]];
 rJ=timesM[ex[Flatten[Table[{up2[a,c],g[[a,c]]},{a,js},{c,Join[is,ks]}],1]],r0J,ex[Flatten[Table[{dn2[c,a],-g[[c,a]]},{a,js},{c,Join[is,ks]}],1]]];
 lhs=timesM[rI,rJ];
 rhs=With[{u=Flatten[Table[{conj[If[a<=p1,up1,up2][a,e]],g[[a,e]]},{a,p1+p2},{e,ks}],1],d=Flatten[Table[{conj[If[a<=p1,dn1,dn2][e,a]],-g[[e,a]]},{a,p1+p2},{e,ks}],1],
   uu=Flatten[Table[{conj[up1[c,d]],g[[c,d]]},{c,is},{d,js}],1],dd=Flatten[Table[{conj[dn1[d,c]],-g[[d,c]]},{c,is},{d,js}],1],
   gg=Flatten[Table[{conj[dn2[c,d]],sgn g[[c,d]]},{c,is},{d,js}],1]},
   timesM[ex[u],ex[uu],r0I,ex[dd],r0J,ex[{#[[1]],-#[[2]]}&/@uu],ex[d],ex[gg]]];
 plusM[lhs,-#&/@rhs]===<||>];
fusCases = {{{1, 0}, 1, 1}, {{2, 0}, 1, 1}, {{3, 1}, 1, 1}, {{1, 0, 0}, 1, 1}, {{1, 0, 0}, 1, 2}, {{1, 1, 0}, 2, 1}, {{1, 1, 0}, 1, 1}, {{2, 0, 0}, 1, 1}};
report["fusion: R_I(z+lambda+p2/2) R_J(z-p1/2) = S R_(I u J)(z) R_G S^-1 with the printed R_(0, I u J)", And @@ (fus[Sequence @@ #, -1] & /@ fusCases),
  "exact oscillator algebra, " <> ToString[Length[fusCases]] <> " cases"];

(* ===================================================================== *)
section["3. Q-operators (Sections 2.5 to 2.7), exact"];
sizes = Join[{{{1, 0}, 3}, {{2, 0}, 2}, {{2, 0}, 3}, {{3, 1}, 2}, {{1, 0, 0}, 2}, {{1, 1, 0}, 2}, {{2, 0, 0}, 2}, {{2, 1, 0}, 1}, {{1, 1, 0, 0}, 1}},
   If[lmax > 2, {{{1, 0, 0}, 3}, {{1, 1, 0}, 3}}, {}]];
sizeText = StringRiffle[ToString[#[[1]]] <> " L=" <> ToString[#[[2]]] & /@ sizes, ", "];
report["[Q_I(z), Q_J(w)] = 0 for all I, J", And @@ Flatten[Table[With[{w = c[[1]], n = Length[c[[1]]]}, With[{x = xs[n]},
      Table[Module[{a = qA[w, i, c[[2]], x, 3/7], b = qA[w, j, c[[2]], x, 9/5]}, zeroQ[a . b - b . a]], {i, proper[n]}, {j, proper[n]}]]], {c, Append[sizes, {{2, 1, 0}, 2}]}]], sizeText <> ", {2, 1, 0} L=2"];
hir[sg_][w_,len_,z_]:=Module[{n=Length[w],x,q},x=xs[n];q[s_,v_]:=gI[w,n-Length[s],v]^len qA[w,Union[s],len,x,v];
 And@@Flatten[Table[If[Intersection[s,ab]=!={},True,With[{a=ab[[1]],b=ab[[2]]},With[{r=x[[b]]/x[[a]]},
  zeroQ[sg(1/r-r)q[Join[s,ab],z].q[s,z]-r q[Append[s,a],z-1/2].q[Append[s,b],z+1/2]+1/r q[Append[s,b],z-1/2].q[Append[s,a],z+1/2]]]]],{s,Subsets[Range[n]]},{ab,Subsets[Range[n],{2}]}]]];
hirs[s_] := And @@ (hir[s][#[[1]], #[[2]], 3/7] & /@ sizes);
report["Delta_ab Q_(I u a u b)(z) Q_I(z) = Q_(I u a)(z+1/2) Q_(I u b)(z-1/2) - Q_(I u b)(z+1/2) Q_(I u a)(z-1/2)", hirs[-1],
  "with the sign printed in the paper: " <> ToString[hirs[1]]];
rho[w_,q_,z_]:=Module[{n=Length[w]},Product[gam[z+i-q/2],{i,q+1,n}]/Product[gam[z-shifted[w][[i]]-q/2+1],{i,n}]];
det[norm_][w_,len_,set_,z_]:=Module[{n=Length[w],p=Length[set],x,f},x=xs[n];f[q_,v_]:=(gI[w,q,v] If[norm,rho[w,q,v],1])^len;
 zeroQ[delta[set,x] f[n-p,z] qA[w,set,len,x,z] If[norm,1,Product[f[n,z-j+p/2],{j,1,p-1}]]-Sum[Signature[s] Product[x[[set[[i]]]]^(2(-s[[i]]+(p+1)/2)),{i,p}] Product[f[n-1,z-j+(p+1)/2],{j,p}] Dot@@Table[qA[w,{set[[i]]},len,x,z-s[[i]]+(p+1)/2],{i,p}],{s,Permutations[Range[p]]}]]];
report["Delta_I Q_I(z) = det Q_ai(z-j+(p+1)/2) with the normalization rho_I of the footnote (then Q_{} = 1)",
  And @@ Flatten[Table[det[True][c[[1]], c[[2]], s, 3/7], {c, sizes}, {s, Select[Subsets[Range[Length[c[[1]]]]], Length[#] > 1 &]}]]];
report["the same with rho_I = 1, after multiplying the left side by Q_{}(z+p/2-1) ... Q_{}(z-p/2+1)",
  And @@ Flatten[Table[det[False][c[[1]], c[[2]], s, 3/7], {c, sizes}, {s, Select[Subsets[Range[Length[c[[1]]]]], Length[#] > 1 &]}]]];
f21[j_, l1_, l2_, z_, y_] := gam[z - j + 1/2] Hypergeometric2F1[j - l1, j - l2, 1/2 - z + j, 1/(1 - y)];
report["gl(2), L = 1: Q_{a}(z) as a hypergeometric function", And @@ Flatten[Table[With[{x = xs[2], b = 3 - a, l = shifted[w], z = 3/7},
     zeroQ[gI[w, 1, z] qA[w, {a}, 1, x, z] - DiagonalMatrix[f21[#, l[[1]], l[[2]], z, x[[a]]^2/x[[b]]^2] & /@ Diagonal[J[w][[b, b]]]]]],
    {w, {{1, 0}, {3, 0}, {3, 1}, {5, 2}}}, {a, 2}]]];
(* non-compact representation of spin -1/2: J^1_2 |M> = |M+1>, J^2_1 |M> = -M^2 |M-1>, J^1_1 = M, J^2_2 = -1-M; l_1 = l_2 = -1 *)
report["the same for the non-compact spin -1/2 representation of Section 2.4, Q_{1}(z), M = 0 ... 6", And @@ Table[With[{x = xs[2], z = 3/7},
     zeroQ[Sum[(-1)^b/b!^2 (traceMat[{{Expand[Product[m[1] - j, {j, 0, b - 1}]]}}, twists[2, {1}, x]][[1, 1]]) *
          gam[z + 1/2 + 1 + mm - b] (-1)^b Product[(mm - j)^2, {j, 0, b - 1}], {b, 0, mm}] - f21[-1 - mm, -1, -1, z, x[[1]]^2/x[[2]]^2]]], {mm, 0, 6}]];

(* ===================================================================== *)
section["4. R-matrix and Hamiltonian for rectangular Young diagrams (Section 3, Appendices C and D)"];
tensorDec[w_]:=tensorDec[w]=Module[{g=J[w],d=dim[w],n=Length[w],t},t=Table[KroneckerProduct[g[[a,b]],IdentityMatrix[d]]+KroneckerProduct[IdentityMatrix[d],g[[a,b]]],{a,n},{b,n}];decompose[t,Range[n],2w[[1]],2Last[w]]];
rect[s_,a_,n_]:=Join[ConstantArray[s,a],ConstantArray[0,n-a]];
hat[l_,a_]:=Table[If[k<=Length[l],l[[k]],1-k],{k,2a}];
rVal[l_,a_,z_]:=With[{A=hat[l,a]},Product[With[{b=2a-k+1},gam[z+(A[[k]]-A[[b]]+1)/2]gam[z-(A[[k]]-A[[b]]+1)/2+1]/(gam[z+(A[[k]]+A[[b]]+1)/2+2a-k]gam[z-(A[[k]]+A[[b]]+1)/2-2a+k+1])],{k,a}]];
R[s_,a_,n_,z_]:=Sum[rVal[d[[1]],a,z]d[[2]],{d,tensorDec[rect[s,a,n]]}];
perm[d_]:=Table[Boole[i==(Mod[j-1,d])d+Quotient[j-1,d]+1],{i,d^2},{j,d^2}];
rVal0[l_,a_]:=With[{A=hat[l,a]},Limit[Product[With[{b=2a-k+1},Gamma[z+(A[[k]]-A[[b]]+1)/2]Gamma[z-(A[[k]]-A[[b]]+1)/2+1]/(Gamma[z+(A[[k]]+A[[b]]+1)/2+2a-k]Gamma[z-(A[[k]]+A[[b]]+1)/2-2a+k+1])],{k,a}],z->0]];
hVal[l_,a_]:=With[{A=hat[l,a]},-2Sum[PolyGamma[(A[[k]]-A[[2a-k+1]]+1)/2]-PolyGamma[(A[[k]]+A[[2a-k+1]]+1)/2+2a-k],{k,a}]//FullSimplify];
cases = {{1, 1, 2}, {2, 1, 2}, {3, 1, 2}, {1, 1, 3}, {2, 1, 3}, {1, 2, 3}, {2, 2, 3}, {1, 2, 4}};   (* columns s, rows a, gl(n) *)
caseText = "s x a rectangles in gl(n), {s, a, n} = " <> StringRiffle[ToString /@ cases, ", "];
overCases[f_] := And @@ Flatten[f @@@ cases];
report["J^c_b J^a_c = (s-a) J^a_b + s a delta^a_b", overCases[Function[{s, a, n}, With[{g = J[rect[s, a, n]]},
     Table[Sum[g[[e, b]] . g[[f, e]], {e, n}] === (s - a) g[[f, b]] + s a Boole[f == b] IdentityMatrix[Length[g[[1, 1]]]], {f, n}, {b, n}]]]], caseText];
report["[C_2, JJ^k] = 4 JJ^(k+1) - 4 (s-a) JJ^k for the basis built from J - J~ and J + J~, k = 1, 2", overCases[Function[{s, a, n},
    Module[{g = J[rect[s, a, n]], i, tot, dif, c, jj}, i = IdentityMatrix[Length[g[[1, 1]]]];
     tot = Table[KroneckerProduct[g[[p, q]], i] + KroneckerProduct[i, g[[p, q]]], {p, n}, {q, n}];
     dif = Table[KroneckerProduct[g[[p, q]], i] - KroneckerProduct[i, g[[p, q]]], {p, n}, {q, n}]; c = casimirs[tot, Range[n]][[2]];
     jj[1] = dif; Do[jj[k] = Table[Sum[jj[k - 1][[e, q]] . tot[[p, e]], {e, n}], {p, n}, {q, n}], {k, 2, 3}];
     Table[zeroQ[c . jj[k][[p, q]] - jj[k][[p, q]] . c - 4 jj[k + 1][[p, q]] + 4 (s - a) jj[k][[p, q]]], {k, 2}, {p, n}, {q, n}]]]]];
report["L(z1) L(z2) R(z2-z1) = R(z2-z1) L(z2) L(z1) with R as a product of gamma functions", overCases[Function[{s, a, n},
    Module[{w = rect[s, a, n], d, g, z1 = 2/7, z2 = 13/5, l1, l2, r}, d = dim[w]; g = J[w]; r = R[s, a, n, z2 - z1];
     l1 = Table[KroneckerProduct[If[p == q, z1, 0] IdentityMatrix[d] + g[[q, p]], IdentityMatrix[d]], {p, n}, {q, n}];
     l2 = Table[KroneckerProduct[IdentityMatrix[d], If[p == q, z2, 0] IdentityMatrix[d] + g[[q, p]]], {p, n}, {q, n}];
     Table[zeroQ[Sum[l1[[p, e]] . l2[[e, q]], {e, n}] . r - r . Sum[l2[[p, e]] . l1[[e, q]], {e, n}]], {p, n}, {q, n}]]]]];
report["Yang-Baxter equation for three equal representations, dimensions 2 and 3", And @@ (Function[{s, a, n}, Module[{d = dim[rect[s, a, n]], i, p23, r12, r13, r23},
       i = IdentityMatrix[d]; p23 = KroneckerProduct[i, perm[d]]; r12 = KroneckerProduct[R[s, a, n, 2/7], i]; r23 = KroneckerProduct[i, R[s, a, n, 3/5]];
       r13 = p23 . KroneckerProduct[R[s, a, n, 31/35], i] . p23; zeroQ[r12 . r13 . r23 - r23 . r13 . r12]]] @@@ {{1, 1, 2}, {2, 1, 2}, {1, 1, 3}, {1, 2, 3}})];
report["unitarity R(z) R(-z) = 1", overCases[Function[{s, a, n}, R[s, a, n, 2/7] . R[s, a, n, -2/7] === IdentityMatrix[dim[rect[s, a, n]]^2]]]];
report["R(0) = P", overCases[Function[{s, a, n}, Sum[rVal0[y[[1]], a] y[[2]], {y, tensorDec[rect[s, a, n]]}] === perm[dim[rect[s, a, n]]]]]];
signs[f_] := overCases[Function[{s, a, n}, With[{A = hat[#[[1]], a]}, rVal0[#[[1]], a] === f[s, a, A]] & /@ tensorDec[rect[s, a, n]]]];
report["P = Product (-1)^((A_k-A_kbar-1)/2 - s - a + k)", signs[Function[{s, a, A}, Product[(-1)^((A[[k]] - A[[2 a - k + 1]] - 1)/2 - s - a + k), {k, a}]]],
  "without the constant, as printed: " <> ToString[signs[Function[{s, a, A}, Product[(-1)^((A[[k]] - A[[2 a - k + 1]])/2), {k, a}]]]]];
report["Hamiltonian density in terms of digamma functions = -d/dz log R(z) at z = 0", overCases[Function[{s, a, n}, Module[{t, l, f},
      (* on each multiplet, from the ratio of gamma functions near z = 0 *)
      Table[l = hat[y[[1]], a]; f[t_] := Product[With[{b = 2 a - k + 1}, Gamma[t + (l[[k]] - l[[b]] + 1)/2] Gamma[t - (l[[k]] - l[[b]] + 1)/2 + 1]/
            (Gamma[t + (l[[k]] + l[[b]] + 1)/2 + 2 a - k] Gamma[t - (l[[k]] + l[[b]] + 1)/2 - 2 a + k + 1])], {k, a}];
        With[{e = N[10^-20, 80]}, Abs[-(Log[f[e]/f[-e]])/(2 e) - hVal[y[[1]], a]] < 10^-30], {y, tensorDec[rect[s, a, n]]}]]]]];
report["gl(2): H = 2 h(2s) - 2 h(J) in terms of harmonic numbers", And @@ Flatten[Table[Table[With[{j = (y[[1, 1]] - y[[1, 2]] - 1)/2},
       hVal[y[[1]], 1] === 2 HarmonicNumber[s] - 2 HarmonicNumber[j]], {y, tensorDec[{s, 0}]}], {s, 4}]]];
c2[w_] := casimirValue[shifted[w], 2];
moves[w_] := Select[Flatten[Table[w + UnitVector[Length[w], i] - UnitVector[Length[w], j], {i, Length[w]}, {j, DeleteCases[Range[Length[w]], i]}], 1], OrderedQ[Reverse[#]] &];
report["Appendix C: ratios of eigenvalues of P R(z) are (delta+z)/(delta-z) with delta = (C_2(lambda)-C_2(mu))/4", overCases[Function[{s, a, n},
    Module[{ds = tensorDec[rect[s, a, n]][[All, 1]], ws, z = 2/7}, ws = # + Range[n] - 1 & /@ ds;
     Flatten[Table[If[MemberQ[moves[ws[[i]]], ws[[j]]], With[{del = (c2[ws[[i]]] - c2[ws[[j]]])/4},
          rVal0[ds[[i]], a] rVal[ds[[i]], a, z]/(rVal0[ds[[j]], a] rVal[ds[[j]], a, z]) == (del + z)/(del - z)], {}], {i, Length[ds]}, {j, Length[ds]}]]]]]];
report["the eigenvalues depend on the Young diagram only, not on n (s = 1, 2; a = 1, 2; n = 2, 3, 4)", And @@ Flatten[Table[
     With[{vals = Table[Association[(Select[#[[1]] + Range[Length[#[[1]]]] - 1, # > 0 &] -> hVal[#[[1]], c[[2]]]) & /@ tensorDec[rect[c[[1]], c[[2]], n]]], {n, c[[3]]}]},
      Table[And @@ (vals[[i]][#] === vals[[-1]][#] & /@ Keys[vals[[i]]]), {i, Length[vals] - 1}]], {c, {{1, 1, {2, 3, 4}}, {2, 1, {2, 3}}, {1, 2, {3, 4}}}}]]];
ham[s_,a_,n_,len_,x_]:=Module[{w=rect[s,a,n],d,h2,tw,cyc,site},d=dim[w];h2=Sum[hVal[y[[1]],a]y[[2]],{y,tensorDec[w]}];
 tw=DiagonalMatrix[Table[Product[x[[b]]^(2 J[w][[b,b,i,i]]),{b,n}],{i,d}]];
 cyc=Table[Boole[IntegerDigits[i-1,d,len]===RotateLeft[IntegerDigits[j-1,d,len]]],{i,d^len},{j,d^len}];
 Module[{h=KroneckerProduct[h2,IdentityMatrix[d^(len-2)]],t=KroneckerProduct[IdentityMatrix[d^(len-1)],tw],tot,cur},
  cur=h;tot=h;Do[cur=Transpose[cyc].cur.cyc;If[k<len-1,tot+=cur],{k,len-1}];
  (* cur acts on sites (L,1) or its cyclic image *) tot+t.cur.Inverse[t]]];
commuting[sg_] := And @@ Flatten[Table[Module[{h = ham[Sequence @@ c, xs[c[[3]]]^sg]}, Table[zeroQ[h . # - # . h] &@qA[rect @@ c[[;; 3]], st, c[[4]], xs[c[[3]]], 3/7],
      {st, proper[c[[3]]]}]], {c, Join[{{1, 1, 2, 3}, {2, 1, 2, 2}, {2, 1, 2, 3}, {3, 1, 2, 2}, {1, 1, 3, 2}, {1, 2, 3, 2}, {2, 1, 3, 2}}, If[lmax > 2, {{1, 1, 3, 3}, {1, 2, 3, 3}}, {}]]}]];
report["the twisted Hamiltonian commutes with all Q-operators", commuting[1], "with the opposite twist: " <> ToString[commuting[-1]]];

(* ===================================================================== *)
section["5. Bethe equations and energies (Sections 2.6 and 3.4), real twists"];
prec=60; ang[2]={7/10,-7/10}; ang[3]={7/10,-1/5,-1/2};
xn[n_]:=xn[n]=Exp[I N[ang[n],prec]/2];
solve[w_,len_]:=solve[w,len]=Module[{n=Length[w],x,sets,deg,pts,mix,vals,vecs,inv,wt,blocks,tbl,g=J[w],l=shifted[w]},x=xn[n];sets=Select[Subsets[Range[n]],0<Length[#]<n&];
 deg[s_]:=With[{q=n-Length[s]},len Sum[w[[k]]-w[[n-q+k]],{k,q}]];
 tbl=Association[Table[s->Table[qA[w,s,len,x,k+1/3],{k,0,deg[s]}],{s,sets}]];
 SeedRandom[5]; mix = Sum[RandomInteger[{1, 99}] tbl[s][[1]]/50 + RandomInteger[{1, 99}] tbl[s][[2]]/70, {s, sets}];
 wt=Table[Total[Table[Diagonal[g[[b,b]]][[i]],{i,1+IntegerDigits[j-1,dim[w],len]}]],{j,dim[w]^len},{b,n}];
 blocks=Values[PositionIndex[wt]];
 Flatten[Table[vecs=Transpose[Eigenvectors[mix[[b,b]]]];inv=Inverse[vecs];
  Module[{diag},diag[a_]:=Module[{r=inv.a[[b,b]].vecs},off=Max[off,Max[Abs[Flatten[{r-DiagonalMatrix[Diagonal[r]]}]]]];Diagonal[r]];
   Module[{t=Association[Table[s->Transpose[diag/@tbl[s]],{s,sets}]],h=If[len>1&&rectQ[w],diag[hamN[w,len]],0 b]},
    Table[{h[[i]],Association[Table[s->Expand[InterpolatingPolynomial[Transpose[{Range[0,deg[s]]+1/3,t[s][[i]]}],zz]],{s,sets}]]},{i,Length[b]}]]],{b,blocks}],1]];
off=0; rectQ[w_]:=Length[Union[w]]==2&&Last[w]==0;
hamN[w_,len_]:=ham[w[[1]],Count[w,_?(#>0&)],Length[w],len,xn[Length[w]]];
roots[p_]:=Module[{q=Chop[p,10^-30]},If[FreeQ[q,zz],{},zz/.NSolve[q==0,zz,WorkingPrecision->40]]];
bethe[w_, len_] := Module[{n = Length[w], l = shifted[w], data, res = 0, enDev = 0, skipped = 0, a = ang[Length[w]]}, data = solve[w, len];
   Do[Do[Module[{e = 0, rt}, rt[k_] := If[k == 0 || k == n, {}, roots[st[[2]][Sort[path[[;; k]]]]]];
       Do[Module[{here = rt[i], below = rt[i - 1], above = rt[i + 1], q = n - i, u1, u2}, u1 = here - (q - 1)/2 - l[[q + 1]] - 1/2; u2 = here - (q - 1)/2 - l[[q]] + 1/2;
          (* singular solutions, where a factor of the Bethe equations vanishes, are counted and skipped *)
          Do[If[Min[Abs[Join[{u1[[k]], u2[[k]]}, here[[k]] - below - 1/2, here[[k]] - below + 1/2, here[[k]] - above - 1/2, here[[k]] - above + 1/2,
                 here[[k]] - Delete[here, k] - 1]]] < 10^-10, skipped++; Continue[]]; res = Max[res, Abs[Exp[I (a[[path[[i + 1]]]] - a[[path[[i]]]])] (u1[[k]]/u2[[k]])^len - Times @@ ((here[[k]] - below - 1/2)/(here[[k]] - below + 1/2)) *
                 Times @@ ((# + 1)/(# - 1) & /@ (here[[k]] - Delete[here, k])) Times @@ ((here[[k]] - above - 1/2)/(here[[k]] - above + 1/2))]], {k, Length[here]}];
          If[rectQ[w], e += Total[1/u1 - 1/u2]]], {i, n - 1}];
       If[rectQ[w], enDev = Max[enDev, Abs[e - st[[1]]]]]], {st, data}], {path, Permutations[Range[n]]}];
   {Length[data], res, enDev, skipped/Length[Permutations[Range[n]]]}];
chains = Join[{{{1, 0}, 4}, {{2, 0}, 3}, {{3, 0}, 2}, {{3, 1}, 2}, {{1, 0, 0}, 3}, {{1, 1, 0}, 2}, {{2, 0, 0}, 2}, {{2, 1, 0}, 2}}, If[lmax > 2, {{{1, 1, 0}, 3}}, {}]];
found = bethe @@@ chains;
report["all Q-operators and the Hamiltonian have common eigenvectors", off < 10^-20,
  StringRiffle[MapThread[ToString[#1[[1]]] <> " L=" <> ToString[#1[[2]]] <> ": " <> ToString[#2[[1]]] <> " states" &, {chains, found}], ", "]];
Do[report["Bethe equations for all " <> ToString[n!] <> " paths, gl(" <> ToString[n] <> ")", Max[Pick[found[[All, 2]], Length[#[[1]]] == n & /@ chains]] < 10^-12,
  "equations at singular roots, skipped (per path): " <> ToString[Total[Pick[found[[All, 4]], Length[#[[1]]] == n & /@ chains]]]], {n, 2, 3}];
report["energy formula = eigenvalues of the Hamiltonian, rectangular diagrams, all paths", Max[found[[All, 3]]] < 10^-15];

(* ===================================================================== *)
section["6. The program printed in Appendix B"];
End[];
Begin["Paper11123600`"];
(* copied from the paper; the only change is 2 i -> 2 I in the function QQ *)
ps[rep_]:=ps[rep]=Block[{res=(Prepend[rep,#]&/@(Tuples[Table[Range[rep[[1,i+1]],rep[[1,i]]],{i,1,Length[rep[[1]]]-1}]]))},If[Length[res[[1,1]]]==1,Reverse@Sort@res,Reverse@Sort@Flatten[ps/@res,1]]];
dim[rep_]:=dim[rep]=Length[ps[{rep}]];
J0[k_][pat_]:=J0[k][pat]=Sum[pat[[k,i]],{i,1,k}]-Sum[pat[[k-1,i]],{i,1,k-1}];
Jp[k_][pat_]:=Jp[k][pat]=-Sum[Product[pat[[k,i]]-i-pat[[k+1,j]]+j,{j,Range[k+1]}]/Product[pat[[k,i]]-i-pat[[k,j]]+j,{j,Complement[Range[k],{i}]}]v[ReplacePart[pat,{k,i} -> pat[[k,i]]+1]] ,{i,1,k}];
Jm[k_][pat_]:=Jm[k][pat]=Sum[Product[pat[[k,i]]-i-pat[[k-1,j]]+j,{j,Range[k-1]}]/Product[pat[[k,i]]-i-pat[[k,j]]+j,{j,Complement[Range[k],{i}]}]v[ReplacePart[pat,{k,i} -> pat[[k,i]]-1]] ,{i,1,k}];
JJ[k_,l_,rep_]:=JJ[k,l,rep]=Which[k==l,DiagonalMatrix[J0[k]/@ps[{rep}]],l==k+1,Transpose[Table[Coefficient[Jp[k][ps[{rep}][[i]]],v[#]]&/@ps[{rep}],{i,1,Length[ps[{rep}]]}]],l==k-1,Transpose[Table[Coefficient[Jm[l][ps[{rep}][[i]]],v[#] ]&/@ps[{rep}],{i,1,Length[ps[{rep}]]}]],l>k+1,JJ[k,k+1,rep].JJ[k+1,l,rep]-JJ[k+1,l,rep].JJ[k,k+1,rep],l<k-1,JJ[k,k-1,rep].JJ[k-1,l,rep]-JJ[k-1,l,rep].JJ[k,k-1,rep]];
CC[k_,set_,rep_]:=CC[k,set,rep]=Sum[Dot[Sequence@@Table[JJ[j[i+1],j[i],rep],{i,1,k}]]/.j[k+1] -> j[1],Evaluate[Sequence@@Array[{j[#],set}&,k]]];
CCDiag[k_,set_,rep_]:=CCDiag[k,set,rep]=Diagonal[Inverse[Transpose[Eigenvectors[CC[Length[set],set,rep]]]].CC[k,set,rep].Transpose[Eigenvectors[CC[Length[set],set,rep]]]]
CasimirOfL[p_,k_]:=Sum[Product[(1+1/(l[i]-l[j])),{j,Complement[Range[p],{i}]}]Power[l[i],k],{i,1,p}];
CHS[z_,set_,rep_]:=Block[{n=Length[rep],p=Length[set]},If[p>0,(Transpose[Eigenvectors[CC[p,set,rep]]].DiagonalMatrix[Product[(Gamma[z-l[i1]-(p)/2+1]/.(Table[(NSolve[Table[CasimirOfL[p,i2]==CCDiag[i2,set,rep][[i4]],{i2,1,p}],Table[l[i3],{i3,1,p}]][[1]]),{i4,1,Length[CC[1,set,rep]]}]//Rationalize)),{i1,1,p}]/Product[Gamma[z-(rep[[i5]]-i5+1)-p/2+1],{i5,1,n}]Product[Gamma[z-rep[[n]]-(-i6+1)-p/2+1],{i6,p+1,n}]//FunctionExpand].Inverse[Transpose[Eigenvectors[CC[p,set,rep]]]]//Expand),Product[Gamma[z-rep[[n]]-(-i1+1)+1]/Gamma[z-(rep[[i1]]-i1+1)+1],{i1,1,n}]IdentityMatrix[dim[rep]]//FunctionExpand]];
expp[set_,rep_][A_]:=Block[{n=Length[rep],m=rep[[1]],t},t=Flatten[Tuples[Tuples[{Complement[Range[n],set],set}],#]&/@Range[1,m],1];Total[KroneckerProduct@@@({Dot@@(JJ[Sequence@@#,rep]&/@#),Power[-1,Length[#]]/Factorial[Length[#]]D[A,Sequence@@#]&@(x[Sequence@@Reverse[#]]&/@#)}&/@t)]+KroneckerProduct[IdentityMatrix[dim[rep]],A]];
expl[set_,rep_]:=Block[{n=Length[rep],m=rep[[1]],t},t=Tuples[{set,Complement[Range[n],set]}];Dot@@((IdentityMatrix[dim[rep]]+Sum[Power[x[Sequence@@#],i]/i!Dot[Sequence@@ConstantArray[JJ[Sequence@@#,rep],i]],{i,1,m}])&/@t)];
Lax[z_,set_,rep_][A_]:=Block[{n=Length[rep],p=Length[set]},If[0<p<n,((KroneckerProduct[expl[set,rep].(CHS[z,Complement[Range[n],set],rep]//N//ExpandAll//Chop//Rationalize//FunctionExpand),IdentityMatrix[Length[A]]]//ArrayFlatten).(expp[set,rep][A])//FunctionExpand//Simplify//Expand),CHS[z,Complement[Range[n],set],rep]]];
Q[L_,z_,set_,rep_]:=Block[{a,p=Length[set],n=Length[rep]},If[0<p<n,a=(Nest[ArrayFlatten[Lax[z,set,rep][#]]&,{{Product[Power[x[i1,i2],nn[i1,i2]],{i1,set},{i2,Complement[Range[Length[rep]],set]}]}},L]/Product[Power[x[i1,i2],nn[i1,i2]],{i1,set},{i2,Complement[Range[Length[rep]],set]}]//Expand)/.Power[x[i1_,i2_],i_.] :>0//Expand,a=If[L>1,KroneckerProduct[Sequence@@ConstantArray[Lax[z,set,rep][ {1}],L]],Lax[z,set,rep][{1}]]];Exp[I (z-Last[rep])Sum[ph[i],{i,set}]]a/.{Power[nn[j_,i_],k_.]:> -(-1+Exp[I (ph[i]-ph[j])]) HurwitzLerchPhi[Exp[I (ph[i]-ph[j])],-k,0]}]
comm[L_,set1_,set2_,rep_]:=Q[L,z1,set1,rep].Q[L,z2,set2,rep]-Q[L,z2,set2,rep].Q[L,z1,set1,rep]//Simplify;
QQ[L_,set_,i1_,i2_,rep_]:=Q[L,z+1/2,Union[set,{i1}],rep].Q[L,z-1/2,Union[set,{i2}],rep]-Q[L,z-1/2,Union[set,{i1}],rep].Q[L,z+1/2,Union[set,{i2}],rep]-2 I Sin[1/2 (ph[i1]-ph[i2])]Q[L,z,Union[set,{i1},{i2}],rep].Q[L,z,set,rep]//Simplify;
End[];
Begin["Check11123600`"];
paperTwist = Table[Paper11123600`ph[a] -> -2 I Log[xs[3][[a]]], {a, 3}];
report["its generators satisfy the gl(3) relations, representations {2,0,0} and {2,1,0}", And @@ Flatten[Table[With[{j = Paper11123600`JJ[#1, #2, r] &},
      j[a, b] . j[c, d] - j[c, d] . j[a, b] === If[b == c, j[a, d], 0 j[1, 1]] - If[a == d, j[c, b], 0 j[1, 1]]], {r, {{2, 0, 0}, {2, 1, 0}}}, {a, 3}, {b, 3}, {c, 3}, {d, 3}]]];
paperQ[len_, s_, w_, z_] := N[Paper11123600`Q[len, z, s, w] /. {Paper11123600`ph[a_] :> (Paper11123600`ph[a] /. {Paper11123600`ph[1] -> 7/10 + I/9, Paper11123600`ph[2] -> -1/5 + I/3, Paper11123600`ph[3] -> -1/2 + I/2})}, 30];
small[a_] := Max[Abs[Flatten[a]]] < 10^-12;
report["its Q-operators commute, spin-1 chain with L = 2", small[paperQ[2, {1}, {2, 0}, 2/5] . paperQ[2, {2}, {2, 0}, 9/7] - paperQ[2, {2}, {2, 0}, 9/7] . paperQ[2, {1}, {2, 0}, 2/5]]];
report["its function QQ gives zero, {1,1,0}, L = 2, as in the example of the paper", TrueQ[Union[Flatten[{Paper11123600`QQ[2, {1}, 2, 3, {1, 1, 0}]}]] === {0}]];
myQ[len_, s_, w_, z_] := With[{q = Length[w] - Length[s], x = Exp[I {7/10 + I/9, -1/5 + I/3, -1/2 + I/2}/2][[;; Length[w]]]}, N[qA[w, s, len, x, z], 30] Times @@ (x[[s]]^(2 z)) *
    (* normalization of the program: footnote of Section 2.6, times Gamma(z-q/2-l_k+1) for k <= q *)
    Product[gam[z + i - q/2 - Last[w]]/gam[z - shifted[w][[i]] - q/2 + 1], {i, q + 1, Length[w]}]^len];
report["its Q-operators have the same traces of powers as those used above", And @@ Flatten[Table[Module[{a = paperQ[c[[2]], s, c[[1]], 2/5], b = myQ[c[[2]], s, c[[1]], 2/5]},
      Table[Abs[Tr[MatrixPower[a, k]] - Tr[MatrixPower[b, k]]] < 10^-12 Abs[Tr[MatrixPower[b, k]]], {k, 3}]], {c, {{{2, 0}, 2}, {{1, 1, 0}, 2}}}, {s, proper[Length[c[[1]]]]}]]];

Print["\nSummary: ", passed, " passed, ", failed, " failed   (", Round[AbsoluteTime[] - start], " s)"];
End[];
If[Global`runAsScript, Exit[If[Check11123600`failed == 0, 0, 1]]];
