(* ::Package:: *)
(* SPDX-License-Identifier: MIT -- Copyright (c) 2026 Tomasz Lukowski *)

(* =====================================================================
   Checks for arXiv:1512.04954
   L. Ferro, T. Lukowski, A. Orta, M. Parisi,
   "Towards the Amplituhedron Volume"

   Command line:  wolframscript -file check_1512.04954.wl
                  wolframscript -file check_1512.04954.wl 9
   Notebook:      Get["check_1512.04954.wl"]
                  nPoints = 9; Get["check_1512.04954.wl"]

   nPoints (6, 7, 8 or 9, default 7) is the largest number of points used for m = 4.
   ===================================================================== *)

Global`runAsScript = Length[$ScriptCommandLine] > 0 &&
  StringEndsQ[First[$ScriptCommandLine], "check_1512.04954.wl"];
If[Global`runAsScript && Length[$ScriptCommandLine] > 1,
  Global`nPoints = If[StringMatchQ[$ScriptCommandLine[[2]], DigitCharacter ..],
    ToExpression[$ScriptCommandLine[[2]]], $Failed]];
If[! ValueQ[Global`nPoints], Global`nPoints = 7];

Begin["Check151204954`"];

nmax = Global`nPoints;
If[! MemberQ[{6, 7, 8, 9}, nmax], Print["nPoints must be 6, 7, 8 or 9."];
  If[Global`runAsScript, Exit[2], Abort[]]];
start = AbsoluteTime[];
passed = 0; failed = 0;
section[t_] := Print["\n", t];
report[name_, ok_, detail_: ""] := (
  If[TrueQ[ok], passed++, failed++];
  Print[If[TrueQ[ok], "  PASS  ", "  FAIL  "], name];
  If[detail =!= "", Print["          ", detail]]);
Print["arXiv:1512.04954  -  checks"];

SeedRandom[15124954];
rnd := RandomInteger[{1, 30}]/RandomInteger[{1, 7}];
closeQ[a_, b_, eps_] := Abs[a/b - 1] < eps;
(* positive external data: rows (1, t, t^2, ...) with increasing t, times a random matrix with positive minors *)
positiveData[n_, d_] := Module[{t = Accumulate[Table[rnd/5, n]], g},
   g = Fold[Dot, IdentityMatrix[d], Table[IdentityMatrix[d] + SparseArray[{RandomChoice[{{i, i + 1}, {i + 1, i}}] -> rnd/5}, {d, d}], {2}, {i, d - 1}] // Flatten[#, 1] &];
   Table[x^p, {x, t}, {p, 0, d - 1}] . Normal[g]];
inside[z_, k_: 1] := If[k == 1, {Table[rnd, Length[z]] . z}, Transpose[positiveData[Length[z], k]] . z];     (* Y = C.Z with positive C *)
minors[z_] := Det /@ Subsets[z, {Length[z[[1]]]}];
(* brackets <Y l1 l2 ...> *)
br[y_, z_, l_List] := Det[Join[y, z[[l]]]];
br0[z_, l_List] := Det[z[[l]]];
(* R-invariant for k = 1 and any m *)
rInv[y_, z_, l_List] := br0[z, l]^(Length[l] - 1)/Product[br[y, z, Drop[RotateLeft[l, j], -1]], {j, 0, Length[l] - 1}];
bcfw2[y_, z_] := Sum[rInv[y, z, {1, i, i + 1}], {i, 2, Length[z] - 1}];
bcfw4[y_, z_] := Sum[rInv[y, z, {1, i, i + 1, j, j + 1}], {i, 2, Length[z] - 3}, {j, i + 2, Length[z] - 1}];
bcfw[y_, z_] := If[Length[z[[1]]] == 3, bcfw2[y, z], bcfw4[y, z]];

section["1. The canonical form"];
report["the test data are positive, and Y = C.Z lies inside", And @@ Flatten@Table[Min[minors[positiveData[n, d]]] > 0, {d, {3, 4, 5, 6}}, {n, d, 8}]];
report["Product d beta/beta for one simplex gives the R-invariants, m = 2 and m = 4",
  And @@ Table[Module[{z = positiveData[m + 1, m + 1], b, y, pt}, b = Array[bb, m]; y = {Prepend[b, 1] . z}; pt = Thread[b -> Table[rnd, m]];
      1/Times @@ b == rInv[y, z, Range[m + 1]] Det[Prepend[D[y[[1]], {b}] // Transpose, y[[1]]]] /. pt], {m, {2, 4}}]];
(* k = 2 *)
omega42[y_, z_] := br0[z, {1, 2, 3, 4}]^2/Product[br[y, z, Sort[Mod[{i, i + 1}, 4, 1]]], {i, 4}];
omega624[y_, z_] := br0[z, Range[6]]^4/Product[br[y, z, Sort[Mod[Range[i, i + 3], 6, 1]]], {i, 6}];
one[y_, z_, a_, l_] := Det[Prepend[z[[l]], y[[a]]]];
kermit[y_, z_, i_, j_] := (one[y, z, 1, {1, i, i + 1}] one[y, z, 2, {1, j, j + 1}] - one[y, z, 2, {1, i, i + 1}] one[y, z, 1, {1, j, j + 1}])^2/
   (br[y, z, {1, i}] br[y, z, {i, i + 1}] br[y, z, {1, i + 1}] br[y, z, {1, j}] br[y, z, {j, j + 1}] br[y, z, {1, j + 1}]);
omega52[y_, z_] := Sum[kermit[y, z, i, j], {i, 2, Length[z] - 2}, {j, i + 1, Length[z] - 1}];
report["k = 2 with n = m + k: the integral over C localizes, m = 2 and m = 4",
  And @@ Table[Module[{z = positiveData[m + 2, m + 2], y, c}, y = inside[z, 2]; c = y . Inverse[z];
      1/Det[z]^2/Product[Det[c[[All, Sort[Mod[{i, i + 1}, m + 2, 1]]]]], {i, m + 2}] === If[m == 2, omega42, omega624][y, z]], {m, {2, 4}}]];
report["k = 2, m = 2, n = 4: the same from the cell with rows (1,2,3) and (1,3,4)", Module[{z = positiveData[4, 4], y}, y = inside[z, 2]; omega52[y, z] === omega42[y, z]]];

section["2. Symmetries and Capelli equations"];
functions = {{bcfw2, 1, 2, 4}, {bcfw2, 1, 2, 5}, {bcfw4, 1, 4, 6}, {bcfw4, 1, 4, 7}, {omega42, 2, 2, 4}, {omega52, 2, 2, 5}, {omega52, 2, 2, 6}, {omega624, 2, 4, 6}};
points[k_, m_, n_] := Module[{z = positiveData[n, m + k]}, {inside[z, k], z}];
report["GL(m+k) covariance, scaling in Z_i, and GL(k) covariance in Y",
  And @@ (Function[f, Module[{o = f[[1]], k = f[[2]], m = f[[3]], n = f[[4]], y, z, g, h, lam, v}, {y, z} = points[k, m, n]; v = o[y, z];
       g = Table[rnd - 3, m + k, m + k]; h = Table[rnd, k, k] + 40 IdentityMatrix[k]; lam = Table[rnd, n];
       o[y . g, z . g] === v/Det[g]^k && o[h . y, lam z] === v/Det[h]^(m + k)]] /@ functions)];
(* mixed first derivatives from central differences with step 10^-30 at 150 digits *)
step = 10^-30;
mixed[o_, w_, k_, pairs_] := Module[{p = Length[pairs]},
   Sum[Module[{ww = N[w, 150]}, Do[ww[[pairs[[i, 1]], pairs[[i, 2]]]] += sg[[i]] step, {i, p}]; Times @@ sg o[ww[[;; k]], ww[[k + 1 ;;]]]], {sg, Tuples[{1, -1}, p]}]/(2 step)^p];
relative[terms_] := If[Total[Abs[terms]] < 10^-40, 0, Abs[Total[terms]]/Total[Abs[terms]]];
capelli[o_, w_, k_, as_, cs_] := relative@Table[Signature[p] mixed[o, w, k, Transpose[{as, cs[[p]]}]], {p, Permutations[Range[Length[as]]]}];
report["Capelli equations of order k + 1: all determinants of derivatives vanish",
  And @@ (Function[f, Module[{o = f[[1]], k = f[[2]], m = f[[3]], n = f[[4]], w, as, cs}, w = Join @@ points[k, m, n]; as = Subsets[Range[n + k], {k + 1}]; cs = Subsets[Range[m + k], {k + 1}];
       {as, cs} = If[n < 7 && k == 1, {as, cs}, {RandomSample[as, 5], RandomSample[cs, 2]}];
       And @@ Flatten@Outer[capelli[o, w, k, #1, #2] < 10^-40 &, as, cs, 1]]] /@ functions[[{1, 2, 3, 5, 6, 8}]]), "all determinants for k = 1 and n < 7, otherwise a random selection"];
report["for k = 2 the second-order determinants do not vanish", capelli[omega42, Join @@ points[2, 2, 4], 2, {1, 3}, {1, 2}] > 10^-10];
levelOne[o_, w_, k_: 1] := Module[{d = Length[w[[1]]], n = Length[w], h, v = o[w[[;; k]], w[[k + 1 ;;]]], g},
   h = Table[If[i < j, mixed[o, w, k, {{i, c}, {j, e}}], 0], {i, n}, {j, n}, {c, d}, {e, d}]; g = Table[mixed[o, w, k, {{i, c}}], {i, n}, {c, d}];
   {Table[Sum[w[[i, a]] w[[j, c]] h[[i, j, c, b]] - w[[j, a]] w[[i, c]] h[[i, j, b, c]], {i, n}, {j, i + 1, n}, {c, d}], {a, d}, {b, d}]/v, Table[w[[i, a]] g[[i, b]], {i, n}, {a, d}, {b, d}]/v}];
report["level-one Yangian generators for k = 1: J + (m+1) Y d/dY = -(m+1) delta^A_B", And @@ Table[Module[{w = Join @@ points[1, m, m + 2], j}, j = levelOne[If[m == 2, bcfw2, bcfw4], w];
     Max[Abs[j[[1]] + (m + 1) j[[2, 1]] + (m + 1) IdentityMatrix[m + 1]]] < 10^-40], {m, {2, 4}}],
  "so the generators annihilate the volume up to the trace part, as at level zero"];

section["3. The volume integral over the dual space"];
(* exact integral over the cone {s : s.Z_i > 0}: extreme rays from the facet intersections, then a triangulation of this cone *)
rays[z_] := Module[{d = Length[z[[1]]], c}, c = Table[First[NullSpace[z[[l]]]], {l, Select[Subsets[Range[Length[z]], {d - 1}], MatrixRank[z[[#]]] == d - 1 &]}];
   DeleteDuplicates[Select[Join[c, -c], Min[z . #] >= 0 &], MatrixRank[{#1, #2}] == 1 &]];
faceTriangulation[r_, facets_, {v_}] := {{v}};
faceTriangulation[r_, facets_, face_] := Module[{dim = MatrixRank[r[[face]]], sub}, If[Length[face] == dim, Return[{face}]];
   sub = Select[DeleteDuplicates[Intersection[face, #] & /@ facets], Length[#] > 0 && # =!= face && MatrixRank[r[[#]]] == dim - 1 &];
   Join @@ Table[Prepend[#, face[[1]]] & /@ faceTriangulation[r, facets, f], {f, Select[sub, FreeQ[#, face[[1]]] &]}]];
volume[y_, z_] := Module[{r = rays[z], facets}, facets = Table[Flatten[Position[r . zi, 0]], {zi, z}];
   Total[Abs[Det[r[[#]]]]/Times @@ (r[[#]] . y[[1]]) & /@ faceTriangulation[r, facets, Range[Length[r]]]]];
data[n_, m_] := Module[{z = positiveData[n, m + 1]}, {inside[z], z}];
report["s.Y > 0 on the whole integration region, for all positive data", And @@ Flatten@Table[Module[{y, z}, {y, z} = data[n, m]; Min[rays[z] . y[[1]]] > 0], {m, {2, 4}}, {n, m + 1, nmax}]];
report["m = 2: the volume equals the sum of [1 i i+1], n = 3, ..., " <> ToString[nmax + 2], And @@ Table[volume @@ # === bcfw2 @@ # &[data[n, 2]], {n, 3, nmax + 2}]];
report["m = 4: the volume equals the sum of [1 i i+1 j j+1], n = 5, ..., " <> ToString[nmax], And @@ Table[volume @@ # === bcfw4 @@ # &[data[n, 4]], {n, 5, nmax}]];
report["the volume decreases when a point is added", And @@ Table[Module[{y, z}, {y, z} = data[7, m]; y = inside[z[[;; m + 1]]];
     And @@ Table[volume[y, z[[;; n]]] > volume[y, z[[;; n + 1]]] > 0, {n, m + 1, 6}]], {m, {2, 4}}]];
report["each new theta-function removes the region with s.Z_n < 0", And @@ Table[Module[{y, z}, {y, z} = data[m + 3, m]; y = inside[z[[;; m + 1]]];
     And @@ Table[volume[y, z[[;; n]]] === volume[y, z[[;; n - 1]]] - volume[y, Append[z[[;; n - 1]], -z[[n]]]], {n, m + 2, m + 3}]], {m, {2, 4}}]];
frame[z_, m_] := z . Inverse[z[[;; m + 1]]];
report["the representation with 1/i^(m+1) and exp(i s.Y), regulated numerically (m = 2, n = 3)", Module[{y = {3, 5, 7}/2, eps = 1/10^8},
   Abs[Product[1/(eps - I yy), {yy, y}]/I^3 Times @@ y - 1] < 10^-6]];

section["4. m = 2 in detail"];
s3 = {1, s2, sth};
local[y_, z_, i_] := With[{p = Mod[i + 1, Length[z], 1]}, br0[z, {1, 2, i}] br0[z, {i - 1, i, p}]/(br[y, z, {1, 2}] br[y, z, {i - 1, i}] br[y, z, {i, p}])];
report["n = 3, by direct integration", Integrate[2/(y1 + s2 y2 + sth y3)^3, {s2, 0, Infinity}, {sth, 0, Infinity}, Assumptions -> y1 > 0 && y2 > 0 && y3 > 0] === 1/(y1 y2 y3)];
z5 = Join[IdentityMatrix[3], {{1, -1, 1}, {3, -2, 1}}]; y5 = {{17, 9, 11}}/3 + {{1, -1, 1}} + {{3, -2, 1}}/2;
report["the example Z_4 = (1,-1,1), Z_5 = (3,-2,1) is positive", Min[minors[z5]] > 0 && y5[[1]] . {0, 0, 1} > 0];
direct[n_] := Module[{g = Rationalize[y5[[1]]], lo, hi}, (* region in s3 for given s2: s3 > max(0, s2 - 1, 2 s2 - 3) *)
   lo[4] = {{0, 1, 0}, {1, Infinity, s2 - 1}}; lo[5] = {{0, 1, 0}, {1, 2, s2 - 1}, {2, Infinity, 2 s2 - 3}};
   Sum[Integrate[1/(g[[3]] (g[[1]] + s2 g[[2]] + r[[3]] g[[3]])^2), {s2, r[[1]], r[[2]]}], {r, lo[n]}]];
report["n = 4 and n = 5 of the example, by direct integration", And @@ Table[direct[n] === bcfw2[y5, z5[[;; n]]] === volume[y5, z5[[;; n]]], {n, 4, 5}]];
report["the local triangulation {3} + {4} + ... + {n}", And @@ Table[Module[{y, z}, {y, z} = data[n, 2]; Sum[local[y, z, i], {i, 3, n}] === bcfw2[y, z]], {n, 4, nmax + 1}]];
wedge[y_, z_, n_] := volume[y, {z[[1]], z[[n - 1]], -z[[n]]}];
report["the removed region is the wedge between the lines n - 1 and n", And @@ Table[Module[{y, z, pts}, {y, z} = data[n, 2]; z = frame[z, 2];
     Sort[Normalize[#, Total@*Abs] & /@ rays[Append[z[[;; n - 1]], -z[[n]]]]] === Sort[Normalize[#, Total@*Abs] & /@ rays[{z[[1]], z[[n - 1]], -z[[n]]}]]], {n, 4, nmax + 1}]];
outsideWedge[z_, n_] := Module[{y = inside[z[[;; n]]]}, While[Min[rays[{z[[1]], z[[n - 1]], -z[[n]]}] . y[[1]]] <= 0, y = inside[z[[{1, 2, n - 1}]]]]; y];
report["2 times the wedge integral of (s.Y)^(-3) is -[1 n-1 n]", And @@ Table[Module[{z = positiveData[n, 3], y}, y = outsideWedge[z, n]; wedge[y, z, n] === -rInv[y, z, {1, n - 1, n}]], {n, 4, nmax + 1}] &&
   Module[{y = {{17, 9, 3}}/2}, 2 Integrate[1/(2 y[[1, 3]]) (1/(y[[1, 1]] + s2 y[[1, 2]])^2 - 1/(y[[1, 1]] + s2 y[[1, 2]] + (s2 - 1) y[[1, 3]])^2), {s2, 1, Infinity}] === -rInv[y, z5, {1, 3, 4}]],
  "the paper's formula for this integral leaves out the factor 2 = m!"];

section["5. m = 4 in detail"];
report["n = 5, by direct integration", Module[{y = Table[rnd, 5], v = 24/(q0 + s q1)^5, a}, 24 Fold[Function[{f, c}, f/c], 1, Rest[y]]/(4 3 2 1 y[[1]]) === 1/Times @@ y &&
    bcfw4[{y}, IdentityMatrix[5]] === 1/Times @@ y]];
z6 = Append[IdentityMatrix[5], {1, -1, 1, -1, 1}]; y6 = {13, 11, 7, 4, 9}/2;
report["the example Z_6 = (1,-1,1,-1,1) is positive", Min[minors[z6]] > 0];
(* sums of c (linear form)^(-p) are stored as {c, form, p}; integration over one variable stays in this class *)
primitive[terms_, v_, lo_, hi_] := Join @@ (Function[q, Module[{c = q[[1]]/((1 - q[[3]]) Coefficient[q[[2]], v]), p = q[[3]] - 1},
       Join[If[hi === Infinity, {}, {{c, Expand[q[[2]] /. v -> hi], p}}], {{-c, Expand[q[[2]] /. v -> lo], p}}]]] /@ terms);
a6 = 1 + sth + s5; form0 = {{24, {1, s2, sth, s4, s5} . y6, 5}};
region[lims2_, lims4_] := Total[#[[1]]/#[[2]]^#[[3]] & /@ primitive[primitive[primitive[primitive[form0, s4, ##] & @@ lims4, s2, ##] & @@ lims2, s5, 0, Infinity], sth, 0, Infinity]];
values = {region[{0, Infinity}, {0, Infinity}], -region[{0, Infinity}, {a6 - s2, Infinity}], region[{a6, Infinity}, {a6 - s2, 0}], region[{0, a6}, {0, a6 - s2}]};
report["n = 6: the integral with the printed limits is the volume", values[[4]] === volume[{y6}, z6] && volume[{y6}, z6] === bcfw4[{y6}, z6], N[values[[4]], 10]];
report["the three printed regions give [12345], [12356] and [13456] separately", And @@ MapThread[#1 === rInv[{y6}, z6, #2] &, {values[[;; 3]], {{1, 2, 3, 4, 5}, {1, 2, 3, 5, 6}, {1, 3, 4, 5, 6}}}]];
report["for m = 4 the removed region is no longer one simplex", Module[{z = positiveData[7, 5]}, Length[rays[Append[z[[;; 5]], -z[[6]]]]] > 5]];

section["6. The i epsilon form and general theta-functions"];
(* integral over the real line of 1/Product(a + b.t + i e), variable by variable, closing the contour in the upper half-plane *)
residues[forms_, 0] := 1/Times @@ forms[[All, 1]];
residues[forms_, p_] := 2 Pi I Sum[With[{b = forms[[i, 2, 1]]}, If[b forms[[i, 3]] < 0,
      1/b residues[Table[With[{r = forms[[j, 2, 1]]/b}, {forms[[j, 1]] - r forms[[i, 1]], Rest[forms[[j, 2]] - r forms[[i, 2]]], forms[[j, 3]] - r forms[[i, 3]]}], {j, Delete[Range[Length[forms]], i]}], p - 1], 0]], {i, Length[forms]}];
iEpsilon[y_, z_] := Module[{d = Length[z[[1]]], n = Length[z], inv, p}, p = n - d; inv = Inverse[z[[;; d]]];
   residues[Join[Table[{(y[[1]] . inv)[[i]], -(z[[d + 1 ;;]] . inv)[[All, i]], rnd}, {i, d}], Table[{0, UnitVector[p, j], rnd}, {j, p}]], p]/Abs[Det[z[[;; d]]]]/(-2 Pi I)^p];
report["the integral over c with all c_i + i eps_i, including the prefactor, m = 2 and m = 4", And @@ Table[Module[{y, z}, {y, z} = data[n[[1]], n[[2]]]; Simplify[iEpsilon[y, z]] === bcfw[y, z]], {n, {{4, 2}, {5, 2}, {6, 2}, {6, 4}, {7, 4}}}]];
sector[y_, z_, sg_] := volume[y, sg z];
report["other combinations of theta(+-s.Z_i) also satisfy the Capelli equations", Module[{z = positiveData[4, 3], y, f}, y = outsideWedge[z, 4]; f[yy_, zz_] := rInv[yy, zz, {1, 3, 4}];
    f[y, z] === -sector[y, z, {1, 1, 1, -1}] && And @@ Flatten@Outer[capelli[f, Join[y, z], 1, #1, #2] < 10^-40 &, Subsets[Range[5], {2}], Subsets[Range[3], {2}], 1]]];

section["7. The deformed volume"];
(* m! * integral of (s.Y)^(-m-1) Product (s.Z_i)^alpha_i with Sum alpha_i = 0, for m = 1, where the region is 0 < s < infinity or shorter *)
alpha = {1/7, -2/9, 3/11, 0}; alpha[[4]] = -Total[alpha];
deformed[al_][y_, z_] := Module[{sols, lo, hi, f, d1 = z[[1]], dn = z[[-1]]}, (* rays of the cone, parametrised by r1 + x r2 *)
   lo = {-d1[[2]], d1[[1]]}; hi = {dn[[2]], -dn[[1]]}; lo = lo Sign[lo . dn]; hi = hi Sign[hi . d1];
   Abs[Det[{lo, hi}]] NIntegrate[((lo + x/(1 - x) hi) . y[[1]])^-2 Product[((lo + x/(1 - x) hi) . z[[i]])^al[[i]], {i, Length[z]}]/(1 - x)^2, {x, 0, 1}, Method -> "DoubleExponential", WorkingPrecision -> 50, PrecisionGoal -> 32, MaxRecursion -> 20]];
exact14 = {{1, 1}, {1, 2}, {1, 4}, {1, 7}}; z14 = N[exact14, 60]; weights = {{2, 3, 5, 7}/3}; y14 = weights . z14;
report["the limit alpha -> 0 is smooth and gives the volume", Module[{v = deformed[{0, 0, 0, 0}][y14, z14], d = deformed[alpha #][y14, z14] & /@ {10^-6, 10^-7}},
   closeQ[v, volume[weights . exact14, exact14], 10^-30] && closeQ[(d[[1]] - v)/(d[[2]] - v), 10, 10^-4]]];
report["two points, m = 1: Gamma(1+a) Gamma(1-a) y1^(-1-a) y2^(-1+a)", closeQ[deformed[{1/5, -1/5}][{{3, 2}}, IdentityMatrix[2]], Pi/5/Sin[Pi/5] 3^(-6/5) 2^(-4/5), 10^-30]];
report["GL(m+1) covariance and the deformed scaling lambda_i^alpha_i", Module[{lam = {2, 3, 1/2, 5}, g = {{3, 1}, {1, 2}}, v = deformed[alpha][y14, z14]},
   closeQ[deformed[alpha][y14, lam z14], v Times @@ (lam^alpha), 10^-28] && closeQ[deformed[alpha][y14 . g, z14 . g], v/5, 10^-28] && closeQ[deformed[alpha][3 y14, z14], v/9, 10^-28]]];
w14 = Join[y14, z14]; hd = 10^-9;
diff[pairs_] := Sum[Module[{ww = w14}, Do[ww[[pairs[[i, 1]], pairs[[i, 2]]]] += sg[[i]] hd, {i, Length[pairs]}]; Times @@ sg deformed[alpha][ww[[;; 1]], ww[[2 ;;]]]], {sg, Tuples[{1, -1}, Length[pairs]]}]/(2 hd)^Length[pairs];
hess = Table[If[i < j, diff[{{i, c}, {j, e}}], 0], {i, 5}, {j, 5}, {c, 2}, {e, 2}]; grad = Table[diff[{{i, c}}], {i, 5}, {c, 2}]; v14 = deformed[alpha][y14, z14];
report["the deformed volume satisfies the Capelli equations", Max[Table[If[i < j, relative[{hess[[i, j, 1, 2]], -hess[[i, j, 2, 1]]}], 0], {i, 5}, {j, 5}]] < 10^-13];
report["level-one generators with inhomogeneities v_a = Sum_(b<a) alpha_b - Sum_(b>a) alpha_b", Module[{al = Prepend[alpha, -2], inh}, inh = Table[Total[al[[;; a - 1]]] - Total[al[[a + 1 ;;]]], {a, 5}];
   Max[Abs[Table[Sum[w14[[i, a]] w14[[j, c]] hess[[i, j, c, b]] - w14[[j, a]] w14[[i, c]] hess[[i, j, b, c]], {i, 5}, {j, i + 1, 5}, {c, 2}] + Sum[inh[[i]] w14[[i, a]] grad[[i, b]], {i, 5}], {a, 2}, {b, 2}]/v14]] < 10^-13],
  "here alpha_Y = -(m+1); a common shift of all v_a adds a multiple of the level-zero generators"];

Print["\nSummary: ", passed, " passed, ", failed, " failed   (", Round[AbsoluteTime[] - start], " s)"];
End[];
If[Global`runAsScript, Exit[If[Check151204954`failed == 0, 0, 1]]];
