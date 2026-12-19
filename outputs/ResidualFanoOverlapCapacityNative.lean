import ResidualFanoOverlapCapacity

namespace CanonicalResidual.NAE.FanoIndex.Overlap.Components.Capacity

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open SemanticSupport.ChoiceMatching (Choice Lists decideMatch_poly)

set_option maxHeartbeats 1450000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev V := encUnary
private abbrev C := encCNF
private abbrev NN := encList N
private abbrev VV := encList V
private abbrev T := encPair N (encPair N N)
private abbrev S := encPair T (encPair N T)
private abbrev SS := encList S
private abbrev G := encPair C SS
private abbrev P := encPair S N
private abbrev PS := encList P
private abbrev I := encPair P V
private abbrev R := encList I
private abbrev E := encPair V N
private abbrev H := encList E
private abbrev K := encPair R N
private abbrev W := encPair V (encPair N B)
private abbrev WW := encList W
private abbrev WS := encList WW
private abbrev Q := encPair R VV
private abbrev X := encPair Q N
private abbrev A := encPair R NN

theorem hosts_poly : ComputableInPolyTime hosts K H := by
  let env := fst K I
  let entry := snd K I
  let names := Projection.inside_poly.comp entry.fst'.fst'
  have selected : ComputableInPolyTime (fun q : Roster × Nat =>
      q.1.filter (fun p => (Projection.inside p.1.1).contains q.2)) K R :=
    filterWithInput (test := fun (q : Roster × Nat) (p : Indexed) => (Projection.inside p.1.1).contains q.2)
      (fst R N) (contains names env.snd')
  exact (map ((snd P V).prod (fst P V).snd')).comp selected

private theorem owner_poly : ComputableInPolyTime owner H N := (headD (encA := E) (0,0)).snd'

theorem uniform_poly : ComputableInPolyTime uniform H B :=
  allWithInput (test := fun (hs : Hosts) (e : Nat × Nat) => e.2 == owner hs) id'
    (beq (snd H E).snd' (owner_poly.comp (fst H E)))

theorem otherHosts_poly : ComputableInPolyTime otherHosts (encPair H V) H := by
  let input := encPair H V
  exact filterWithInput (test := fun (q : Hosts × Nat) (e : Nat × Nat) => e.1 != q.2) (fst H V)
    (ComputableInPolyTime.bne (snd input E).fst' (fst input E).snd')

theorem exceptions_poly : ComputableInPolyTime exceptions H H :=
  filterWithInput (test := fun (hs : Hosts) (e : Nat × Nat) => uniform (otherHosts (hs,e.1))) id'
    (uniform_poly.comp (otherHosts_poly.comp ((fst H E).prod (snd H E).fst')))

private theorem eligible_poly : ComputableInPolyTime eligible H B :=
  bool_or' uniform_poly (bool_not.comp ((listIsEmpty' E).comp exceptions_poly))

theorem candidates_poly : ComputableInPolyTime candidates (encPair G R) NN := by
  let input := encPair G R
  exact filterWithInput (test := fun (q : (CNF Nat × List Site) × Roster) x => eligible (hosts (q.2,x)))
    (Overlap.hiddenBy_poly.comp (fst G R))
    (eligible_poly.comp (hosts_poly.comp ((fst input N).snd'.prod (snd input N))))

theorem reserves_poly : ComputableInPolyTime reserves A VV := by
  let here := snd A I
  let env := fst A I
  let Ctx := encPair A I
  let test := contains (fst Ctx N).fst'.snd' (snd Ctx N)
  have full : ComputableInPolyTime
      (fun q : (Roster × List Nat) × Indexed => (Projection.inside q.2.1.1).all q.1.2.contains) Ctx B :=
    allWithInput (test := fun (q : (Roster × List Nat) × Indexed) x => q.1.2.contains x)
      (Projection.inside_poly.comp here.fst'.fst') test
  have selected : ComputableInPolyTime (fun q : Roster × List Nat =>
      q.1.filter (fun p => (Projection.inside p.1.1).all q.2.contains)) A R :=
    filterWithInput (test := fun (q : Roster × List Nat) p => (Projection.inside p.1.1).all q.2.contains)
      (fst R NN) full
  exact (map (snd P V)).comp selected

private theorem freeCode_poly : ComputableInPolyTime freeCode N W :=
  (const 1).prod (id'.prod (const false))

private theorem paidCode_poly : ComputableInPolyTime paidCode V W :=
  (const 0).prod (unary_to_binary.prod (const false))

theorem offers_poly : ComputableInPolyTime offers X WW := by
  let h := hosts_poly.comp ((fst Q N).fst'.prod (snd Q N))
  let paidHosts := exceptions_poly.comp h
  have available : ComputableInPolyTime (fun q : (Roster × List Nat) × Nat =>
      (exceptions (hosts (q.1.1,q.2))).filter (fun e => q.1.2.contains e.1)) X H :=
    filterWithInput (test := fun (q : (Roster × List Nat) × Nat) (e : Nat × Nat) => q.1.2.contains e.1)
      paidHosts (contains (fst X E).fst'.snd' (snd X E).fst')
  have free := cons' (freeCode_poly.comp (snd Q N)) (const [])
  exact (uniform_poly.comp h).ite free ((map (paidCode_poly.comp (fst V N))).comp available)

theorem menus_poly : ComputableInPolyTime menus (encPair Q NN) WS :=
  mapWithInput (f := fun (q : (Roster × List Nat) × List Nat) x => offers (q.1,x))
    (snd Q NN) (offers_poly.comp ((fst (encPair Q NN) N).fst'.prod (snd (encPair Q NN) N)))

theorem requests_poly : ComputableInPolyTime requests A NN :=
  filterWithInput (test := fun (q : Roster × List Nat) x => !(uniform (hosts (q.1,x)))) (snd R NN)
    (bool_not.comp (uniform_poly.comp (hosts_poly.comp ((fst A N).fst'.prod (snd A N)))))

theorem canHide_poly : ComputableInPolyTime canHide A B := by
  have plan : ComputableInPolyTime (fun q : Roster × List Nat => ((q.1,reserves q),requests q)) A (encPair Q NN) :=
    ((fst R NN).prod reserves_poly).prod requests_poly
  exact decideMatch_poly.comp (menus_poly.comp plan)

private abbrev J := encPair G PS
private abbrev K' := encPair J (encPair C R)
private abbrev State := encPair K' NN

attribute [local irreducible] canHide candidates Components.replaceAll fragments in
theorem compile_poly : ComputableInPolyTime compile J C := by
  have stage : ComputableInPolyTime (fun q : (CNF Nat × List Site) × List Located =>
      (q,Overlap.exterior q.1,q.2.zipIdx)) J K' :=
    (id' (encIn := J)).prod ((Overlap.exterior_poly.comp (fst G PS)).prod ((zipIdx P).comp (snd G PS)))
  let info := fst K' NN
  let roster := (snd J (encPair C R)).snd'
  have hidden : ComputableInPolyTime (fun p : ((CNF Nat × List Site) × List Located) × (CNF Nat × Roster) =>
      candidates ((p.2.1,p.1.1.2),p.2.2)) K' NN :=
    candidates_poly.comp (((snd J (encPair C R)).fst'.prod (fst J (encPair C R)).fst'.snd').prod roster)
  have decide := canHide_poly.comp (info.snd'.snd'.prod (snd K' NN))
  have edit := listAppend' info.snd'.fst' (fragments_poly.comp (info.fst'.snd'.prod (snd K' NN)))
  have recover := replaceAll_poly.comp info.fst'.fst'
  exact (decide.ite edit recover).comp (((id' (encIn := K')).prod hidden).comp stage)

attribute [local irreducible] catalog locate compile in
theorem prepare_poly : ComputableInPolyTime prepare C C := by
  let found := (id' (encIn := C)).prod catalog_poly
  exact (compile_poly.comp ((id' (encIn := G)).prod (locate_poly.comp (snd C SS)))).comp found

def solve (f : CNF Nat) : Option Bool := decideReduced (prepare f)

theorem solve_exact {f : CNF Nat} {b : Bool} (hit : solve f = some b) : b = true ↔ f.Satisfiable :=
  (decideReduced_exact hit).trans (prepare_sat f)

attribute [local irreducible] decideReduced prepare in
theorem solve_poly : ComputableInPolyTime solve C (encOption B) := decideReduced_poly.comp prepare_poly

end CanonicalResidual.NAE.FanoIndex.Overlap.Components.Capacity
