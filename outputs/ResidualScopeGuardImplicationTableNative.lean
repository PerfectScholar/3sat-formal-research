import ResidualScopeGuardImplicationTable
import ResidualScopeGuardMatchingTwoChainsNative

namespace CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open GuardAnchorChain (Lit)

abbrev encRows := encList (encPair BatchBinary.encLit BatchBinary.encRow)
abbrev encOracle := encPair encBool encRows

private abbrev B := encBool
private abbrev N := encNat
private abbrev V := encList N
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev E := encPair L R
private abbrev D := encRows
private abbrev G := encPair R D
private abbrev O := encOracle
private abbrev LL := encPair L L

set_option maxHeartbeats 850000

private theorem negate_poly : ComputableInPolyTime Std.Sat.Literal.negate L L :=
  (fst N B).prod (bool_not.comp (snd N B))

theorem vertices_poly : ComputableInPolyTime vertices C R := by
  let v := snd V N
  have pairs : ComputableInPolyTime (fun p : List Nat × Nat => [(p.2,false),(p.2,true)]) (encPair V N) R :=
    cons' (v.prod (const false)) (cons' (v.prod (const true)) (const ([] : Clause Nat)))
  exact (flatMapWithInput (f := fun (_ : List Nat) v => [(v,false),(v,true)]) id' pairs).comp
    (CNF.computableInPolyTime_distinctVars N)

theorem read_poly : ComputableInPolyTime (fun p : Rows × Lit => read p.1 p.2) (encPair D L) R := by
  let A := encPair D L
  have found := findWithInput (test := fun (p : Rows × Lit) e => e.1 == p.2)
    (fst D L) (beq (snd A E).fst' (fst A E).snd')
  have code := optionElimWithInput (body := fun (_ : Rows × Lit) (e : Lit × Clause Nat) => e.2)
    found (const (encOut := R) []) (snd A E).snd'
  exact code.of_enc_eq (fun p => by cases h : p.1.find? (fun e => e.1 == p.2) <;> simp [read,h])

theorem graph_poly : ComputableInPolyTime graph C G := by
  let P := encPair C R
  let Q := encPair P L
  let row := fst Q L
  have test := TwoSAT.computableInPolyTime_hasImpEdge row.fst'.fst' row.snd' (snd Q L)
  have one := filterWithInput (test := fun (p : (CNF Nat × Clause Nat) × Lit) r => TwoSAT.hasImpEdge p.1.1 p.2 r)
    (fst P L).snd' test
  have rows := mapWithInput (f := fun (p : CNF Nat × Clause Nat) l => (l,p.2.filter (TwoSAT.hasImpEdge p.1 l)))
    (snd C R) ((snd P L).prod one)
  exact ((snd C R).prod rows).comp (id'.prod vertices_poly)

theorem grow_poly : ComputableInPolyTime (fun p : Graph × Clause Nat => grow p.1 p.2) (encPair G R) R := by
  let P := encPair G R
  let Q := encPair P L
  let q := fst P L
  let v := snd P L
  have visited := contains q.snd' v
  let prior := fst Q L
  have next := contains (read_poly.comp (prior.fst'.fst'.snd'.prod (snd Q L))) prior.snd'
  have edge := anyWithInput (test := fun (p : (Graph × Clause Nat) × Lit) u => (read p.1.1.2 u).contains p.2)
    q.snd' next
  exact filterWithInput (test := fun (p : Graph × Clause Nat) v => p.2.contains v || p.2.any (fun u => (read p.1.2 u).contains v))
    (fst G R).fst' (bool_or' visited edge)

theorem reachable_poly : ComputableInPolyTime (fun p : Graph × Lit => reachable p.1 p.2) (encPair G L) R := by
  let A := encPair G L
  let ls := (fst G L).fst'
  have fuel := unary_add' ((length_list L).comp ls) (const 1)
  have seed := filterWithInput (test := fun (p : Graph × Lit) v => v == p.2) ls
    (beq (snd A L) (fst A L).snd')
  have size : PolyBounded (fun p : Graph × Lit => (A p).length) (fun p => (R p.1.1).length) := ls.polyBounded_length
  have growSize (g : Graph) (s : Clause Nat) : (R (grow g s)).length ≤ (R s).length + (R g.1).length :=
    (length_encList_sublist L (grow_sublist g s)).trans (Nat.le_add_left _ _)
  exact iterateWith_of_bounded_growth (step := grow) (fst G L) fuel seed grow_poly size (fun p s => growSize p.1 s)

theorem collect_poly : ComputableInPolyTime collect G D :=
  mapWithInput (f := fun (g : Graph) l => (l,reachable g l)) (fst R D) ((snd G L).prod reachable_poly)

theorem path_poly : ComputableInPolyTime (fun p : Rows × (Lit × Lit) => path p.1 p.2.1 p.2.2) (encPair D LL) B := by
  let ls := snd D LL
  exact bool_or' (beq ls.fst' ls.snd') (contains (read_poly.comp ((fst D LL).prod ls.fst')) ls.snd')

theorem conflict_poly : ComputableInPolyTime (fun p : CNF Nat × Rows => conflict p.1 p.2) (encPair C D) B := by
  let P := encPair C D
  let ls := snd P N
  let rows := (fst P N).snd'
  let names := (CNF.computableInPolyTime_distinctVars N).comp (fst C D)
  have pair (b : Bool) : ComputableInPolyTime (fun p : (CNF Nat × Rows) × Nat => ((p.2,b),(p.2,!b))) (encPair P N) LL :=
    (ls.prod (const b)).prod (ls.prod (const (!b)))
  have query (b : Bool) := path_poly.comp (rows.prod (pair b))
  have clash := anyWithInput (test := fun (p : CNF Nat × Rows) v => path p.2 (v,true) (v,false) && path p.2 (v,false) (v,true))
    names (bool_and' (query true) (query false))
  exact bool_or' (contains (fst C D) (const ([] : Clause Nat))) clash

theorem build_poly : ComputableInPolyTime build C O := by
  have make : ComputableInPolyTime (fun f : CNF Nat => (f,collect (graph f))) C (encPair C D) :=
    id'.prod (collect_poly.comp graph_poly)
  have emit : ComputableInPolyTime (fun p : CNF Nat × Rows => (conflict p.1 p.2,p.2)) (encPair C D) O :=
    conflict_poly.prod (snd C D)
  exact (emit.comp make).of_enc_eq (fun _ => rfl)

theorem precedes_poly : ComputableInPolyTime (fun p : Oracle × (Lit × Lit) => precedes p.1 p.2.1 p.2.2) (encPair O LL) B := by
  let src := fst O LL
  let ls := snd O LL
  let l := ls.fst'
  let r := ls.snd'
  have a := path_poly.comp (src.snd'.prod (l.prod (negate_poly.comp l)))
  have b := path_poly.comp (src.snd'.prod ((negate_poly.comp r).prod r))
  have c := path_poly.comp (src.snd'.prod ls)
  exact bool_or' (bool_or' (bool_or' src.fst' a) b) c

end CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable
