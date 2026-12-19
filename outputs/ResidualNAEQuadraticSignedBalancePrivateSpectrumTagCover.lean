import ResidualNAEQuadraticSignedBalancePrivateSpectrumTagDenialNative
import ResidualAffineBinaryAbsorptionNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.TagCover

open Cslib.Logic.PL Cslib.Complexity
open Direction (TallyRow TallyRows TallyState)
open TallyBank (ValidState)
open CanonicalResidual.PhaseJoin.AffineRows (Equations)
open CanonicalResidual.PhaseJoin.AffineClauseVolume (Query Satisfiable)
open JointShadow (Tags)
set_option maxHeartbeats 2400000

abbrev Report := TagClosure.Report
abbrev Reports := TagClosure.Reports
abbrev Cell := Report×Bool
abbrev Cells := List Cell
abbrev Plan := Cells×Equations

def fits (r q : TallyRow) (z : JointReach.Point) : Bool := r.2.contains z.1 && q.2.contains z.2

def summarize (r q : TallyRow) (points : List JointReach.Point) : Cell :=
  let image := ((points.filter (fits r q)).map (JointShadow.bitImage r q)).dedup
  ((r,q,image),points.all fun z=> !image.contains (JointShadow.bitImage r q z) || fits r q z)

def inspect (cap : Nat) (r q : TallyRow) : Cell :=
  summarize r q (JointReach.reach cap (JointReach.align r.1 q.1))

theorem report_eq (cap : Nat) (r q : TallyRow) : (inspect cap r q).1=(r,q,JointShadow.image cap r q) := rfl

theorem inspect_exact (cap : Nat) (r q : TallyRow) (rv : TallyProject.Valid cap r) (qv : TallyProject.Valid cap q)
    (gate : (inspect cap r q).2=true) (a : Nat→Bool) :
    Direction.Holds a r ∧ Direction.Holds a q↔JointShadow.tags r q a∈(inspect cap r q).1.2.2 := by
  rw [report_eq]
  constructor
  · rintro ⟨hr,hq⟩
    exact (JointShadow.image_exact cap r q rv qv _).mpr ⟨a,hr,hq,rfl⟩
  · intro live
    let z := (Gram.read a r.1,Gram.read a q.1)
    have reach := (JointReach.aligned_reachable cap r.1 q.1 rv.2 qv.2 z).mpr ⟨a,rfl⟩
    have tags : JointShadow.bitImage r q z=JointShadow.tags r q a := by
      unfold JointShadow.bitImage JointShadow.tags z
      rw [JointShadow.bit_exact,JointShadow.bit_exact]
    have contains : (JointShadow.image cap r q).contains (JointShadow.bitImage r q z)=true := by
      rw [tags]
      exact List.contains_iff_mem.mpr live
    change (JointReach.reach cap (JointReach.align r.1 q.1)).all
      (fun z=> !(JointShadow.image cap r q).contains (JointShadow.bitImage r q z) || fits r q z)=true at gate
    have check := List.all_eq_true.mp gate z reach
    rw [contains] at check
    simp only [Bool.not_true,Bool.false_or] at check
    exact ⟨List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp check).1,
      List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp check).2⟩

def cells (cap : Nat) (s : TallyState) : Cells := (CliqueBalance.pairs s.2).map fun p=>inspect cap p.1 p.2

def reportList (cs : Cells) : Reports := cs.map Prod.fst

theorem reports_exact (cap : Nat) (s : TallyState) : reportList (cells cap s)=TagClosure.reports cap s := by
  simp [reportList,cells,TagClosure.reports,List.map_map,Function.comp_def,report_eq]

def provided (c : Cell) : TallyRows := if c.2 then [c.1.1,c.1.2.1] else []

def coveredRows (cs : Cells) : TallyRows := cs.flatMap provided

def covers (rows : TallyRows) (cs : Cells) : Bool := rows.all (coveredRows cs).contains

theorem covered_of_mem (rs : TallyRows) (cs : Cells) (gate : covers rs cs=true) (r : TallyRow) (rm : r∈rs) :
    ∃ c∈cs,c.2=true ∧ (r=c.1.1 ∨ r=c.1.2.1) := by
  have used : r∈coveredRows cs := List.contains_iff_mem.mp (List.all_eq_true.mp gate r rm)
  obtain ⟨c,cm,found⟩ := List.mem_flatMap.mp used
  cases yes : c.2 with
  | false => simp [provided,yes] at found
  | true => exact ⟨c,cm,yes,by simpa [provided,yes] using found⟩

def plan (cap : Nat) (s : TallyState) : Plan :=
  let cs := cells cap s
  (cs,(TagClosure.preparedClose (reportList cs,TallyShadow.shadow cap s)).1)

theorem plan_board (cap : Nat) (s : TallyState) : (plan cap s).2=(TagClosure.close cap s).1 := by
  change (TagClosure.preparedClose (reportList (cells cap s),TallyShadow.shadow cap s)).1=(TagClosure.close cap s).1
  rw [reports_exact]
  rfl

def query (p : Plan) : Query := TagDenial.query p.2 (reportList p.1)

theorem query_sound (cap : Nat) (s : TallyState) (valid : ValidState cap s) (a : Nat→Bool)
    (fit : Direction.Models s a) : Satisfiable (query (plan cap s)) := by
  apply (TagDenial.query_exact _ _).mpr
  rw [plan_board,show reportList (plan cap s).1=TagClosure.reports cap s from reports_exact cap s]
  have linear := TagClosure.close_sound cap s valid a fit
  exact ⟨a,linear,fun p pm=>List.mem_filter.mpr
    ⟨TagClosure.reports_sound cap s valid a fit p pm,TagClosure.admitted_of_model _ p a linear⟩⟩

theorem query_exact (cap : Nat) (s : TallyState) (valid : ValidState cap s) (gate : covers s.2 (plan cap s).1=true) :
    Satisfiable (query (plan cap s))↔∃ a,Direction.Models s a := by
  constructor
  · intro live
    obtain ⟨a,linear,tags⟩ := (TagDenial.query_exact _ _).mp live
    refine ⟨a,?_,?_⟩
    · rw [plan_board] at linear
      exact fun e em=>linear e (TagClosure.close_extends cap s em)
    · intro r rm
      obtain ⟨c,cm,yes,part⟩ := covered_of_mem _ _ gate r rm
      have present : c.1∈reportList (plan cap s).1 := List.mem_map_of_mem cm
      have image := (List.mem_filter.mp (tags c.1 present)).1
      change c∈cells cap s at cm
      obtain ⟨p,pm,rfl⟩ := List.mem_map.mp cm
      have both := JointShadow.pair_members s.2 p pm
      rw [report_eq] at image part
      have fit := (inspect_exact cap p.1 p.2 (valid _ both.1) (valid _ both.2) yes a).mpr (by simpa [report_eq] using image)
      rcases part with one|two
      · exact one.symm ▸ fit.1
      · exact two.symm ▸ fit.2
  · rintro ⟨a,fit⟩
    exact query_sound cap s valid a fit

def terminal (gate : Bool) (q : Query) : Option Bool :=
  if TwoSAT.solve q.2 then
    match AffineBinaryAbsorption.solveBinary q with
    | some true => if gate then some true else none
    | some false => some false
    | none => none
  else some false

theorem terminal_exact (gate : Bool) (q : Query) (P : Prop)
    (thin : ∀ c∈q.2,c.length≤2) (sound : P→Satisfiable q) (complete : gate=true→Satisfiable q→P)
    (b : Bool) (hit : terminal gate q=some b) : b=true↔P := by
  cases first : TwoSAT.solve q.2 with
  | false =>
    have bf : b=false := by simpa [terminal,first] using hit.symm
    subst b
    simp only [Bool.false_eq_true,false_iff]
    intro p
    obtain ⟨a,_,body⟩ := sound p
    have yes := (TwoSAT.solve_eq_true_iff _).mpr ⟨thin,⟨a,body⟩⟩
    rw [first] at yes
    contradiction
  | true =>
    cases next : AffineBinaryAbsorption.solveBinary q with
    | none => simp [terminal,first,next] at hit
    | some ans =>
      have eq := AffineBinaryAbsorption.solveBinary_exact next
      cases ans with
      | false =>
        have bf : b=false := by simpa [terminal,first,next] using hit.symm
        subst b
        exact iff_of_false Bool.false_ne_true (fun p=>Bool.false_ne_true (eq.mpr (sound p)))
      | true =>
        cases good : gate with
        | false => simp [terminal,first,next,good] at hit
        | true =>
          have bt : b=true := by simpa [terminal,first,next,good] using hit.symm
          subst b
          exact iff_of_true rfl (complete good (eq.mp rfl))

def finish (cap : Nat) (rows : TallyRows) (p : Plan) : Option Bool :=
  let old := TallyAffine.decideAffine (p.2,(TallyShadow.kept cap p.2 rows).map (TallyShadow.shrink cap p.2))
  match old with
  | some b=>some b
  | none=>terminal (covers rows p.1) (query p)

def solve (cap : Nat) (s : TallyState) : Option Bool := finish cap s.2 (plan cap s)

theorem solve_old (cap : Nat) (s : TallyState) :
    solve cap s=(match TagClosure.solve cap s with
    | some b=>some b
    | none=>terminal (covers s.2 (plan cap s).1) (query (plan cap s))) := by
  unfold solve finish TagClosure.solve
  rw [plan_board]

theorem solve_retains (cap : Nat) (s : TallyState) (b : Bool) (hit : TagDenial.solve cap s=some b) :
    solve cap s=some b := by
  rw [solve_old]
  cases old : TagClosure.solve cap s with
  | some c =>
    have prior := TagDenial.solve_retains cap s c old
    exact prior.symm.trans hit
  | none =>
    change (match TagClosure.solve cap s with
      | some b=>some b
      | none=>if TagDenial.binaryCheck (TagDenial.data cap s).2 (TagDenial.data cap s).1 then none else some false)=some b at hit
    rw [old] at hit
    have same : (query (plan cap s))=TagDenial.query (TagDenial.data cap s).2 (TagDenial.data cap s).1 := by
      unfold query
      rw [plan_board,TagDenial.data_equations]
      exact congrArg (TagDenial.query (TagClosure.close cap s).1) (reports_exact cap s)
    rw [same]
    cases bit : TagDenial.binaryCheck (TagDenial.data cap s).2 (TagDenial.data cap s).1 with
    | false =>
      have bit' : TwoSAT.solve (TagDenial.query (TagDenial.data cap s).2 (TagDenial.data cap s).1).2=false := bit
      simp [bit] at hit
      simpa [terminal,bit'] using hit
    | true => simp [bit] at hit

theorem solve_exact (cap : Nat) (s : TallyState) (b : Bool) (valid : ValidState cap s) (hit : solve cap s=some b) :
    b=true↔∃ a,Direction.Models s a := by
  rw [solve_old] at hit
  cases old : TagClosure.solve cap s with
  | some c =>
    rw [old] at hit
    have same : c=b := Option.some.inj hit
    exact same ▸ TagClosure.solve_exact cap s c valid old
  | none =>
    rw [old] at hit
    apply terminal_exact _ _ _ (fun c cm=> (TagDenial.query_width _ _ c cm).le) ?_ ?_ b hit
    · rintro ⟨a,fit⟩
      exact query_sound cap s valid a fit
    · intro gate
      exact (query_exact cap s valid gate).mp

#print axioms inspect_exact
#print axioms reports_exact
#print axioms query_sound
#print axioms query_exact
#print axioms solve_retains
#print axioms solve_exact

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.TagCover

