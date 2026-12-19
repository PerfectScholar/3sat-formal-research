import ResidualNAEQuadraticSignedBalancePrivateSpectrumTagClosureNative
import ResidualAffineObservationRankPrivateGroupReadingsNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.TagDenial

open Cslib.Logic.PL Cslib.Complexity
open Direction (TallyRow TallyRows TallyState)
open TallyBank (ValidState)
open CanonicalResidual.PhaseJoin.AffineRows (Eqn Equations)
open CanonicalResidual.PhaseJoin.AffineClauseVolume (Query Satisfiable)
open JointShadow (Tags)
open CanonicalResidual.PhaseJoin.AffineObservationRank.Conditioned.Shared.Absorbed.PrivateGroupProjection
set_option maxHeartbeats 2500000

abbrev Report := TagClosure.Report
abbrev Reports := TagClosure.Reports

def allTags : List Tags := [(false,false),(false,true),(true,false),(true,true)]

theorem tags_complete (b : Tags) : b∈allTags := by
  rcases b with ⟨a,b⟩
  cases a <;> cases b <;> decide

def deny (p : Report) (b : Tags) : Equations :=
  [TallyAffine.equation p.1.1 b.1,TallyAffine.equation p.2.1.1 b.2]

theorem deny_exact (p : Report) (b : Tags) (a : Nat→Bool) :
    (deny p b).Holds a↔JointShadow.tags p.1 p.2.1 a=b := by
  simp [deny,AffineSystem.Holds,TallyShadow.tag_exact,JointShadow.tags,Prod.ext_iff]

def absent (g : Equations) (p : Report) : List Tags :=
  let image := TagClosure.filtered g p
  allTags.filter (fun b=> !image.contains b)

def denialsOf (g : Equations) (p : Report) : List Equations := (absent g p).map (deny p)

def denials (g : Equations) (rs : Reports) : List Equations := rs.flatMap (denialsOf g)

theorem denials_exact (g : Equations) (rs : Reports) (a : Nat→Bool) :
    (∀ d∈denials g rs,¬ d.Holds a)↔
      ∀ p∈rs,JointShadow.tags p.1 p.2.1 a∈TagClosure.filtered g p := by
  constructor
  · intro h p pm
    by_contra no
    let b := JointShadow.tags p.1 p.2.1 a
    have inAbsent : b∈absent g p := List.mem_filter.mpr ⟨tags_complete b,by simpa [List.contains_iff_mem] using no⟩
    have dm : deny p b∈denials g rs := List.mem_flatMap.mpr ⟨p,pm,List.mem_map_of_mem inAbsent⟩
    exact h _ dm ((deny_exact p b a).mpr rfl)
  · intro h d dm fit
    obtain ⟨p,pm,part⟩ := List.mem_flatMap.mp dm
    obtain ⟨b,bm,rfl⟩ := List.mem_map.mp part
    have eq := (deny_exact p b a).mp fit
    have live := h p pm
    rw [eq] at live
    have no : b∉TagClosure.filtered g p := by
      simpa [List.contains_iff_mem] using (List.mem_filter.mp bm).2
    exact no live

def query (g : Equations) (rs : Reports) : Query := Readings.assemble g (denials g rs)

theorem read_extend (keys : Readings.Bank) (a : Nat→Bool) :
    Readings.readOld (Readings.extend keys a)=a := by
  funext v
  have even : (2*v)%2=0 := by omega
  have half : (2*v)/2=v := by omega
  simp [Readings.readOld,Readings.extend,Readings.old,even,half]

theorem query_exact (g : Equations) (rs : Reports) :
    Satisfiable (query g rs)↔∃ a : Nat→Bool,g.Holds a ∧
      ∀ p∈rs,JointShadow.tags p.1 p.2.1 a∈TagClosure.filtered g p := by
  constructor
  · rintro ⟨a,board,body⟩
    refine ⟨Readings.readOld a,Readings.read_board board,?_⟩
    exact (denials_exact g rs _).mp ((Readings.assemble_pointwise board).mp body)
  · rintro ⟨a,board,body⟩
    let b := Readings.extend (Readings.bank (denials g rs)) a
    have base : (query g rs).1.Holds b := Readings.assemble_board board
    refine ⟨b,base,(Readings.assemble_pointwise base).mpr ?_⟩
    rw [show Readings.readOld b=a from read_extend _ _]
    exact (denials_exact g rs a).mpr body

theorem query_width (g : Equations) (rs : Reports) (c : Clause Nat) (cm : c∈(query g rs).2) : c.length=2 := by
  obtain ⟨d,dm,rfl⟩ := List.mem_map.mp cm
  obtain ⟨p,_,part⟩ := List.mem_flatMap.mp dm
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp part
  simp [Readings.row,deny]

def binaryCheck (g : Equations) (rs : Reports) : Bool := TwoSAT.solve (query g rs).2

theorem binary_check_sound (g : Equations) (rs : Reports) (a : Nat→Bool) (base : g.Holds a)
    (tags : ∀ p∈rs,JointShadow.tags p.1 p.2.1 a∈TagClosure.filtered g p) :
    binaryCheck g rs=true := by
  obtain ⟨b,_,body⟩ := (query_exact g rs).mpr ⟨a,base,tags⟩
  exact (TwoSAT.solve_eq_true_iff _).mpr ⟨fun c cm=>(query_width g rs c cm).le,⟨b,body⟩⟩

def data (cap : Nat) (s : TallyState) : Reports×Equations :=
  let rs := TagClosure.reports cap s
  (rs,(TagClosure.preparedClose (rs,TallyShadow.shadow cap s)).1)

theorem data_equations (cap : Nat) (s : TallyState) : (data cap s).2=(TagClosure.close cap s).1 := rfl

def finish (cap : Nat) (rs : Reports) (g : Equations) (rows : TallyRows) : Option Bool :=
  let old := TallyAffine.decideAffine (g,(TallyShadow.kept cap g rows).map (TallyShadow.shrink cap g))
  match old with
  | some b => some b
  | none => if binaryCheck g rs then none else some false

def solve (cap : Nat) (s : TallyState) : Option Bool :=
  let info := data cap s
  finish cap info.1 info.2 s.2

theorem solve_retains (cap : Nat) (s : TallyState) (b : Bool) (hit : TagClosure.solve cap s=some b) :
    solve cap s=some b := by
  unfold solve finish
  change (match TagClosure.solve cap s with | some b=>some b | none=>if binaryCheck (data cap s).2 (data cap s).1 then none else some false)=some b
  rw [hit]

theorem check_of_model (cap : Nat) (s : TallyState) (valid : ValidState cap s) (a : Nat→Bool) (fit : Direction.Models s a) :
    binaryCheck (data cap s).2 (data cap s).1=true := by
  rw [data_equations]
  have linear := TagClosure.close_sound cap s valid a fit
  apply binary_check_sound _ _ a linear
  intro p pm
  exact List.mem_filter.mpr ⟨TagClosure.reports_sound cap s valid a fit p pm,TagClosure.admitted_of_model _ p a linear⟩

theorem solve_exact (cap : Nat) (s : TallyState) (b : Bool) (valid : ValidState cap s) (hit : solve cap s=some b) :
    b=true↔∃ a,Direction.Models s a := by
  cases old : TagClosure.solve cap s with
  | some c =>
    have same : c=b := Option.some.inj ((solve_retains cap s c old).symm.trans hit)
    exact same ▸ TagClosure.solve_exact cap s c valid old
  | none =>
    change (match TagClosure.solve cap s with | some b=>some b | none=>if binaryCheck (data cap s).2 (data cap s).1 then none else some false)=some b at hit
    rw [old] at hit
    cases h : binaryCheck (data cap s).2 (data cap s).1 with
    | true => simp [h] at hit
    | false =>
      have bf : b=false := by simpa [h] using hit.symm
      subst b
      simp only [Bool.false_eq_true,false_iff]
      rintro ⟨a,fit⟩
      have checked := check_of_model cap s valid a fit
      rw [h] at checked
      contradiction

#print axioms denials_exact
#print axioms query_exact
#print axioms query_width
#print axioms binary_check_sound
#print axioms solve_retains
#print axioms solve_exact

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.TagDenial


