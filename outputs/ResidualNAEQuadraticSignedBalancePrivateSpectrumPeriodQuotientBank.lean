import ResidualNAEQuadraticSignedBalancePrivateSpectrumPeriodQuotientRowNative
import ResidualAffineCoverSlackClosureNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.Period.QuotientBank

open Cslib.Logic.PL Cslib.Complexity
open Direction (TallyRow TallyRows TallyState)
open TallyBank (ValidState)
open CanonicalResidual.PhaseJoin.AffineRows (Equations)
open CanonicalResidual.PhaseJoin.AffineCoverLeaf (Query SAT)
open CanonicalResidual.PhaseJoin
open CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors
open CanonicalResidual.PhaseJoin.AffineObservationRank.Conditioned.Shared.Absorbed.PrivateGroupProjection
set_option maxHeartbeats 2000000

abbrev Reports := List (Option (List Equations))

def reports (k cap : Nat) (s : TallyState) : Reports :=
  s.2.map (QuotientRow.compile k cap)

def ready (rs : Reports) : Bool := rs.all Option.isSome

def payload (rs : Reports) : List Equations := rs.flatMap fun o=>o.getD []

def query (g : Equations) (rs : Reports) : Query := (g,payload rs)

theorem payload_sound (k cap : Nat) (s : TallyState) (valid : ValidState cap s) (a : Nat→Bool) (fit : Direction.Models s a) :
    ∀ d∈payload (reports k cap s),¬d.Holds a := by
  intro d dm
  obtain ⟨o,om,used⟩ := List.mem_flatMap.mp dm
  obtain ⟨r,rm,rfl⟩ := List.mem_map.mp om
  cases h : QuotientRow.compile k cap r with
  | none => simp [h] at used
  | some ds =>
    have inside : d∈ds := by simpa [h] using used
    exact (QuotientRow.compile_exact k cap r (valid r rm) ds h a).mpr (fit.2 r rm) d inside

theorem payload_complete (k cap : Nat) (s : TallyState) (valid : ValidState cap s)
    (gate : ready (reports k cap s)=true) (a : Nat→Bool)
    (fit : ∀ d∈payload (reports k cap s),¬d.Holds a) :
    ∀ r∈s.2,Direction.Holds a r := by
  intro r rm
  have present := List.all_eq_true.mp gate (QuotientRow.compile k cap r) (List.mem_map_of_mem rm)
  cases h : QuotientRow.compile k cap r with
  | none => simp [h] at present
  | some ds =>
    apply (QuotientRow.compile_exact k cap r (valid r rm) ds h a).mp
    intro d dm
    have entry : QuotientRow.compile k cap r∈reports k cap s := List.mem_map_of_mem rm
    exact fit _ (List.mem_flatMap.mpr ⟨_,entry,by simpa [h] using dm⟩)

theorem query_sound (k cap : Nat) (s : TallyState) (valid : ValidState cap s) (fit : ∃ a,Direction.Models s a) :
    SAT (query s.1 (reports k cap s)) := by
  obtain ⟨a,model⟩ := fit
  exact ⟨a,model.1,payload_sound k cap s valid a model⟩

theorem query_exact (k cap : Nat) (s : TallyState) (valid : ValidState cap s)
    (gate : ready (reports k cap s)=true) :
    SAT (query s.1 (reports k cap s))↔∃ a,Direction.Models s a := by
  constructor
  · rintro ⟨a,board,body⟩
    exact ⟨a,board,payload_complete k cap s valid gate a body⟩
  · exact query_sound k cap s valid

theorem assemble_exact (q : Query) : AffineClauseVolume.Satisfiable (Readings.assemble q.1 q.2)↔SAT q := by
  constructor
  · rintro ⟨a,board,body⟩
    exact ⟨Readings.readOld a,Readings.read_board board,(Readings.assemble_pointwise board).mp body⟩
  · rintro ⟨a,board,body⟩
    let b := Readings.extend (Readings.bank q.2) a
    have base : (Readings.assemble q.1 q.2).1.Holds b := Readings.assemble_board board
    refine ⟨b,base,(Readings.assemble_pointwise base).mpr ?_⟩
    rw [show Readings.readOld b=a from TagDenial.read_extend _ _]
    exact body

def checked (gate : Bool) (q : Query) : Option Bool :=
  match AffineCoverSlackHull.Closure.run q with
  | none=>none
  | some false=>some false
  | some true=>if gate then some true else none

theorem checked_exact (gate : Bool) (q : Query) (P : Prop) (sound : P → SAT q)
    (complete : gate=true→SAT q→P) (b : Bool) (hit : checked gate q=some b) : b=true↔P := by
  cases ans : AffineCoverSlackHull.Closure.run q with
  | none => simp [checked,ans] at hit
  | some c =>
    have eq := AffineCoverSlackHull.Closure.run_exact ans
    cases c with
    | false =>
      have bf : b=false := by simpa [checked,ans] using hit.symm
      subst b
      exact iff_of_false Bool.false_ne_true (fun p=>Bool.false_ne_true (eq.mpr (sound p)))
    | true =>
      cases done : gate with
      | false => simp [checked,ans,done] at hit
      | true =>
        have bt : b=true := by simpa [checked,ans,done] using hit.symm
        subst b
        exact iff_of_true rfl (complete done (eq.mp rfl))

def terminal (gate : Bool) (q : Query) : Option Bool :=
  (TagBasis.decideCompiled gate (Readings.assemble q.1 q.2)).orElse (fun _=>checked gate q)

theorem terminal_exact (gate : Bool) (q : Query) (P : Prop) (sound : P → SAT q)
    (complete : gate=true→SAT q→P) (b : Bool) (hit : terminal gate q=some b) : b=true↔P := by
  cases first : TagBasis.decideCompiled gate (Readings.assemble q.1 q.2) with
  | none => exact checked_exact gate q P sound complete b (by simpa [terminal,first] using hit)
  | some c =>
    have eq : c=b := by simpa [terminal,first] using hit
    subst c
    exact TagBasis.decide_compiled_exact gate _ P (fun p=>(assemble_exact q).mpr (sound p))
      (fun yes fit=>complete yes ((assemble_exact q).mp fit)) b first

def solve (k cap : Nat) (s : TallyState) : Option Bool :=
  (TagBasis.solve cap s).orElse (fun _=>
    let rs := reports k cap s
    terminal (ready rs) (query s.1 rs))

theorem solve_retains (k cap : Nat) (s : TallyState) (b : Bool) (hit : TagBasis.solve cap s=some b) :
    solve k cap s=some b := by simp [solve,hit]

theorem solve_exact (k cap : Nat) (s : TallyState) (b : Bool) (valid : ValidState cap s) (hit : solve k cap s=some b) :
    b=true↔∃ a,Direction.Models s a := by
  cases old : TagBasis.solve cap s with
  | some c =>
    have eq : c=b := Option.some.inj ((solve_retains k cap s c old).symm.trans hit)
    exact eq ▸ TagBasis.solve_exact cap s c valid old
  | none =>
    have report : terminal (ready (reports k cap s)) (query s.1 (reports k cap s))=some b := by
      simpa [solve,old] using hit
    exact terminal_exact _ _ _ (query_sound k cap s valid) (fun gate=>(query_exact k cap s valid gate).mp) b report

#print axioms payload_sound
#print axioms payload_complete
#print axioms query_exact
#print axioms assemble_exact
#print axioms terminal_exact
#print axioms solve_exact

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.Period.QuotientBank

