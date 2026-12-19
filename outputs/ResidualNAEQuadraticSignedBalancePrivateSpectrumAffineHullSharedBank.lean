import ResidualNAEQuadraticSignedBalancePrivateSpectrumAffineHullShared

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Shared

open Cslib.Logic.PL Cslib.Complexity
open Direction (TallyRow TallyRows TallyState)
open TallyBank (ValidState)
open CanonicalResidual.PhaseJoin.AffineRows (Equations)
open CanonicalResidual.PhaseJoin.AffineCoverLeaf (Query SAT)
set_option maxHeartbeats 2200000

abbrev Reports := Period.QuotientBank.Reports

def reports (k : Nat) (g : Equations) (ps : Plans) : Reports := ps.map (report k g)

def query (k : Nat) (g : Equations) (ps : Plans) : Query := Period.QuotientBank.query g (reports k g ps)

theorem payload_sound (k cap : Nat) (s : TallyState) (valid : ValidState cap s) (a : Nat→Bool)
    (fit : Direction.Models s a) :
    ∀ d∈(query k (background s.1 (plans cap s)) (plans cap s)).2,¬d.Holds a := by
  let ps := plans cap s
  let g := background s.1 ps
  have base := background_sound cap s valid a fit
  intro d dm
  obtain ⟨o,om,used⟩ := List.mem_flatMap.mp dm
  obtain ⟨p,pm,rfl⟩ := List.mem_map.mp om
  have source : p.1∈s.2 := by
    obtain ⟨r,rm,rfl⟩ := List.mem_map.mp pm
    exact rm
  have sound := plans_sound cap s valid p pm
  have entails (a : Nat→Bool) (ha : g.Holds a) : p.2.1.Holds a :=
    background_local s.1 ps a ha p pm
  change d∈(report k g p).getD [] at used
  cases h : report k g p with
  | none => simp [h] at used
  | some ds =>
    have inside : d∈ds := by simpa [h] using used
    exact (report_exact k g p sound entails ds h a base).mpr (fit.2 p.1 source) d inside

theorem query_sound (k cap : Nat) (s : TallyState) (valid : ValidState cap s)
    (fit : ∃ a,Direction.Models s a) : SAT (query k (background s.1 (plans cap s)) (plans cap s)) := by
  obtain ⟨a,ha⟩ := fit
  exact ⟨a,background_sound cap s valid a ha,payload_sound k cap s valid a ha⟩

theorem query_complete (k cap : Nat) (s : TallyState) (valid : ValidState cap s)
    (gate : Period.QuotientBank.ready (reports k (background s.1 (plans cap s)) (plans cap s))=true)
    (sat : SAT (query k (background s.1 (plans cap s)) (plans cap s))) :
    ∃ a,Direction.Models s a := by
  obtain ⟨a,base,body⟩ := sat
  let ps := plans cap s
  let g := background s.1 ps
  refine ⟨a,background_source s.1 ps a base,?_⟩
  intro r rm
  let p : Plan := (r,summary cap r)
  have pm : p∈ps := List.mem_map_of_mem rm
  have entry : report k g p∈reports k g ps := List.mem_map_of_mem pm
  have present := List.all_eq_true.mp gate _ entry
  have sound := plans_sound cap s valid p pm
  have entails (a : Nat→Bool) (ha : g.Holds a) : p.2.1.Holds a :=
    background_local s.1 ps a ha p pm
  cases h : report k g p with
  | none => simp [h] at present
  | some ds =>
    apply (report_exact k g p sound entails ds h a base).mp
    intro d dm
    exact body d (List.mem_flatMap.mpr ⟨_,entry,by simpa [h] using dm⟩)

theorem query_exact (k cap : Nat) (s : TallyState) (valid : ValidState cap s)
    (gate : Period.QuotientBank.ready (reports k (background s.1 (plans cap s)) (plans cap s))=true) :
    SAT (query k (background s.1 (plans cap s)) (plans cap s))↔∃ a,Direction.Models s a :=
  ⟨query_complete k cap s valid gate,query_sound k cap s valid⟩

def terminal (k : Nat) (g : Equations) (ps : Plans) : Option Bool :=
  if XORSAT.solve g then
    let rs := reports k g ps
    Period.QuotientBank.terminal (Period.QuotientBank.ready rs) (Period.QuotientBank.query g rs)
  else some false

def solveShared (k cap : Nat) (s : TallyState) : Option Bool :=
  let ps := plans cap s
  terminal k (background s.1 ps) ps

theorem solve_shared_exact (k cap : Nat) (s : TallyState) (valid : ValidState cap s) (b : Bool)
    (hit : solveShared k cap s=some b) : b=true↔∃ a,Direction.Models s a := by
  let g := background s.1 (plans cap s)
  by_cases yes : XORSAT.solve g=true
  · have found : Period.QuotientBank.terminal
        (Period.QuotientBank.ready (reports k g (plans cap s))) (query k g (plans cap s))=some b := by
      simpa [solveShared,terminal,query,g,yes] using hit
    exact Period.QuotientBank.terminal_exact _ _ _ (query_sound k cap s valid)
      (fun gate=>query_complete k cap s valid gate) b found
  · have eq : b=false := by simpa [solveShared,terminal,g,yes] using hit.symm
    subst b
    exact iff_of_false Bool.false_ne_true (fun ⟨a,ha⟩=>yes
      ((XORSAT.solve_eq_true_iff _).mpr ⟨a,background_sound cap s valid a ha⟩))

def solve (k cap : Nat) (s : TallyState) : Option Bool :=
  (solveShared k cap s).orElse (fun _=>Period.QuotientBank.solve k cap s)

theorem solve_exact (k cap : Nat) (s : TallyState) (b : Bool) (valid : ValidState cap s)
    (hit : solve k cap s=some b) : b=true↔∃ a,Direction.Models s a := by
  cases h : solveShared k cap s with
  | none => exact Period.QuotientBank.solve_exact k cap s b valid (by simpa [solve,h] using hit)
  | some c =>
    have eq : c=b := by simpa [solve,h] using hit
    subst c
    exact solve_shared_exact k cap s valid b h

#print axioms payload_sound
#print axioms query_sound
#print axioms query_complete
#print axioms query_exact
#print axioms solve_shared_exact
#print axioms solve_exact

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Shared
