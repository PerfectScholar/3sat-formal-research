import ResidualHornSharedProductAnchorsNative

/-! Replay a projected sample from each anchored affine board before taking its hull. -/
namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.BranchReplay

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Equations)
open SharedClosure (Blocks eligible)
open SharedJoinHardness (Frames Joint summarize)
open ProductAnchors (Context)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Support (Pins read)

set_option maxHeartbeats 1700000
set_option maxRecDepth 19000

abbrev Probe := (Context × Equations) × Names

def sample (ns : Names) (F : Equations) : Pins :=
  SharedAffine.recover (SharedAffine.askAffine F) (ns.map single)

def projection (ps : Pins) : Assignment := readback (read ps)

theorem sample_agrees {F : Equations} (live : XORSAT.solve F = true) (ns : Names) :
    ∃ z, F.Holds z ∧ ∀ v ∈ ns, readback z v = projection (sample ns F) v := by
  obtain ⟨z,on,h⟩ := SharedAffine.recover_exact (SharedAffine.askAffine_test F) live (ns.map single)
  exact ⟨z,on,fun v hv => h _ (List.mem_map_of_mem hv)⟩

def hits (check : Pins → Bool) (q : Probe) (u : Nat) (b : Bool) : Bool :=
  let F := ProductAnchors.branch q.1.1 q.1.2 u b
  if XORSAT.solve F then check (sample q.2 F) else false

def scan (check : Pins → Bool) (q : Probe) : Bool :=
  q.1.1.1.any fun u => hits check q u false || hits check q u true

theorem hits_exact (check : Pins → Bool) (q : Probe) (u : Nat) (b : Bool) :
    hits check q u b = true ↔
      XORSAT.solve (ProductAnchors.branch q.1.1 q.1.2 u b) = true ∧
        check (sample q.2 (ProductAnchors.branch q.1.1 q.1.2 u b)) = true := by
  by_cases live : XORSAT.solve (ProductAnchors.branch q.1.1 q.1.2 u b) = true <;> simp [hits,live]

theorem scan_exact (check : Pins → Bool) (q : Probe) :
    scan check q = true ↔ ∃ u ∈ q.1.1.1, ∃ b : Bool, hits check q u b = true := by
  simp only [scan,List.any_eq_true,Bool.or_eq_true]
  constructor
  · rintro ⟨u,hu,left | right⟩
    · exact ⟨u,hu,false,left⟩
    · exact ⟨u,hu,true,right⟩
  · rintro ⟨u,hu,b,on⟩
    cases b
    · exact ⟨u,hu,.inl on⟩
    · exact ⟨u,hu,.inr on⟩

def start (p : Frames) (ns : Names) : Probe :=
  let prepared := ProductAnchors.setup p
  ((prepared.1.1,prepared.2),ns)

def frameCheck (p : Frames) (ps : Pins) : Bool := p.1.eval (projection ps)

def frameHit (p : Frames) : Bool := scan (frameCheck p) (start p (coordinateNames p))

private theorem agree_frame (p : Frames) {a b : Assignment}
    (agree : ∀ v ∈ coordinateNames p,a v = b v) : p.1.eval a = true ↔ p.1.eval b = true := by
  simp only [CNF.eval_eq_true_iff,Clause.eval_eq_true_iff]
  constructor <;> intro on r hr <;> obtain ⟨l,hl,lit⟩ := on r hr <;> refine ⟨l,hl,?_⟩
  · simpa only [Literal.eval,← agree l.1 (ordinary_names hr hl)] using lit
  · simpa only [Literal.eval,agree l.1 (ordinary_names hr hl)] using lit

theorem frameHit_sound {p : Frames} (hit : frameHit p = true) : Joint p := by
  obtain ⟨u,_,b,h⟩ := (scan_exact ..).mp hit
  obtain ⟨live,on⟩ := (hits_exact ..).mp h
  obtain ⟨z,witness,agree⟩ := sample_agrees live (coordinateNames p)
  have base : (lift p).Holds z := ProductClosure.install_base
    (ProductAnchors.branch_inherits _ _ _ _ z witness)
  refine ⟨readback z,(agree_frame p agree).mpr on,fun e he => ?_⟩
  exact (linear_exact e z).mp (base _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem he))))

theorem tight_branch_hits {p : Frames} (thin : Thin p.1) {u : Nat} (used : u ∈ coordinateNames p)
    (b : Bool) (live : XORSAT.solve (ProductAnchors.branch (ProductAnchors.prepare p) (ProductClosure.close p) u b) = true)
    (tight : ProductClosure.tight (ProductAnchors.branch (ProductAnchors.prepare p) (ProductClosure.close p) u b)
      (ProductAnchors.prepare p).2.1 = true) : frameHit p = true := by
  obtain ⟨z,on,agree⟩ := sample_agrees live (coordinateNames p)
  have base : (lift p).Holds z := ProductClosure.install_base
    (ProductAnchors.branch_inherits _ _ _ _ z on)
  have real : Coupled (coordinateNames p) z :=
    ProductClosure.all_products ((ProductClosure.tight_exact ..).mp tight z on)
  have pass := (agree_frame p agree).mp (lift_coupled_model thin base real).1
  exact (scan_exact ..).mpr ⟨u,used,b,(hits_exact ..).mpr ⟨live,pass⟩⟩

def solve (p : Frames) : Option Bool := if frameHit p then some true else ProductAnchors.solve p

theorem solve_exact {p : Frames} {b : Bool} (got : solve p = some b) : b = true ↔ Joint p := by
  by_cases hit : frameHit p = true
  · have h : true = b := by simpa only [solve,hit,ite_true,Option.some.injEq] using got
    subst b
    exact ⟨fun _ => frameHit_sound hit,fun _ => rfl⟩
  · exact ProductAnchors.solve_exact (by simpa [solve,hit] using got)

theorem solve_extends {p : Frames} {b : Bool} (prior : ProductAnchors.solve p = some b) : solve p = some b := by
  by_cases hit : frameHit p = true
  · have bTrue := (ProductAnchors.solve_exact prior).mpr (frameHit_sound hit)
    simp [solve,hit,bTrue]
  · simp [solve,hit,prior]

def blockCheck (bs : Blocks) (ns : Names) (ps : Pins) : Bool :=
  bs.all fun x => SharedClosure.ask 1 x (SharedBinary.reads ns (projection ps))

def blockHit (bs : Blocks) : Bool :=
  let ns := SharedClosure.shared bs
  scan (blockCheck bs ns) (start (summarize bs) ns)

theorem blockHit_sound {bs : Blocks} (allowed : bs.all (eligible 1) = true) (hit : blockHit bs = true) :
    ∃ a, SharedClosure.boardModel bs a := by
  obtain ⟨u,_,b,h⟩ := (scan_exact ..).mp hit
  obtain ⟨_,pass⟩ := (hits_exact ..).mp h
  let a := projection (sample (SharedClosure.shared bs)
    (ProductAnchors.branch (ProductAnchors.prepare (summarize bs)) (ProductClosure.close (summarize bs)) u b))
  change (bs.all fun x => SharedClosure.ask 1 x (SharedBinary.reads (SharedClosure.shared bs) a)) = true at pass
  apply SharedClosure.glue bs a
  intro x hx
  exact (SharedBinary.reads_exact ..).mp
    ((SharedClosure.ask_exact (List.all_eq_true.mp allowed x hx) _).mp (List.all_eq_true.mp pass x hx))

def newBlockHit (bs : Blocks) : Bool := bs.all (eligible 1) && blockHit bs

def run (bs : Blocks) : Option Bool := if newBlockHit bs then some true else ProductAnchors.run bs

theorem run_exact {bs : Blocks} {b : Bool} (got : run bs = some b) :
    b = true ↔ ∃ a, SharedClosure.boardModel bs a := by
  by_cases hit : newBlockHit bs = true
  · have h : true = b := by simpa only [run,hit,ite_true,Option.some.injEq] using got
    subst b
    obtain ⟨allowed,witness⟩ : bs.all (eligible 1) = true ∧ blockHit bs = true := by
      simpa only [newBlockHit,Bool.and_eq_true] using hit
    exact ⟨fun _ => blockHit_sound allowed witness,fun _ => rfl⟩
  · exact ProductAnchors.run_exact (by simpa [run,hit] using got)

theorem run_extends {bs : Blocks} {b : Bool} (prior : ProductAnchors.run bs = some b) : run bs = some b := by
  by_cases hit : newBlockHit bs = true
  · obtain ⟨allowed,witness⟩ : bs.all (eligible 1) = true ∧ blockHit bs = true := by
      simpa only [newBlockHit,Bool.and_eq_true] using hit
    have bTrue := (ProductAnchors.run_exact prior).mpr (blockHit_sound allowed witness)
    simp [run,hit,bTrue]
  · simp [run,hit,prior]

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.BranchReplay
