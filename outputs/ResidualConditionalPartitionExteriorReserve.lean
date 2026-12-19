import ResidualConditionalPartitionExteriorProjection

/-! Three distinct true literal names in every row certify that a common
witness survives patching any two values. A deterministic precheck can
accept such inputs before either phase learns pair parities. -/
namespace CanonicalResidual.ConditionalPartitionParity.Transversal.Range

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PhaseJoin.AffineDenialFusion (Query encQuery)

set_option maxRecDepth 9000
set_option maxHeartbeats 600000

def baseline (p : CNF Nat × Nat) : Bool := p.1.any (fun r => r.contains (p.2,true))

def satisfiedNames (p : CNF Nat × Clause Nat) : List Nat :=
  ((p.2.filter (fun l => baseline (p.1,l.1) == l.2)).map Prod.fst).dedup

def reserveGate (f : CNF Nat) : Bool :=
  f.all (fun r => decide (3 ≤ (satisfiedNames (f,r)).length))

theorem reserveGate_extends {f : CNF Nat} (go : reserveGate f = true) : PairExtends f := by
  intro a u v
  let m (x : Nat) := if x = u ∨ x = v then a x else baseline (f,x)
  refine ⟨m,(CNF.eval_eq_true_iff ..).mpr ?_,by simp [m],by simp [m]⟩
  intro r used
  let names := satisfiedNames (f,r)
  have plenty : 3 ≤ names.length := of_decide_eq_true (List.all_eq_true.mp go r used)
  have spare : ∃ k ∈ names, k ≠ u ∧ k ≠ v := by
    by_contra! absent
    have subset : names ⊆ [u,v] := by
      intro k present
      by_cases eq : k = u
      · simp [eq]
      · simp [(absent k present eq)]
    have unique : names.Nodup := List.nodup_dedup _
    have bound := unique.length_le_of_subset subset
    change names.length ≤ 2 at bound
    omega
  obtain ⟨k,hk,hu,hv⟩ := spare
  obtain ⟨l,inFiltered,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp hk)
  obtain ⟨original,z⟩ := List.mem_filter.mp inFiltered
  exact (Clause.eval_eq_true_iff m r).mpr ⟨l,original,by
    simpa only [m,hu,hv,or_self,ite_false] using beq_iff_eq.mp z⟩

theorem reserveGate_actual_projection {f : CNF Nat} (go : reserveGate f = true) :
    compactAt (raw f) = some (compile f) :=
  automatic_residual_fixed (reserveGate_extends go)

theorem raw_decider_exact {f : CNF Nat} {b : Bool}
    (hit : checkedCompactSolveAt (raw f) = some b) : b = true ↔ f.Satisfiable := by
  have exposed : (∃ a : Assignment,CanonicalResidual.PhaseJoin.AffineUnitPropagation.Holds
      (raw f).1 a) ↔ (shell f).Satisfiable := by
    change (∃ a : Assignment,AffineSystem.Holds [] a ∧ (shell f).eval a = true) ↔ _
    simp [AffineSystem.Holds,CNF.Satisfiable]
  exact (checkedCompactSolveAt_exact hit).trans (exposed.trans (shell_sat f))

def earlySolve (f : CNF Nat) : Option Bool :=
  if reserveGate f then some true else checkedCompactSolveAt (raw f)

private theorem ready_sat {f : CNF Nat} (good : reserveGate f = true) : f.Satisfiable := by
  obtain ⟨a,model,_,_⟩ := reserveGate_extends good (fun _ => false) 0 0
  exact ⟨a,model⟩

theorem earlySolve_exact {f : CNF Nat} {b : Bool} (hit : earlySolve f = some b) :
    b = true ↔ f.Satisfiable := by
  by_cases good : reserveGate f = true
  · have yes : true = b := by simpa [earlySolve,good] using hit
    rw [← yes]
    exact iff_of_true rfl (ready_sat good)
  · exact raw_decider_exact (by simpa [earlySolve,good] using hit)

theorem earlySolve_preserves {f : CNF Nat} {b : Bool}
    (hit : checkedCompactSolveAt (raw f) = some b) : earlySolve f = some b := by
  by_cases good : reserveGate f = true
  · have yes := (raw_decider_exact hit).mpr (ready_sat good)
    simp [earlySolve,good,yes]
  · simpa [earlySolve,good] using hit

attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev U := encUnary
private abbrev C := encCNF
private abbrev L := encPair N B
private abbrev RowE := encList L
private abbrev CN := encPair C N
private abbrev CR := encPair C RowE

private theorem baseline_poly : ComputableInPolyTime baseline CN B := by
  let row := snd CN RowE
  let x := (fst CN RowE).snd'
  exact anyWithInput (test := fun (p : CNF Nat × Nat) r => r.contains (p.2,true))
    (fst C N) (contains row (x.prod (const true)))

private theorem satisfiedNames_poly : ComputableInPolyTime satisfiedNames CR (encList N) := by
  let l := snd CR L
  let p := fst CR L
  let check := beq (baseline_poly.comp (p.fst'.prod l.fst')) l.snd'
  let good := filterWithInput (test := fun (p : CNF Nat × Clause Nat) l => baseline (p.1,l.1) == l.2)
    (snd C RowE) check
  exact (CanonicalResidual.AutarkyProfile.dedup_poly N).comp ((map (fst N B)).comp good)

theorem reserveGate_poly : ComputableInPolyTime reserveGate C B := by
  let counts := (length_list N).comp satisfiedNames_poly
  let enough := unary_le' (const (encOut := U) 3) counts
  exact allWithInput (test := fun (f : CNF Nat) r => decide (3 ≤ (satisfiedNames (f,r)).length))
    id' enough

private theorem earlyRaw_poly : ComputableInPolyTime raw C (encPair encQuery N) := by
  let board := const (encIn := C) (encOut := CanonicalResidual.PhaseJoin.AffineRows.encSystem) ([] : Board)
  let guard := const (encIn := C) (encOut := N) 0
  exact (board.prod shell_poly).prod guard

private theorem earlyFallback_poly :
    ComputableInPolyTime (checkedCompactSolveAt ∘ raw) C (encOption B) :=
  checkedCompactSolveAt_poly.comp earlyRaw_poly

private theorem earlyChoice_poly : ComputableInPolyTime
    (fun f => if reserveGate f then some true else (checkedCompactSolveAt ∘ raw) f)
      C (encOption B) :=
  reserveGate_poly.ite (const (encIn := C) (encOut := encOption B) (some true)) earlyFallback_poly

theorem earlySolve_poly : ComputableInPolyTime earlySolve C (encOption B) := by
  refine earlyChoice_poly.of_enc_eq (fun f => ?_)
  simp only [earlySolve,Function.comp_apply]

theorem earlySolve_decides_three_block :
    checkedCompactSolveAt (raw [marker]) = none ∧ earlySolve [marker] = some true := by
  have fixture : raw [marker] = (threeBlockRaw,0) := rfl
  constructor
  · rw [fixture,checkedCompactSolveAt_same]
    exact three_blocks_still_ternary.2
  · unfold earlySolve
    simp only [show reserveGate [marker] = true by decide,ite_true]

end CanonicalResidual.ConditionalPartitionParity.Transversal.Range
