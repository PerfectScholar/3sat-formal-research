import ResidualConditionalHornPairDecision

namespace CanonicalResidual.ConditionalHornPairs

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PhaseJoin.Cofactor.HornBlock
open BinaryHeadBundles (Head clause order order_poly)
open GuardedLayerCut.Bank.Horn.Branch.Board (core_poly)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)
open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination (narrow narrow_poly)

set_option maxRecDepth 19500
set_option maxHeartbeats 3000000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev H := encPair L L
private abbrev HS := encList H
private abbrev A := encOption L
private abbrev AS := encList A
private abbrev I := encPair H A
private abbrev IS := encList I
private abbrev NS := encList N
private abbrev P := encPair N B
private abbrev D := encPair N (encPair C C)
private abbrev O := encOption B

theorem clause_poly : ComputableInPolyTime clause H R :=
  cons' (fst L L) (cons' (snd L L) (const []))

private theorem emit_poly : ComputableInPolyTime emit R IS := by
  let get (k : Nat) := listGetDWithInput (id' (encIn := R)) (const (encOut := U) k) (0,false)
  let x := get 0
  let y := get 1
  let z := get 2
  let nil := const (encIn := R) (encOut := IS) []
  let term := optionSome L
  let xy := (x.prod y).prod (term.comp z)
  let xz := (x.prod z).prod (term.comp y)
  let yz := (y.prod z).prod (term.comp x)
  let three := cons' xy (cons' xz (cons' yz nil))
  let two := cons' ((x.prod y).prod (const (encOut := A) none)) nil
  let size (k : Nat) := decide_eq' (length_list L) (const (encOut := U) k)
  exact ((size 2).ite two ((size 3).ite three nil)).of_enc_eq (fun r => by
    rcases r with _ | ⟨x,_ | ⟨y,_ | ⟨z,_ | ⟨w,rest⟩⟩⟩⟩ <;> rfl)

private theorem raw_poly : ComputableInPolyTime raw C IS :=
  flatMapWithInput (f := fun (_ : Rows) r => emit r) id' (emit_poly.comp (snd C R))

theorem recorded_poly : ComputableInPolyTime recorded C IS :=
  (map ((order_poly.comp (fst H A)).prod (snd H A))).comp raw_poly

theorem tails_poly :
    ComputableInPolyTime (fun p : List Occurrence × Head => tails p.1 p.2) (encPair IS H) AS := by
  let input := encPair IS H
  let ctx := fst input I
  let entry := snd input I
  let keep := filterWithInput (test := fun (p : List Occurrence × Head) e => e.1 == p.2)
    (fst IS H) (beq entry.fst' ctx.snd')
  exact (map (snd H A)).comp keep

private theorem common_poly : ComputableInPolyTime common AS A := by
  let first := listHeadDWithInput (id' (encIn := AS)) (const (encOut := A) none)
  let tail := (listTail A).comp (fst AS L)
  let target := (optionSome L).comp (snd AS L)
  let item := snd (encPair AS L) A
  let test := beq item (target.comp (fst (encPair AS L) A))
  let all := allWithInput (test := fun (p : List (Option Lit) × Lit) t => t == some p.2) tail test
  exact (optionElimWithInput (body := fun ts l => if (ts.tail.all (· == some l)) then some l else none)
    first (const none) (all.ite target (const none))).of_enc_eq (fun ts => by
      rcases ts with _ | ⟨_ | l,rest⟩ <;> rfl)

theorem pack_poly : ComputableInPolyTime pack IS IS := by
  let unique := (AutarkyProfile.dedup_poly H).comp (map (fst H A))
  let one := (snd IS H).prod (common_poly.comp tails_poly)
  exact mapWithInput (f := fun rs h => (h,common (tails rs h))) unique one

private theorem away_poly :
    ComputableInPolyTime (fun p : Head × Nat => away p.1 p.2) (encPair H N) B := by
  let h := fst H N
  let v := snd H N
  exact bool_and' (bool_not.comp (beq h.fst'.fst' v)) (bool_not.comp (beq h.snd'.fst' v))

theorem survives_poly :
    ComputableInPolyTime (fun p : Occurrence × (Nat × Bool) => survives p.1 p.2.1 p.2.2)
      (encPair I P) B := by
  let e := fst I P
  let pin := snd I P
  let clear := away_poly.comp (e.fst'.prod pin.fst')
  let third := beq e.snd' ((optionSome L).comp pin)
  exact bool_and' clear (bool_not.comp third)

theorem branch_poly :
    ComputableInPolyTime (fun p : List Occurrence × (Nat × Bool) => branch p.1 p.2.1 p.2.2)
      (encPair IS P) C := by
  let input := encPair IS P
  let test := survives_poly.comp ((snd input I).prod (fst input I).snd')
  let keep := filterWithInput (test := fun (p : List Occurrence × (Nat × Bool)) e => survives e p.2.1 p.2.2)
    (fst IS P) test
  exact (map (clause_poly.comp (fst H A))).comp keep

attribute [local irreducible] GuardedLayerCut.Bank.Horn.Branch.Board.core in
private theorem conflict_poly : ComputableInPolyTime conflict IS IS := by
  let bad := core_poly.comp (map (clause_poly.comp (fst H A)))
  let ctx := encPair C IS
  have row : ComputableInPolyTime (fun p : (Rows × List Occurrence) × Occurrence => clause p.2.1)
      (encPair ctx I) R := clause_poly.comp (snd ctx I).fst'
  have test : ComputableInPolyTime (fun p : (Rows × List Occurrence) × Occurrence => p.1.1.contains (clause p.2.1))
      (encPair ctx I) B := contains (fst ctx I).fst' row
  let keep := filterWithInput (test := fun (p : Rows × List Occurrence) e => p.1.contains (clause e.1))
    (snd C IS) test
  exact keep.comp (bad.prod id')

private theorem affected_poly (b : Bool) :
    ComputableInPolyTime (fun p => affected p b) I NS := by
  let h := fst H A
  let tail := snd H A
  let lit := snd I L
  let permitted := beq lit.snd' (const b)
  have one : ComputableInPolyTime (fun p : Occurrence × Lit => if p.2.2 == b then [p.2.1] else [])
      (encPair I L) NS := permitted.ite (cons' lit.fst' (const [])) (const [])
  let rest := optionElimWithInput (body := fun (_ : Occurrence) l => if l.2 == b then [l.1] else [])
    tail (const []) one
  exact (cons' h.fst'.fst' (cons' h.snd'.fst' rest)).of_enc_eq (fun ⟨_,t⟩ => by
    cases t with
    | none => rfl
    | some l =>
      obtain ⟨v,s⟩ := l
      cases b <;> cases s <;> rfl)

private theorem proposed_poly : ComputableInPolyTime proposed IS NS := by
  let impacts (b : Bool) := flatMapWithInput (f := fun (_ : List Occurrence) e => affected e b)
    id' ((affected_poly b).comp (snd IS I))
  let lo := (AutarkyProfile.dedup_poly N).comp (impacts false)
  let hi := impacts true
  let union := encPair NS NS
  let test := contains (fst union N).snd' (snd union N)
  let intersect := filterWithInput (test := fun (p : List Nat × List Nat) v => p.2.contains v) (fst NS NS) test
  exact intersect.comp ((lo.prod hi).comp conflict_poly)

attribute [local irreducible] branch TwoSAT.solve in
private theorem try_pivot_poly :
    ComputableInPolyTime (fun p : List Occurrence × Nat => tryPivot p.1 p.2) (encPair IS N) (encOption D) := by
  let v := snd IS N
  let group := fst IS N
  let make (bit : Bool) : ComputableInPolyTime (fun p : List Occurrence × Nat => branch p.1 p.2 bit)
      (encPair IS N) C := branch_poly.comp (group.prod (v.prod (const (encOut := B) bit)))
  let both := encPair C C
  have cert : ComputableInPolyTime (fun p : List Occurrence × Nat => (p.2,branch p.1 p.2 false,branch p.1 p.2 true))
      (encPair IS N) D := v.prod ((make false).prod (make true))
  let lo := TwoSAT.computableInPolyTime_solve.comp (snd N both).fst'
  let hi := TwoSAT.computableInPolyTime_solve.comp (snd N both).snd'
  have choose : ComputableInPolyTime
      (fun d : Decision => if TwoSAT.solve d.2.1 && TwoSAT.solve d.2.2 then some d else none) D (encOption D) :=
    (bool_and' lo hi).ite (optionSome D) (const none)
  exact (choose.comp cert).of_enc_eq (fun _ => rfl)

theorem discover_poly : ComputableInPolyTime discover IS (encOption D) :=
  findSome_poly (offer := fun p v => tryPivot p v) proposed_poly try_pivot_poly

attribute [local irreducible] CNF.restrict PolarityChange.formula HornSAT.solve in
private theorem horn_branch_poly :
    ComputableInPolyTime (fun p : Rows × (Lit × Rows) => hornBranch p.1 p.2.1.1 p.2.1.2 p.2.2)
      (encPair C (encPair L C)) B := by
  let input := fst C (encPair L C)
  let data := snd C (encPair L C)
  have after : ComputableInPolyTime (fun p : Rows × (Lit × Rows) => p.1.restrict p.2.1.1 p.2.1.2)
      (encPair C (encPair L C)) C := TwoTerminal.restrict_poly.comp (input.prod data.fst')
  exact (HornSAT.computableInPolyTime_solve.comp
    (Orientation.paint_poly.comp (data.snd'.prod after))).of_enc_eq (fun _ => rfl)

theorem evaluate_poly :
    ComputableInPolyTime (fun p : Rows × Decision => evaluate p.1 p.2) (encPair C D) B := by
  let f := fst C D
  let d := snd C D
  let pin (bit : Bool) := d.fst'.prod (const (encOut := B) bit)
  let lo := horn_branch_poly.comp (f.prod ((pin false).prod d.snd'.fst'))
  let hi := horn_branch_poly.comp (f.prod ((pin true).prod d.snd'.snd'))
  exact bool_or' lo hi

private theorem decide_split_poly : ComputableInPolyTime decideSplit C O := by
  let find := discover_poly.comp (pack_poly.comp recorded_poly)
  let apply := (optionSome B).comp evaluate_poly
  exact (optionElimWithInput (body := fun f d => some (evaluate f d)) find (const none) apply).of_enc_eq
    (fun f => by
      simp only [decideSplit,Function.comp_apply]
      cases discover (pack (recorded f)) <;> rfl)

attribute [local irreducible] narrow decideSplit SameScopeTrim.BinaryClosure.ClosedHorn.ready in
theorem run_poly : ComputableInPolyTime run C O :=
  narrow_poly.ite (decide_split_poly.comp SameScopeTrim.BinaryClosure.ClosedHorn.ready_poly) (const none)

theorem phase_recover_poly : ComputableInPolyTime phaseRecover C (encOption C) :=
  (beq (run_poly.comp Phase.board_poly) (const (some true))).ite
    ((optionSome C).comp PinnedBalancedPadding.strip_poly) (const none)

attribute [local irreducible] narrow phaseRecover SameScopeTrim.BinaryClosure.ClosedHorn.solve in
private theorem try_phase_poly : ComputableInPolyTime tryPhase C O := by
  let recover :=
    optionElimWithInput (body := fun (_ : Rows) g => PinnedBalancedPadding.Phases.solve g)
      phase_recover_poly (const none) (Phase.solve_poly.comp (snd C C))
  exact (narrow_poly.ite recover (const none)).of_enc_eq (fun f => by
    unfold tryPhase
    cases narrow f
    · rfl
    · simp only [ite_true]
      cases phaseRecover f <;> rfl)

attribute [local irreducible] run tryPhase in
private theorem try_local_poly : ComputableInPolyTime tryLocal C O :=
  (optionElimWithInput (body := fun (_ : Rows) b => some b) run_poly try_phase_poly
    ((optionSome B).comp (snd C B))).of_enc_eq (fun f => by
      unfold tryLocal
      cases run f <;> rfl)

attribute [local irreducible] SameScopeTrim.BinaryClosure.ClosedHorn.solve tryLocal in
theorem solve_poly : ComputableInPolyTime solve C O :=
  (optionElimWithInput (body := fun (_ : Rows) b => some b) Prepared.solve_poly try_local_poly
    ((optionSome B).comp (snd C B))).of_enc_eq (fun f => by
      unfold solve
      cases SameScopeTrim.BinaryClosure.ClosedHorn.solve f <;> rfl)

#print axioms pack_poly
#print axioms branch_poly
#print axioms discover_poly
#print axioms run_poly
#print axioms phase_recover_poly
#print axioms solve_poly

end CanonicalResidual.ConditionalHornPairs
