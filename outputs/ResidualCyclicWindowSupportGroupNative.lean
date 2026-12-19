import ResidualCyclicWindowSupportGroup

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.NAE.LowOccurrence (Formula)
open CanonicalResidual.NAE.LowOccurrence.NeutralWires
open CanonicalResidual.NAE.LowOccurrence.NeutralWires.AffineGuide
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)
open CommonNeighbors (proposed_poly)

set_option maxRecDepth 22500
set_option maxHeartbeats 6400000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev C := encCNF
private abbrev L := encPair N B
private abbrev R := encClause N
private abbrev Ns := encList N
private abbrev K := encPair N (encPair N N)
private abbrev Ks := encList K
private abbrev S := encPair B (encPair B B)
private abbrev Ss := encList S
private abbrev Q := encPair N (encPair N (encPair N N))
private abbrev T := encList (encPair S S)
private abbrev Entry := encPair Q T
private abbrev BankCode := encList Entry
private abbrev J := encPair K (encPair C C)
private abbrev O := encOption B

theorem scope_names_poly : ComputableInPolyTime scopeNames K Ns := by
  let x := fst N (encPair N N)
  let rest := snd N (encPair N N)
  exact cons' x (cons' rest.fst' (cons' rest.snd' (const [])))

private theorem on_scope_poly : ComputableInPolyTime (fun p : Scope × Clause Nat => onScope p.1 p.2)
    (encPair K R) B := by
  let A := encPair K R
  let names := scope_names_poly.comp (fst A L).fst'
  let v := (snd A L).fst'
  exact allWithInput (test := fun (p : Scope × Clause Nat) l => (scopeNames p.1).contains l.1)
    (snd K R) (contains names v)

theorem groupSplit_poly : ComputableInPolyTime (fun p : Formula × Scope => groupSplit p.1 p.2) (encPair C K) J := by
  let A := encPair C K
  let source := fst C K
  let test := on_scope_poly.comp ((fst A R).snd'.prod (snd A R))
  let group := filterWithInput (test := fun (p : Formula × Scope) r => onScope p.2 r) source test
  let core := filterWithInput (test := fun (p : Formula × Scope) r => !(onScope p.2 r)) source (bool_not.comp test)
  exact (snd C K).prod (group.prod core)

private theorem scope_value_poly : ComputableInPolyTime
    (fun p : (Scope × State) × Nat => scopeValue p.1.1 p.1.2 p.2) (encPair (encPair K S) N) B := by
  let A := encPair K S
  let keys := (fst A N).fst'
  let bits := (fst A N).snd'
  let v := snd A N
  let compute := (decide_eq' v keys.fst').ite bits.fst'
    ((decide_eq' v keys.snd'.fst').ite bits.snd'.fst' bits.snd'.snd')
  exact compute.of_enc_eq (fun _ => by simp only [scopeValue,decide_eq_true_eq])

private theorem allowed_row_poly :
    ComputableInPolyTime (fun p : (Scope × State) × Clause Nat => p.2.eval (scopeValue p.1.1 p.1.2))
      (encPair (encPair K S) R) B := by
  let A := encPair K S
  let D := encPair A R
  let l := snd D L
  let value := scope_value_poly.comp ((fst D L).fst'.prod l.fst')
  let one := beq (encA := encPair D L) (encB := B)
    (left := fun p => scopeValue p.1.1.1 p.1.1.2 p.2.1) (right := fun p => p.2.2) value l.snd'
  exact anyWithInput
    (test := fun (p : (Scope × State) × Clause Nat) l => scopeValue p.1.1 p.1.2 l.1 == l.2)
    (snd A R) one

private theorem allowed_bits_poly :
    ComputableInPolyTime (fun p : (Scope × Formula) × State => p.1.2.eval (scopeValue p.1.1 p.2))
      (encPair (encPair K C) S) B := by
  let A := encPair K C
  let D := encPair A S
  let ctx := fst D R
  let atRow := allowed_row_poly.comp ((ctx.fst'.fst'.prod ctx.snd').prod (snd D R))
  exact allWithInput (test := fun (p : (Scope × Formula) × State) (r : Clause Nat) => r.eval (scopeValue p.1.1 p.2))
    (fst A S).snd' atRow

theorem allowedScope_poly : ComputableInPolyTime (fun p : Scope × Formula => allowedScope p.1 p.2)
    (encPair K C) Ss := by
  unfold allowedScope
  exact filterWithInput (test := fun (p : Scope × Formula) (bits : State) => p.2.eval (scopeValue p.1 bits))
    (const (encIn := encPair K C) (encOut := Ss) states) allowed_bits_poly

theorem restrict_bank_poly :
    ComputableInPolyTime (fun p : Literal Nat × Bank => restrictBank p.1 p.2) (encPair L BankCode) BankCode := by
  let A := encPair L BankCode
  let entry := snd A Entry
  let filter := filter_unit_poly.comp ((fst A Entry).fst'.prod entry)
  exact mapWithInput (f := fun (p : Literal Nat × Bank) e => (e.1,filterUnit p.1 e))
    (snd L BankCode) (entry.fst'.prod filter)

theorem acceptsScope_poly : ComputableInPolyTime
    (fun p : Bank × Scope × State => acceptsScope p.1 p.2.1 p.2.2) (encPair BankCode (encPair K S)) B := by
  let A := encPair K S
  let bits := snd BankCode A
  let key := bits.fst'
  let u := key.fst'
  let v := key.snd'.fst'
  let w := key.snd'.snd'
  let pu := u.prod (scope_value_poly.comp (bits.prod u))
  let pv := v.prod (scope_value_poly.comp (bits.prod v))
  let pw := w.prod (scope_value_poly.comp (bits.prod w))
  let bw := restrict_bank_poly.comp (pw.prod (fst BankCode A))
  let bv := restrict_bank_poly.comp (pv.prod bw)
  let bu := restrict_bank_poly.comp (pu.prod bv)
  exact exhaust_code_poly.comp ((map (snd Q T)).comp bu)

private theorem group_body_poly : ComputableInPolyTime
    (fun p : (Bank × Scope) × List State => p.2.any (acceptsScope p.1.1 p.1.2))
    (encPair (encPair BankCode K) Ss) B := by
  let A := encPair BankCode K
  let D := encPair A Ss
  let fixed := (fst D S).fst'
  let run := acceptsScope_poly.comp (fixed.fst'.prod (fixed.snd'.prod (snd D S)))
  exact anyWithInput (test := fun (p : (Bank × Scope) × List State) bits => acceptsScope p.1.1 p.1.2 bits)
    (snd A Ss) run

theorem inspectGroup_poly : ComputableInPolyTime
    (fun p : GroupJob × List Nat => inspectGroup p.1 p.2) (encPair J Ns) O := by
  let job := fst J Ns
  let coreOrder := job.snd'.snd'.prod (snd J Ns)
  let bank := prepare_poly.comp coreOrder
  let allowed := allowedScope_poly.comp (job.fst'.prod job.snd'.fst')
  let verdict := group_body_poly.comp ((bank.prod job.fst').prod allowed)
  exact (valid_poly.comp coreOrder).ite ((optionSome B).comp verdict) (const none)

theorem recoverGroup_poly : ComputableInPolyTime recoverGroup J O :=
  findSome_poly (proposed_poly.comp (snd K (encPair C C)).snd') inspectGroup_poly

theorem scopeKeys_poly : ComputableInPolyTime scopeKeys Ns Ks := by
  let A := encPair Ns N
  let D := encPair A N
  let ctx := fst D N
  let triple := ctx.fst'.snd'.prod (ctx.snd'.prod (snd D N))
  let last := mapWithInput (f := fun (p : (List Nat × Nat) × Nat) w => (p.1.2,p.2,w))
    (fst A N).fst' triple
  let mid := flatMapWithInput (f := fun (p : List Nat × Nat) v => p.1.map (fun w => (p.2,v,w)))
    (fst Ns N) last
  exact flatMapWithInput (f := fun xs u => xs.flatMap (fun v => xs.map (fun w => (u,v,w)))) id' mid

theorem groupProbe_poly : ComputableInPolyTime groupProbe C O :=
  findSome_poly (scopeKeys_poly.comp (CNF.computableInPolyTime_distinctVars N))
    (recoverGroup_poly.comp groupSplit_poly)

def groupSolve (tailCap : Nat) (f : Formula) : Option Bool :=
  (extraSolve tailCap f).orElse (fun _ => groupProbe f)

theorem groupSolve_exact {tailCap : Nat} {f : Formula} {b : Bool} (found : groupSolve tailCap f = some b) :
    b = true ↔ f.Satisfiable := by
  cases old : extraSolve tailCap f with
  | none => exact groupProbe_exact (by simpa [groupSolve,old] using found)
  | some v => exact extraSolve_exact (old.trans (by simpa [groupSolve,old] using found))

theorem groupSolve_poly (tailCap : Nat) : ComputableInPolyTime (groupSolve tailCap) C O :=
  FourBoundary.Affine.Joint.Mixed.verdictOrElse_poly (extraSolve_poly tailCap) groupProbe_poly

theorem groupSolve_preserves {tailCap : Nat} {f : Formula} {b : Bool} (old : extraSolve tailCap f = some b) :
    groupSolve tailCap f = some b := by simp [groupSolve,old]

def groupDecision (tailCap : Nat) (f : Formula) : Bool :=
  FiveBoundary.widthCheck f && (groupSolve tailCap f).getD false

theorem group_P_eq_NP_of_total_ternary {tailCap : Nat}
    (total : ∀ f : Formula, (∀ row ∈ f,row.length ≤ 3) → ∃ answer,groupSolve tailCap f = some answer)
    {α : Type} (enc : α ↪ List Bool) : P enc = NP enc := by
  have time : ComputableInPolyTime (groupDecision tailCap) C B :=
    bool_and' FiveBoundary.widthCheck_poly (optionGetDWithInput (groupSolve_poly tailCap) (const false))
  apply ThreeSAT_npComplete.P_eq_NP_of_mem_P _ enc
  refine mem_P.mpr ⟨groupDecision tailCap,time,fun f => ?_⟩
  change ((∀ row ∈ f,row.length ≤ 3) ∧ f.Satisfiable) ↔ groupDecision tailCap f = true
  by_cases valid : ∀ row ∈ f,row.length ≤ 3
  · obtain ⟨b,found⟩ := total f valid
    rw [and_iff_right valid]
    simpa [groupDecision,(FiveBoundary.widthCheck_exact f).mpr valid,found] using (groupSolve_exact found).symm
  · have bad : FiveBoundary.widthCheck f = false :=
      Bool.eq_false_of_not_eq_true (fun yes => valid ((FiveBoundary.widthCheck_exact f).mp yes))
    simp [groupDecision,valid,bad]

#print axioms groupSplit_poly
#print axioms allowedScope_poly
#print axioms acceptsScope_poly
#print axioms inspectGroup_poly
#print axioms recoverGroup_poly
#print axioms scopeKeys_poly
#print axioms groupProbe_poly
#print axioms groupSolve_exact
#print axioms groupSolve_poly
#print axioms groupSolve_preserves
#print axioms group_P_eq_NP_of_total_ternary

end CanonicalResidual.SettledCutBarriers.CyclicWindow
