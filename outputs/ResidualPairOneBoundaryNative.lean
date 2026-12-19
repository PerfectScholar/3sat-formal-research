import ResidualPairOneBoundarySweep
import ResidualProbeSharedSeedPairCoverEliminateBlockOrderNative

namespace CanonicalResidual.PairProjection.OneBoundary

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)

set_option maxHeartbeats 1550000
set_option maxRecDepth 5200

private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev F := encCNF
private abbrev I := encInput
private abbrev Ends := encPair N N
private abbrev Names := encList N
private abbrev OF := encOption F

theorem boundary_poly : ComputableInPolyTime boundary I Names := by
  let names := (CNF.computableInPolyTime_distinctVars N).comp localRows_poly
  let ends := (fst I N).snd'
  let name := snd I N
  let different := bool_and' (bool_not.comp (beq name ends.fst')) (bool_not.comp (beq name ends.snd'))
  exact filterWithInput (test := fun (p : Input) v => (v != p.2.1) && (v != p.2.2)) names different

private theorem evalPoint_poly (b : Bool) :
    ComputableInPolyTime (fun p : CNF Nat × Nat => p.1.eval (point p.2 b)) (encPair F N) B := by
  let base := encPair F N
  let inner := encPair base R
  let row := fst inner L
  let l := snd inner L
  let place := row.fst'.snd'
  let truth := bool_and' (const b) (beq l.fst' place)
  let literal := beq truth l.snd'
  have check : ComputableInPolyTime (fun p : (CNF Nat × Nat) × Clause Nat => p.2.eval (point p.1.2 b))
      inner B :=
    anyWithInput (test := fun (p : (CNF Nat × Nat) × Clause Nat) (l : Literal Nat) =>
      l.eval (point p.1.2 b)) (snd base R) literal
  exact allWithInput (test := fun (p : CNF Nat × Nat) (c : Clause Nat) => c.eval (point p.2 b))
    (fst F N) check

private theorem canExtendPoint_poly (b : Bool) :
    ComputableInPolyTime (fun p : Input × Nat => canExtend p.1 (point p.2 b)) (encPair I N) B := by
  let pointIndex := snd I N
  let action (x y : Bool) := (evalPoint_poly b).comp (((phase_poly x y).comp (fst I N)).prod pointIndex)
  exact bool_or' (bool_or' (action false false) (action false true))
    (bool_or' (action true false) (action true true))

private abbrev Pattern := encPair N (encPair B B)

private theorem emit_poly : ComputableInPolyTime (fun p : Nat × Bool × Bool => emit p.1 p.2.1 p.2.2)
    Pattern F := by
  let index := fst N (encPair B B)
  let flags := snd N (encPair B B)
  let unit (b : Bool) := cons' (cons' (index.prod (const (encOut := B) b)) (const (encOut := R) []))
    (const (encOut := F) [])
  let table := flags.fst'.ite (flags.snd'.ite (const []) (unit false))
    (flags.snd'.ite (unit true) (const [[]]))
  exact table.of_enc_eq (fun p => by cases p.2.1 <;> cases p.2.2 <;> rfl)

private abbrev TableInput := encPair I Names

theorem summaryOn_poly :
    ComputableInPolyTime (fun p : Input × List Nat => summaryOn p.1 p.2) TableInput OF := by
  let p := fst I Names
  let outer := snd I Names
  let atMostOne := unary_le' ((length_list N).comp outer) (const 1)
  let empty := beq outer (const (encOut := Names) [])
  let v := listGetD_binary (encA := N) 0 outer (const (encOut := N) 0)
  let bit := (canExtendPoint_poly false).comp (p.prod (const (encOut := N) 0))
  let closed := emit_poly.comp ((const (encOut := N) 0).prod (bit.prod bit))
  let points := p.prod v
  let opens := emit_poly.comp (v.prod (((canExtendPoint_poly false).comp points).prod
    ((canExtendPoint_poly true).comp points)))
  let someF := optionSome F
  let run := atMostOne.ite (empty.ite (someF.comp closed) (someF.comp opens)) (const none)
  exact run.of_enc_eq (fun p => by
    rcases p with ⟨base,outer⟩
    rcases outer with _ | ⟨v,_ | ⟨w,tail⟩⟩ <;> rfl)

theorem summary_poly : ComputableInPolyTime summary I OF :=
  summaryOn_poly.comp (id'.prod boundary_poly)

theorem contract_poly : ComputableInPolyTime contract I OF :=
  optionMapWithInput (f := fun p out => outsideRows p ++ out) summary_poly
    (listAppend' (outsideRows_poly.comp (fst I F)) (snd I F))

theorem pairs_poly : ComputableInPolyTime pairs F (encList Ends) := by
  let vars := CNF.computableInPolyTime_distinctVars N
  let inner := encPair Names N
  let source := fst Names N
  let captured := (fst inner N).snd'
  have emitPair : ComputableInPolyTime (fun p : (List Nat × Nat) × Nat => (p.1.2,p.2))
      (encPair inner N) Ends := captured.prod (snd inner N)
  have make : ComputableInPolyTime (fun p : List Nat × Nat => p.1.map (fun v => (p.2,v)))
      inner (encList Ends) :=
    mapWithInput (f := fun (p : List Nat × Nat) (v : Nat) => (p.2,v)) source emitPair
  have both : ComputableInPolyTime (fun names : List Nat => names.flatMap
      (fun a => names.map (fun b => (a,b)))) Names (encList Ends) :=
    flatMapWithInput (f := fun (names : List Nat) (a : Nat) => names.map (fun b => (a,b))) id' make
  exact both.comp vars

theorem next_poly : ComputableInPolyTime next F OF :=
  findSome_poly (offer := fun f p => contract (f,p)) pairs_poly contract_poly

theorem step_poly : ComputableInPolyTime step F F := by
  let run := optionElimWithInput (body := fun (_ : CNF Nat) (out : CNF Nat) => out)
    next_poly id' (snd F F)
  exact run.of_enc_eq (fun f => by cases h : next f <;> simp [step,h])

private theorem append_bits (f g : CNF Nat) : (F (f ++ g)).length = (F f).length + (F g).length := by
  change (encList R (f ++ g)).length = (encList R f).length + (encList R g).length
  simp only [length_encList,List.map_append,List.sum_append]

private theorem singleton_bits {r c : Clause Nat} {f : CNF Nat} (used : c ∈ f)
    (bound : (R r).length ≤ (R c).length) : (F [r]).length ≤ (F f).length := by
  have one : (F [r]).length ≤ (F [c]).length := by
    change (encList R [r]).length ≤ (encList R [c]).length
    rw [length_encList R [r],length_encList R [c]]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
    omega
  exact one.trans (length_encList_sublist R (List.singleton_sublist.mpr used))

private theorem summary_bits {p : Input} {raw : CNF Nat} (hit : summary p = some raw)
    (keepsSome : ∃ c,c ∈ localRows p) : (F raw).length ≤ (F (localRows p)).length := by
  rcases summary_shape hit with rfl | rfl | ⟨v,visible,b,rfl⟩
  · exact Nat.zero_le _
  · obtain ⟨c,hc⟩ := keepsSome
    exact singleton_bits hc (Nat.zero_le _)
  · obtain ⟨c,hc,s,lit⟩ := CNF.mem_vars.mp (mem_boundary.mp visible).1
    apply singleton_bits hc
    have same : (R [(v,b)]).length = (R [(v,s)]).length := by
      simp [BatchBinary.encLit,encBool_apply]
    rw [same]
    exact length_encList_sublist L (List.singleton_sublist.mpr lit)

theorem step_encoding (f : CNF Nat) : (F (step f)).length ≤ (F f).length := by
  cases h : next f with
  | none => simp [step,h]
  | some out =>
    obtain ⟨p,inPairs,hit⟩ := next_some h
    obtain ⟨table,actual,rfl⟩ := Option.map_eq_some_iff.mp hit
    have touched := local_contains_left (p := (f,p)) (mem_pairs.mp inPairs).1
    have small := summary_bits actual touched
    have partition : (F (localRows (f,p) ++ outsideRows (f,p))).length = (F f).length := by
      change (encList R (localRows (f,p) ++ outsideRows (f,p))).length = (encList R f).length
      simp only [length_encList]
      exact ((List.filter_append_perm (touches p) f).map _).sum_eq
    rw [append_bits] at partition
    simp only [step,h,Option.getD_some,append_bits]
    omega

theorem reduce_poly : ComputableInPolyTime reduce F F := by
  let count := (length_list N).comp (CNF.computableInPolyTime_distinctVars N)
  exact iterate_of_bounded_growth count id' step_poly (growth := 0) (by
    intro f
    simpa only [Nat.add_zero] using step_encoding f)

end CanonicalResidual.PairProjection.OneBoundary
