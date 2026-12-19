import ResidualPairThreeBoundarySweep
import ResidualPairTwoBoundaryNative
import ResidualPhaseRelativeBorderNative

namespace CanonicalResidual.PairProjection.ThreeBoundary

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open OneBoundary (boundary_poly pairs_poly)
open CanonicalResidual.ProjectionWidth.RelativeBorder
  (Border Phase phases patch hull evalTable hull_poly evalTable_poly candidate_count)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)

set_option maxHeartbeats 2200000
set_option maxRecDepth 6200

private abbrev N := encNat
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev F := encCNF
private abbrev I := encInput
private abbrev E := encPair N (encPair N N)
private abbrev S := encPair B (encPair B B)
private abbrev P := encList S
private abbrev Names := encList N
private abbrev OF := encOption F

private theorem evalAssignment_poly :
    ComputableInPolyTime (fun q : CNF Nat × Border × Phase => q.1.eval (assignment q.2.1 q.2.2))
      (encPair F (encPair E S)) B := by
  let info := encPair E S
  let base := encPair F info
  let row := encPair base R
  let input := (fst row L).fst'.snd'
  let l := snd row L
  let e := input.fst'
  let s := input.snd'
  let b := (beq l.fst' e.fst').ite s.fst' ((beq l.fst' e.snd'.fst').ite s.snd'.fst'
    ((beq l.fst' e.snd'.snd').ite s.snd'.snd' (const false)))
  have lit : ComputableInPolyTime (fun q : ((CNF Nat × Border × Phase) × Clause Nat) × Literal Nat =>
      q.2.eval (assignment q.1.1.2.1 q.1.1.2.2)) (encPair row L) B :=
    (beq b l.snd').of_enc_eq (fun q => by
      simp [Literal.eval,assignment,patch,Function.update_apply])
  have check : ComputableInPolyTime (fun q : (CNF Nat × Border × Phase) × Clause Nat =>
      q.2.eval (assignment q.1.2.1 q.1.2.2)) row B :=
    anyWithInput (test := fun (q : (CNF Nat × Border × Phase) × Clause Nat) (l : Literal Nat) =>
      l.eval (assignment q.1.2.1 q.1.2.2)) (snd base R) lit
  exact allWithInput (test := fun (q : CNF Nat × Border × Phase) (c : Clause Nat) =>
    c.eval (assignment q.2.1 q.2.2)) (fst F info) check

theorem positive_poly :
    ComputableInPolyTime (fun q : Input × Border => positive q.1 q.2) (encPair I E) P := by
  let parent := encPair I E
  let request := fst parent S
  let state := request.snd'.prod (snd parent S)
  let test (x y : Bool) := evalAssignment_poly.comp (((phase_poly x y).comp request.fst').prod state)
  let pass := bool_or' (bool_or' (test false false) (test false true))
    (bool_or' (test true false) (test true true))
  exact filterWithInput (test := fun (q : Input × Border) (s : Phase) =>
    OneBoundary.canExtend q.1 (assignment q.2 s)) (const phases) pass

private theorem block_poly : ComputableInPolyTime (fun q : Border × Phase => block q.1 q.2)
    (encPair E S) R := by
  let e := fst E S
  let s := snd E S
  exact cons' (e.fst'.prod (bool_not.comp s.fst'))
    (cons' (e.snd'.fst'.prod (bool_not.comp s.snd'.fst'))
      (cons' (e.snd'.snd'.prod (bool_not.comp s.snd'.snd')) (const [])))

theorem compile_poly :
    ComputableInPolyTime (fun q : Border × List Phase => compile q.1 q.2) (encPair E P) F := by
  let input := encPair E P
  let shared := encPair input F
  let i := fst shared S
  let phase := snd shared S
  let pos := i.fst'.snd'
  let e := i.fst'.fst'
  let accepted := evalTable_poly.comp ((e.prod phase).prod i.snd')
  let excluded := bool_and' (bool_not.comp (contains pos phase)) accepted
  have misses : ComputableInPolyTime (fun q : (Border × List Phase) × CNF Nat =>
      phases.filter fun s => !q.1.2.contains s && evalTable q.1.1 s q.2) shared P :=
    filterWithInput (test := fun (q : (Border × List Phase) × CNF Nat) (s : Phase) =>
      !q.1.2.contains s && evalTable q.1.1 s q.2) (const phases) excluded
  let need := (fst shared S).fst'.fst'.prod (snd shared S)
  let rows := mapWithInput (f := fun (q : (Border × List Phase) × CNF Nat) s => block q.1.1 s)
    misses (block_poly.comp need)
  exact (listAppend' (snd input F) rows).comp (id'.prod hull_poly)

theorem summaryOn_poly :
    ComputableInPolyTime (fun q : Input × List Nat => summaryOn q.1 q.2) (encPair I Names) OF := by
  let p := fst I Names
  let outer := snd I Names
  let size := (length_list N).comp outer
  let three := beq size (const (encOut := encUnary) 3)
  let nth (i : Nat) := listGetD_binary (encA := N) 0 outer (const i)
  let e := (nth 0).prod ((nth 1).prod (nth 2))
  let result := (optionSome F).comp (compile_poly.comp (e.prod (positive_poly.comp (p.prod e))))
  let machine := three.ite result TwoBoundary.summaryOn_poly
  exact machine.of_enc_eq (fun q => by
    obtain ⟨base,outer⟩ := q
    rcases outer with _ | ⟨u,_ | ⟨v,_ | ⟨w,_ | ⟨x,tail⟩⟩⟩⟩ <;> rfl)

theorem summary_poly : ComputableInPolyTime summary I OF :=
  summaryOn_poly.comp (id'.prod boundary_poly)

theorem contract_poly : ComputableInPolyTime contract I OF :=
  optionMapWithInput (f := fun p out => outsideRows p ++ out) summary_poly
    (listAppend' (outsideRows_poly.comp (fst I F)) (snd I F))

theorem next_poly : ComputableInPolyTime next F OF :=
  findSome_poly (offer := fun f p => contract (f,p)) pairs_poly contract_poly

theorem step_poly : ComputableInPolyTime step F F := by
  let run := optionElimWithInput (body := fun (_ : CNF Nat) (out : CNF Nat) => out)
    next_poly id' (snd F F)
  exact run.of_enc_eq (fun f => by cases h : next f <;> simp [step,h])

private abbrev growth (f : CNF Nat) : Nat := 1128 * (F f).length + 1457

theorem summary_length {p : Input} {out : CNF Nat} (found : summary p = some out) :
    out.length ≤ 47 := by
  rcases summary_shape found with older | ⟨e,shape,rfl⟩
  · rcases h : OneBoundary.boundary p with _ | ⟨u,_ | ⟨v,_ | ⟨w,tail⟩⟩⟩
    · have old : OneBoundary.summary p = some out := by
        simpa [TwoBoundary.summary,TwoBoundary.summaryOn,OneBoundary.summary,h] using older
      rcases OneBoundary.summary_shape old with rfl | rfl | ⟨_,_,_,rfl⟩ <;> simp
    · have old : OneBoundary.summary p = some out := by
        simpa [TwoBoundary.summary,TwoBoundary.summaryOn,OneBoundary.summary,h] using older
      rcases OneBoundary.summary_shape old with rfl | rfl | ⟨_,_,_,rfl⟩ <;> simp
    · simp only [TwoBoundary.summary,h,TwoBoundary.summaryOn,Option.some.injEq] at older
      rw [← older]
      exact (TwoBoundary.emit_length _ _).trans (by decide)
    · simp [TwoBoundary.summary,TwoBoundary.summaryOn,OneBoundary.summaryOn,h] at older
  · have binary : (hull e (positive p e)).length ≤ 43 :=
      (List.length_filter_le _ _).trans_eq (candidate_count e)
    have other := uncovered_length_le_four (boundary_distinct shape) (positive p e)
    simp only [compile,List.length_append,List.length_map]
    omega

private theorem summary_bits {original : CNF Nat} {p : Input} {out : CNF Nat}
    (found : summary p = some out) (active : p.1.distinctVars ⊆ original.distinctVars) :
    (F out).length ≤ growth original := by
  have limit (c : Clause Nat) (hc : c ∈ out) :
      (R c).length ≤ 3 * (4 * (F original).length + 5) := by
    have lit (l : Literal Nat) (hl : l ∈ c) : (L l).length ≤ 2 * (F original).length + 2 := by
      obtain ⟨v,s⟩ := l
      have vOut : v ∈ out.vars := CNF.mem_vars.mpr ⟨c,hc,s,hl⟩
      have vLocal := (OneBoundary.mem_boundary.mp (summary_names found vOut)).1
      obtain ⟨r,hr,b,hb⟩ := CNF.mem_vars.mp vLocal
      have vCurrent : v ∈ p.1.vars := CNF.mem_vars.mpr ⟨r,(List.mem_filter.mp hr).1,b,hb⟩
      have vOriginal := CNF.mem_distinctVars.mp (active (CNF.mem_distinctVars.mpr vCurrent))
      obtain ⟨d,hd,t,ht⟩ := CNF.mem_vars.mp vOriginal
      have size : (N v).length ≤ (F original).length := calc
        _ ≤ (L (v,t)).length := length_le_encPair_left N B _
        _ ≤ (R d).length := SizedListEncoding.length_elem_le d _ ht
        _ ≤ (F original).length := SizedListEncoding.length_elem_le (encL := encList R) original d hd
      change (encPair N B (v,s)).length ≤ _
      rw [length_encPair]
      simp only [encBool_apply,List.length_singleton]
      omega
    have bound := length_encList_le L c lit
    have count := Nat.mul_le_mul_right (4 * (F original).length + 5) (summary_row_width found hc)
    rw [show 2 * (2 * (F original).length + 2) + 1 = 4 * (F original).length + 5 by omega] at bound
    exact bound.trans count
  have bound := length_encList_le R out limit
  have count := Nat.mul_le_mul_right (2 * (3 * (4 * (F original).length + 5)) + 1) (summary_length found)
  exact bound.trans (count.trans_eq (by simp [growth]; omega))

theorem step_bits {original f : CNF Nat} (active : f.distinctVars ⊆ original.distinctVars) :
    (F (step f)).length ≤ (F f).length + growth original := by
  cases h : next f with
  | none => simp [step,h]
  | some out =>
    obtain ⟨p,_,found⟩ := next_some h
    obtain ⟨reduced,checked,rfl⟩ := Option.map_eq_some_iff.mp found
    have old : (F (outsideRows (f,p))).length ≤ (F f).length :=
      length_encList_sublist R List.filter_sublist
    have add := summary_bits checked active
    simpa only [step,h,Option.getD_some,encCNF,encList_append,List.length_append] using
      Nat.add_le_add old add

theorem reduce_poly : ComputableInPolyTime reduce F F := by
  let count := (length_list N).comp (CNF.computableInPolyTime_distinctVars N)
  have grows : PolyBounded (fun f : CNF Nat => (F f).length) growth :=
    ((PolyBounded.const 1128).mul .self).add (.const 1457)
  exact (iterate_spec count id' step_poly
    (fun f i g => g.distinctVars ⊆ f.distinctVars ∧ (F g).length ≤ (F f).length + i * growth f)
    (fun f => ⟨fun _ h => h,by simp⟩)
    (fun f i g _ h => ⟨fun _ v => h.1 (step_vars g v),by
      simpa only [Nat.add_mul,Nat.one_mul,Nat.add_assoc] using
        (step_bits h.1).trans (Nat.add_le_add_right h.2 (growth f))⟩)
    (PolyBounded.self.add (count.polyBounded.mul grows))
    (fun _ _ _ hi h => h.2.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hi) _))).1

end CanonicalResidual.PairProjection.ThreeBoundary
