import ResidualPairFourBoundarySweep
import ResidualPairThreeBoundaryNative

namespace CanonicalResidual.PairProjection.FourBoundary

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open OneBoundary (boundary_poly pairs_poly)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)

set_option maxHeartbeats 2800000
set_option maxRecDepth 6500

private abbrev N := encNat
private abbrev B := encBool
private abbrev A := encPair B B
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev F := encCNF
private abbrev I := encInput
private abbrev E := encPair N (encPair N (encPair N N))
private abbrev S := encPair B (encPair B (encPair B B))
private abbrev P := encList S
private abbrev O := encList (encPair S B)
private abbrev Names := encList N
private abbrev OF := encOption F

private theorem coordinate_poly {X : Type} (C : X ↪ List Bool) :
    ComputableInPolyTime (fun q : (X × X × X × X) × Axis => coordinate q.1 q.2)
      (encPair (encPair C (encPair C (encPair C C))) A) C := by
  let tuple := encPair C (encPair C (encPair C C))
  let e := fst tuple A
  let d := snd tuple A
  let run := d.fst'.ite (d.snd'.ite e.snd'.snd'.snd' e.snd'.snd'.fst')
    (d.snd'.ite e.snd'.fst' e.fst')
  exact run.of_enc_eq (fun q => by obtain ⟨e,a,b⟩ := q; cases a <;> cases b <;> rfl)

private theorem flip_poly : ComputableInPolyTime (fun q : Phase × Axis => flip q.1 q.2) (encPair S A) S := by
  let s := fst S A
  let d := snd S A
  let changeAt (a : Axis) {read : Phase × Axis → Bool}
      (bit : ComputableInPolyTime read (encPair S A) B) :=
    (beq d (const a)).ite (bool_not.comp bit) bit
  let run := (changeAt (false,false) s.fst').prod ((changeAt (false,true) s.snd'.fst').prod
    ((changeAt (true,false) s.snd'.snd'.fst').prod (changeAt (true,true) s.snd'.snd'.snd')))
  exact run.of_enc_eq (fun q => by obtain ⟨s,a,b⟩ := q; cases a <;> cases b <;> rfl)

private theorem edge_poly :
    ComputableInPolyTime (fun q : Border × Phase × Axis => edge q.1 q.2.1 q.2.2)
      (encPair E (encPair S A)) R := by
  let base := encPair E (encPair S A)
  let root := fst base A
  let j := snd base A
  let take := bool_not.comp (beq j root.snd'.snd')
  let chosen := filterWithInput (test := fun (q : Border × Phase × Axis) (j : Axis) => j != q.2.2)
    (const axes) take
  let word := (coordinate_poly N).comp (root.fst'.prod j)
  let sign := bool_not.comp ((coordinate_poly B).comp (root.snd'.fst'.prod j))
  exact mapWithInput (f := fun (q : Border × Phase × Axis) j => (coordinate q.1 j,!coordinate q.2.1 j))
    chosen (word.prod sign)

private theorem neighbor_poly :
    ComputableInPolyTime (fun q : List Phase × Phase => neighbor q.1 q.2)
      (encPair P S) (encOption A) := by
  let base := encPair P S
  let q := fst base A
  let d := snd base A
  let around := flip_poly.comp (q.snd'.prod d)
  let away := bool_not.comp (contains q.fst' around)
  let trial := away.ite ((optionSome A).comp d) (const none)
  let choose := findSome_poly (offer := fun (q : List Phase × Phase) (d : Axis) =>
    if !q.1.contains (flip q.2 d) then some d else none) (const axes) trial
  exact choose.of_enc_eq (fun q => by
    simp only [neighbor,axes,List.findSome?,List.find?]
    cases h0 : q.1.contains (flip q.2 (false,false)) <;>
      cases h1 : q.1.contains (flip q.2 (false,true)) <;>
      cases h2 : q.1.contains (flip q.2 (true,false)) <;>
      cases h3 : q.1.contains (flip q.2 (true,true)) <;> simp)

theorem compile_poly :
    ComputableInPolyTime (fun q : Border × List Phase × List Phase => compile q.1 q.2.1 q.2.2)
      (encPair E (encPair P P)) OF := by
  let base := encPair E (encPair P P)
  let root := fst base S
  let s := snd base S
  let good := root.snd'.fst'
  let search := neighbor_poly.comp (good.prod s)
  let check := bool_and' (bool_not.comp (contains good s)) (optionIsSome search)
  let bad := (snd E (encPair P P)).snd'
  let ready := allWithInput (test := fun (q : Border × List Phase × List Phase) s =>
    !q.2.1.contains s && (neighbor q.2.1 s).isSome) bad check
  let pick := optionElimWithInput (body := fun (_ : (Border × List Phase × List Phase) × Phase) d => d)
    search (const (false,false)) (snd (encPair base S) A)
  have picked : ComputableInPolyTime (fun q : (Border × List Phase × List Phase) × Phase =>
      (neighbor q.1.2.1 q.2).getD (false,false)) (encPair base S) A :=
    pick.of_enc_eq (fun q => by
      change A ((neighbor q.1.2.1 q.2).getD _) = A ((neighbor q.1.2.1 q.2).elim _ id)
      cases neighbor q.1.2.1 q.2 <;> rfl)
  let row := edge_poly.comp (root.fst'.prod (s.prod picked))
  let rows := mapWithInput (f := fun (q : Border × List Phase × List Phase) s =>
     edge q.1 s ((neighbor q.2.1 s).getD (false,false))) bad row
  exact (ready.ite ((optionSome F).comp rows) (const none)).of_enc_eq (fun q => by
    obtain ⟨e,g,b⟩ := q
    cases h : offer g b <;> rfl)

private theorem visible_poly :
    ComputableInPolyTime (fun q : Input × Border => visible q.1 q.2) (encPair I E) F := by
  let base := encPair I E
  let row := encPair base R
  let e := (fst row L).fst'.snd'
  let n := cons' e.fst' (cons' e.snd'.fst' (cons' e.snd'.snd'.fst'
    (cons' e.snd'.snd'.snd' (const (encOut := Names) []))))
  let l := snd row L
  let fits := allWithInput (test := fun (q : (Input × Border) × Clause Nat) (lit : Literal Nat) =>
    (names q.1.2).contains lit.1) (snd base R) (contains n l.fst')
  exact filterWithInput (test := fun (q : Input × Border) (c : Clause Nat) =>
    c.all fun l => (names q.2).contains l.1) (outsideRows_poly.comp (fst I E)) fits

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
  let value := (beq l.fst' e.fst').ite s.fst' ((beq l.fst' e.snd'.fst').ite s.snd'.fst'
    ((beq l.fst' e.snd'.snd'.fst').ite s.snd'.snd'.fst'
      (bool_and' (beq l.fst' e.snd'.snd'.snd') s.snd'.snd'.snd')))
  have lit : ComputableInPolyTime (fun q : ((CNF Nat × Border × Phase) × Clause Nat) × Literal Nat =>
      q.2.eval (assignment q.1.1.2.1 q.1.1.2.2)) (encPair row L) B := beq value l.snd'
  have check : ComputableInPolyTime (fun q : (CNF Nat × Border × Phase) × Clause Nat =>
      q.2.eval (assignment q.1.2.1 q.1.2.2)) row B :=
    anyWithInput (test := fun (q : (CNF Nat × Border × Phase) × Clause Nat) (l : Literal Nat) =>
      l.eval (assignment q.1.2.1 q.1.2.2)) (snd base R) lit
  exact allWithInput (test := fun (q : CNF Nat × Border × Phase) (c : Clause Nat) =>
    c.eval (assignment q.2.1 q.2.2)) (fst F info) check

theorem observe_poly :
    ComputableInPolyTime (fun q : Input × Border => observe q.1 q.2) (encPair I E) O := by
  let info := encPair I E
  let base := encPair info F
  let i := fst base S
  let state := snd base S
  let e := i.fst'.snd'
  let liveTest := evalAssignment_poly.comp (i.snd'.prod (e.prod state))
  let active := filterWithInput (test := fun (q : (Input × Border) × CNF Nat) (s : Phase) =>
    q.2.eval (assignment q.1.2 s)) (const phases) liveTest
  let test (x y : Bool) := evalAssignment_poly.comp (((phase_poly x y).comp i.fst'.fst').prod (e.prod state))
  let possible := bool_or' (bool_or' (test false false) (test false true))
    (bool_or' (test true false) (test true true))
  let fill := mapWithInput (f := fun (q : (Input × Border) × CNF Nat) (s : Phase) =>
    (s,OneBoundary.canExtend q.1.1 (assignment q.1.2 s))) active (state.prod possible)
  exact fill.comp (id'.prod visible_poly)

private theorem tagged_poly (value : Bool) : ComputableInPolyTime (fun seen => tagged seen value) O P :=
  (ComputableInPolyTime.map (fst S B)).comp (filter (beq (snd S B) (const value)))

theorem tryFour_poly :
    ComputableInPolyTime (fun q : Input × Border => tryFour q.1 q.2) (encPair I E) OF := by
  let frame := encPair I E
  let seen := snd frame O
  let request := (fst frame O).snd'.prod (((tagged_poly true).comp seen).prod ((tagged_poly false).comp seen))
  exact (compile_poly.comp request).comp (id'.prod observe_poly)

theorem summaryOn_poly :
    ComputableInPolyTime (fun q : Input × List Nat => summaryOn q.1 q.2) (encPair I Names) OF := by
  let p := fst I Names
  let outer := snd I Names
  let size := (length_list N).comp outer
  let four := beq size (const (encOut := encUnary) 4)
  let nth (i : Nat) := listGetD_binary (encA := N) 0 outer (const i)
  let e := (nth 0).prod ((nth 1).prod ((nth 2).prod (nth 3)))
  let machine := four.ite (tryFour_poly.comp (p.prod e)) ThreeBoundary.summaryOn_poly
  exact machine.of_enc_eq (fun q => by
    obtain ⟨base,outer⟩ := q
    rcases outer with _ | ⟨u,_ | ⟨v,_ | ⟨w,_ | ⟨x,_ | ⟨y,tail⟩⟩⟩⟩⟩ <;> rfl)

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
  rcases summary_shape found with old | ⟨e,_,hit⟩
  · exact ThreeBoundary.summary_length old
  · have count := (compile_shape hit).1
    have bound : (tagged (observe p e) false).length ≤ 16 := by
      unfold tagged observe
      simp only [List.length_map]
      exact (List.length_filter_le ..).trans (by
        rw [List.length_map]
        exact (List.length_filter_le ..).trans (by decide : phases.length ≤ 16))
    exact count.le.trans (bound.trans (by decide))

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

end CanonicalResidual.PairProjection.FourBoundary
