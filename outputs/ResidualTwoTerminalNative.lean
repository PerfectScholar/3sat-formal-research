import ResidualTwoTerminalSearch

/-! Native deterministic time bounds include discovery, all failed offers, and iteration. -/
namespace CanonicalResidual.TwoTerminal

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

private abbrev encLit := BatchBinary.encLit
private abbrev encRow := BatchBinary.encRow
private abbrev encNames := encList encNat
private abbrev encEnds := encPair encNat encNat
private abbrev encSeed := encPair encEnds encNat
private abbrev encRegion := encPair encEnds encNames
private abbrev encInput := encPair encCNF encRegion
private abbrev encPhase := encPair encBool encBool

private theorem touches_poly :
    ComputableInPolyTime (fun p : Names × Clause Nat => touches p.1 p.2)
      (encPair encNames encRow) encBool := by
  let enc := encPair encNames encRow
  exact anyWithInput (snd encNames encRow) (contains (fst enc encLit).fst' (snd enc encLit).fst')

theorem localRows_poly :
    ComputableInPolyTime (fun p : CNF Nat × Names => localRows p.1 p.2)
      (encPair encCNF encNames) encCNF := by
  let enc := encPair encCNF encNames
  exact filterWithInput (fst encCNF encNames)
    (touches_poly.comp ((fst enc encRow).snd'.prod (snd enc encRow)))

theorem outsideRows_poly :
    ComputableInPolyTime (fun p : CNF Nat × Names => outsideRows p.1 p.2)
      (encPair encCNF encNames) encCNF := by
  let enc := encPair encCNF encNames
  exact filterWithInput (fst encCNF encNames)
    (bool_not.comp (touches_poly.comp ((fst enc encRow).snd'.prod (snd enc encRow))))

set_option maxHeartbeats 800000 in
theorem grow_poly :
    ComputableInPolyTime (fun p : CNF Nat × Region => grow p.1 p.2.1 p.2.2) encInput encNames := by
  let form := fst encCNF encRegion
  let region := snd encCNF encRegion
  let names := CNF.computableInPolyTime_distinctVars encNat
  let encData := encPair encInput encNames
  have explored := names.comp (localRows_poly.comp (form.prod region.snd'))
  let data := fst encData encNat
  let v := snd encData encNat
  let old := data.fst'.snd'.snd'
  let border := data.fst'.snd'.fst'
  have keep := contains old v
  have differsLeft := bool_not.comp (beq v border.fst')
  have differsRight := bool_not.comp (beq v border.snd')
  have near := contains data.snd' v
  have accept := bool_or' keep (bool_and' (bool_and' differsLeft differsRight) near)
  have take := filterWithInput
    (test := fun (p : (CNF Nat × Region) × Names) v =>
      p.1.2.2.contains v || ((v != p.1.2.1.1 && v != p.1.2.1.2) && p.2.contains v))
    (names.comp (fst encInput encNames).fst') accept
  have machine := take.comp' (id'.prod explored)
  exact machine.of_enc_eq (fun _ => rfl)

theorem flood_poly (k : Nat) :
    ComputableInPolyTime (fun p : CNF Nat × Seed => flood k p.1 p.2.1 p.2.2)
      (encPair encCNF encSeed) encNames := by
  let form := fst encCNF encSeed
  let seed := snd encCNF encSeed
  induction k with
  | zero => exact cons' seed.snd' (const [])
  | succ k ih =>
    have machine := grow_poly.comp' (form.prod (seed.fst'.prod ih))
    exact machine.of_enc_eq (fun p => congrArg encNames
      (Function.iterate_succ_apply' (grow p.1 p.2.1) k [p.2.2]))

private theorem seeds_poly : ComputableInPolyTime seeds encNames (encList encSeed) := by
  let encBoth := encPair encNames encEnds
  let encOne := encPair encNames encNat
  have inner : ComputableInPolyTime (fun p : Names × Ends => p.1.map fun v => (p.2,v))
      encBoth (encList encSeed) :=
    mapWithInput (fst encNames encEnds) ((fst encBoth encNat).snd'.prod (snd encBoth encNat))
  have pair : ComputableInPolyTime (fun p : (Names × Nat) × Nat => (p.1.1,(p.1.2,p.2)))
      (encPair encOne encNat) encBoth :=
    (fst encOne encNat).fst'.prod ((fst encOne encNat).snd'.prod (snd encOne encNat))
  have middle := flatMapWithInput
    (f := fun (p : Names × Nat) y => p.1.map fun v => ((p.2,y),v))
    (fst encNames encNat) (inner.comp pair)
  exact flatMapWithInput (f := fun (names : Names) x =>
    names.flatMap fun y => names.map fun v => ((x,y),v)) id' middle

theorem candidates_poly (k : Nat) : ComputableInPolyTime (candidates k) encCNF (encList encRegion) :=
  mapWithInput (seeds_poly.comp (CNF.computableInPolyTime_distinctVars encNat))
    ((snd encCNF encSeed).fst'.prod (flood_poly k))

set_option maxHeartbeats 800000 in
private theorem fullFlood_poly :
    ComputableInPolyTime (fun p : CNF Nat × Seed => flood p.1.distinctVars.length p.1 p.2.1 p.2.2)
      (encPair encCNF encSeed) encNames := by
  let input := encPair encCNF encSeed
  let move (f : CNF Nat) (q : Region) : Region := (q.1,grow f q.1 q.2)
  let start (p : CNF Nat × Seed) : Region := (p.2.1,[p.2.2])
  have names : ComputableInPolyTime (fun p : CNF Nat × Seed => p.1.distinctVars) input encNames :=
    (CNF.computableInPolyTime_distinctVars encNat).comp (fst encCNF encSeed)
  have count : ComputableInPolyTime (fun p : CNF Nat × Seed => p.1.distinctVars.length) input encUnary :=
    (length_list encNat).comp names
  have initial : ComputableInPolyTime start input encRegion :=
    (snd encCNF encSeed).fst'.prod (cons' (snd encCNF encSeed).snd' (const []))
  have next : ComputableInPolyTime (fun p : CNF Nat × Region => move p.1 p.2) encInput encRegion :=
    (snd encCNF encRegion).fst'.prod grow_poly
  let size (p : CNF Nat × Seed) := (encRegion (start p)).length + (encNames p.1.distinctVars).length
  have growSize (f : CNF Nat) (e : Ends) (ns : Names) :
      (encNames (grow f e ns)).length ≤ (encNames f.distinctVars).length := by
    apply length_encList_sublist encNat
    unfold grow
    exact List.filter_sublist
  have cap : PolyBounded (fun p : CNF Nat × Seed => (input p).length) size :=
    initial.polyBounded_length.add names.polyBounded_length
  have preserve (p : CNF Nat × Seed) (r : Region) (same : r.1 = p.2.1) :
      (encRegion (move p.1 r)).length ≤ size p := by
    have growBound := growSize p.1 r.1 r.2
    unfold move size start
    simp only [length_encPair,same] at *
    omega
  have loop := (iterateWith_spec (step := move) (fst encCNF encSeed) count initial next
    (fun p _ r => r.1 = p.2.1 ∧ (encRegion r).length ≤ size p)
    (fun p => ⟨rfl,Nat.le_add_right ..⟩)
    (fun p _ r _ h => ⟨h.1,preserve p r h.1⟩)
    (size := size) cap (fun _ _ _ _ h => h.2)).1
  have trace (f : CNF Nat) (e : Ends) (ns : Names) (n : Nat) :
      (move f)^[n] (e,ns) = (e,(grow f e)^[n] ns) := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [Function.iterate_succ_apply',ih,move]
  apply ((snd encEnds encNames).comp loop).of_enc_eq
  intro p
  change _ = encNames ((move p.1)^[p.1.distinctVars.length] (p.2.1,[p.2.2])).2
  rw [trace]
  rfl

theorem activeSeeds_poly :
    ComputableInPolyTime (fun f : CNF Nat => seeds f.distinctVars) encCNF (encList encSeed) :=
  seeds_poly.comp (CNF.computableInPolyTime_distinctVars encNat)

theorem fullPropose_poly :
    ComputableInPolyTime (fun p : CNF Nat × Seed => propose p.1.distinctVars.length p.1 p.2)
      (encPair encCNF encSeed) encRegion :=
  (snd encCNF encSeed).fst'.prod fullFlood_poly

theorem fullCandidates_poly :
    ComputableInPolyTime (fun f : CNF Nat => candidates f.distinctVars.length f) encCNF (encList encRegion) :=
  mapWithInput activeSeeds_poly fullPropose_poly

private theorem insideRow_poly :
    ComputableInPolyTime (fun p : Region × Clause Nat => insideRow p.1.1 p.1.2 p.2)
      (encPair encRegion encRow) encBool := by
  let enc := encPair encRegion encRow
  let region := (fst enc encLit).fst'
  let name := (snd enc encLit).fst'
  exact allWithInput (snd encRegion encRow)
    (bool_or' (bool_or' (contains region.snd' name) (beq name region.fst'.fst'))
      (beq name region.fst'.snd'))

private theorem within_poly (k : Nat) :
    ComputableInPolyTime (fun ns : Names => decide (ns.length ≤ k)) encNames encBool := by
  have test := contains (const (encIn := encNames) (encOut := encList encUnary) (List.range (k+1)))
    (length_list encNat)
  apply test.of_enc_eq
  intro ns
  congr 1
  by_cases h : ns.length ≤ k <;> simp [h, List.mem_range]

set_option maxHeartbeats 800000 in
private theorem layoutWith_poly {fits : Names → Bool}
    (fits_poly : ComputableInPolyTime fits encNames encBool) :
    ComputableInPolyTime (fun p : CNF Nat × Region => checkLayout (fits p.2.2) p.1 p.2) encInput encBool := by
  let f := fst encCNF encRegion
  let q := snd encCNF encRegion
  let left := q.fst'.fst'
  let right := q.fst'.snd'
  let seen := q.snd'
  have distinct := bool_not.comp (beq left right)
  have awayLeft := bool_not.comp (contains seen left)
  have awayRight := bool_not.comp (contains seen right)
  have nonempty := bool_not.comp (beq seen (const ([] : Names)))
  have active := allWithInput (test := fun (p : CNF Nat × Region) v => p.1.distinctVars.contains v)
    seen (contains ((CNF.computableInPolyTime_distinctVars encNat).comp (fst encInput encNat).fst')
      (snd encInput encNat))
  have within := fits_poly.comp seen
  have closed := allWithInput (test := fun (p : CNF Nat × Region) r => insideRow p.2.1 p.2.2 r)
    (localRows_poly.comp (f.prod seen))
    (insideRow_poly.comp ((fst encInput encRow).snd'.prod (snd encInput encRow)))
  have machine := bool_and' (bool_and' (bool_and' (bool_and' (bool_and' (bool_and'
    distinct awayLeft) awayRight) nonempty) active) within) closed
  apply machine.of_enc_eq
  intro p
  congr 1
  have empty : (p.2.2 == []) = p.2.2.isEmpty := by cases p.2.2 <;> rfl
  simp only [checkLayout,Function.comp_apply,_root_.bne,empty]

theorem valid_poly (k : Nat) :
    ComputableInPolyTime (fun p : CNF Nat × Region => valid k p.1 p.2) encInput encBool :=
  layoutWith_poly (within_poly k)

theorem checkLayout_poly :
    ComputableInPolyTime (fun p : CNF Nat × Region => checkLayout true p.1 p.2) encInput encBool :=
  layoutWith_poly (const true)

theorem first_poly (k : Nat) : ComputableInPolyTime (first k) encCNF (encOption encRegion) :=
  findWithInput (candidates_poly k) (valid_poly k)

theorem restrict_poly :
    ComputableInPolyTime (fun p : CNF Nat × Literal Nat => p.1.restrict p.2.1 p.2.2)
      (encPair encCNF encLit) encCNF := by
  unfold CNF.restrict
  fun_prop

theorem specification_poly :
    ComputableInPolyTime (fun p : (CNF Nat × Region) × (Bool × Bool) =>
      specification p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2)
      (encPair encInput encPhase) encCNF := by
  let base := fst encInput encPhase
  let phase := snd encInput encPhase
  let border := base.snd'.fst'
  have localPart := localRows_poly.comp (base.fst'.prod base.snd'.snd')
  have pinnedLeft := restrict_poly.comp (localPart.prod (border.fst'.prod phase.fst'))
  exact restrict_poly.comp (pinnedLeft.prod (border.snd'.prod phase.snd'))

private theorem rejectedPhases_poly {reject : CNF Nat → Bool}
    (machine : ComputableInPolyTime reject encCNF encBool) :
    ComputableInPolyTime (fun p : CNF Nat × Region =>
      bits.filter fun b => reject (specification p.1 p.2.1 p.2.2 b.1 b.2))
      encInput (encList encPhase) := by
  have rejectPhase : ComputableInPolyTime (fun p : (CNF Nat × Region) × (Bool × Bool) =>
      reject (specification p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2))
      (encPair encInput encPhase) encBool := machine.comp specification_poly
  exact filterWithInput (test := fun (p : CNF Nat × Region) b =>
    reject (specification p.1 p.2.1 p.2.2 b.1 b.2))
    (const (encIn := encInput) (encOut := encList encPhase) bits) rejectPhase

set_option maxHeartbeats 800000 in
private theorem phaseRows_poly :
    ComputableInPolyTime (fun p : Ends × List (Bool × Bool) => p.2.map (forbidden p.1))
      (encPair encEnds (encList encPhase)) encCNF := by
  let input := encPair encEnds (encList encPhase)
  let endNames := (fst input encPhase).fst'
  let phase := snd input encPhase
  have left := endNames.fst'.prod (bool_not.comp phase.fst')
  have right := endNames.snd'.prod (bool_not.comp phase.snd')
  have emit : ComputableInPolyTime (fun p : (Ends × List (Bool × Bool)) × (Bool × Bool) =>
      forbidden p.1.1 p.2) (encPair input encPhase) encRow :=
    cons' left (cons' right (const []))
  change ComputableInPolyTime _ _ (encList encRow)
  exact mapWithInput (f := fun (p : Ends × List (Bool × Bool)) b => forbidden p.1 b)
    (snd encEnds (encList encPhase)) emit

theorem summarizeWith_poly {reject : CNF Nat → Bool} (test : ComputableInPolyTime reject encCNF encBool) :
    ComputableInPolyTime (fun p : CNF Nat × Region => summarizeWith reject p.1 p.2.1 p.2.2)
      encInput encCNF := by
  have border := (snd encCNF encRegion).fst'
  have phases := rejectedPhases_poly test
  have result := phaseRows_poly.comp' (border.prod phases)
  exact result.of_enc_eq (fun _ => rfl)

theorem summary_poly (k : Nat) :
    ComputableInPolyTime (fun p : CNF Nat × Region => summary k p.1 p.2.1 p.2.2)
      encInput encCNF :=
  summarizeWith_poly (Probe.scan_poly k)

theorem reduceAt_poly (k : Nat) :
    ComputableInPolyTime (fun p : CNF Nat × Region => reduceAt k p.1 p.2.1 p.2.2)
      encInput encCNF :=
  listAppend' (outsideRows_poly.comp ((fst encCNF encRegion).prod (snd encCNF encRegion).snd'))
    (summary_poly k)

theorem step_poly (k : Nat) : ComputableInPolyTime (step k) encCNF encCNF := by
  have machine := optionElimWithInput
    (body := fun (f : CNF Nat) q => reduceAt k f q.1 q.2) (first_poly k) id' (reduceAt_poly k)
  apply machine.of_enc_eq
  intro f
  cases h : first k f <;> simp [step,h]

private def growth (f : CNF Nat) : Nat := 4 * (16 * (encCNF f).length + 21)

private theorem name_bits {f : CNF Nat} {v : Nat} (hv : v ∈ f.distinctVars) :
    (encNat v).length ≤ (encCNF f).length := by
  obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp hv)
  calc
    _ ≤ (encLit (v,b)).length := length_le_encPair_left encNat encBool _
    _ ≤ (encRow r).length := SizedListEncoding.length_elem_le r _ hl
    _ ≤ (encCNF f).length := SizedListEncoding.length_elem_le (encL := encList encRow) f r hr

private theorem row_bits {f : CNF Nat} {e : Ends} (left : e.1 ∈ f.distinctVars)
    (right : e.2 ∈ f.distinctVars) (p : Bool × Bool) :
    (encRow (forbidden e p)).length ≤ 2 * (4 * (encCNF f).length + 5) := by
  have litBound (l : Literal Nat) (hl : l ∈ forbidden e p) :
      (encLit l).length ≤ 2 * (encCNF f).length + 2 := by
    simp only [forbidden, List.mem_cons, List.not_mem_nil, or_false] at hl
    have size : (encNat l.1).length ≤ (encCNF f).length := by
      rcases hl with rfl | rfl
      · exact name_bits left
      · exact name_bits right
    change (encPair encNat encBool l).length ≤ _
    rw [length_encPair]
    simp only [encBool_apply, List.length_singleton]
    omega
  have bound := length_encList_le encLit (forbidden e p) litBound
  change (encList encLit (forbidden e p)).length ≤ _
  rw [show (forbidden e p).length = 2 from rfl] at bound
  omega

private theorem summary_bits {original : CNF Nat} {e : Ends} (left : e.1 ∈ original.distinctVars)
    (right : e.2 ∈ original.distinctVars) (k : Nat) (current : CNF Nat) (inside : Names) :
    (encCNF (summary k current e inside)).length ≤ growth original := by
  have bound := length_encList_le encRow (summary k current e inside)
    (b := 2 * (4 * (encCNF original).length + 5)) fun r hr => by
      obtain ⟨p,rfl⟩ := summary_row hr
      exact row_bits left right p
  have count := summary_length k current e inside
  exact bound.trans (by simpa only [growth,show
    2 * (2 * (4 * (encCNF original).length + 5)) + 1 = 16 * (encCNF original).length + 21 by omega]
      using (Nat.mul_le_mul_right (2 * (2 * (4 * (encCNF original).length + 5)) + 1) count))

private theorem step_bits (k : Nat) {original f : CNF Nat} (active : f.distinctVars ⊆ original.distinctVars) :
    (encCNF (step k f)).length ≤ (encCNF f).length + growth original := by
  cases h : first k f with
  | none => simp [step,h]
  | some q =>
    obtain ⟨_,left,right⟩ := first_spec h
    have old : (encCNF (outsideRows f q.2)).length ≤ (encCNF f).length :=
      length_encList_sublist encRow List.filter_sublist
    have new := summary_bits (active left) (active right) k f q.2
    simp only [step,h,reduceAt,encCNF,encList_append,List.length_append] at *
    exact Nat.add_le_add old new

theorem run_poly (k : Nat) : ComputableInPolyTime (run k) encCNF encCNF := by
  let count := (length_list encNat).comp (CNF.computableInPolyTime_distinctVars encNat)
  have grows : PolyBounded (fun f : CNF Nat => (encCNF f).length) growth :=
    (PolyBounded.const 4).mul (((PolyBounded.const 16).mul .self).add (.const 21))
  have machine := (iterate_spec count id' (step_poly k)
    (fun f i g => g.distinctVars ⊆ f.distinctVars ∧
      (encCNF g).length ≤ (encCNF f).length + i * growth f)
    (fun f => ⟨fun _ h => h,by simp⟩)
    (fun f i g _ h => ⟨fun _ v => h.1 (step_vars k g v),by
      simpa only [Nat.add_mul,Nat.one_mul,Nat.add_assoc] using
        (step_bits k h.1).trans (Nat.add_le_add_right h.2 (growth f))⟩)
    (PolyBounded.self.add (count.polyBounded.mul grows))
    (fun _ _ _ hi h => h.2.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hi) _))).1
  exact machine

end CanonicalResidual.TwoTerminal

#print axioms CanonicalResidual.TwoTerminal.grow_poly
#print axioms CanonicalResidual.TwoTerminal.first_poly
#print axioms CanonicalResidual.TwoTerminal.run_poly
