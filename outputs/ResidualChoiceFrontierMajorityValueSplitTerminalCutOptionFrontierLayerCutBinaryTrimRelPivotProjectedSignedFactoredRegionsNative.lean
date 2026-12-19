import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierLayerCutBinaryTrimRelPivotProjectedSignedFactoredRegions

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected.SignedQuotient.FactoredPhase.Regions

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open TwoTerminal (Region Ends Names bits forbidden)

set_option maxHeartbeats 1400000

private abbrev C := encCNF
private abbrev N := encNat
private abbrev B := encBool
private abbrev P := encPair B B
private abbrev E := encPair N N
private abbrev G := encPair E (encList N)
private abbrev I := encPair C G
private abbrev O := encOption B
private abbrev A := encPair P O
private abbrev T := encList A
private abbrev D := encPair G C
private abbrev encRow := BatchBinary.encRow
private abbrev encLit := BatchBinary.encLit

theorem phase_poly :
    ComputableInPolyTime (fun p : Input × (Bool × Bool) => phase p.1 p.2) (encPair I P) O :=
  evalPhase_poly.comp TwoTerminal.specification_poly

theorem table_poly : ComputableInPolyTime table I T :=
  mapWithInput (const (encIn := I) (encOut := encList P) bits) ((snd I P).prod phase_poly)

private theorem encodeTable_poly :
    ComputableInPolyTime (fun p : Ends × Table => encodeTable p.1 p.2) (encPair E T) C := by
  let frame := encPair E T
  let ports := (fst frame A).fst'
  let vals := (snd frame A).fst'
  have take := filterWithInput (test := fun (_ : Ends × Table) r => r.2 == some false) (snd E T)
    (beq (snd frame A).snd' (const (encOut := O) (some false)))
  have emit : ComputableInPolyTime (fun p : (Ends × Table) × Entry => forbidden p.1.1 p.2.1)
      (encPair frame A) encRow :=
    cons' (ports.fst'.prod (bool_not.comp vals.fst'))
      (cons' (ports.snd'.prod (bool_not.comp vals.snd')) (const []))
  exact mapWithInput take emit

attribute [local irreducible] table encodeTable in
theorem summarize_poly : ComputableInPolyTime summarize I (encOption C) := by
  let frame := encPair E T
  have check : ComputableInPolyTime (fun p : Ends × Table => p.2.all (fun r => r.2.isSome)) frame B :=
    allWithInput (test := fun (_ : Ends × Table) r => r.2.isSome) (snd E T)
      (optionIsSome (snd frame A).snd')
  have choose := check.ite ((optionSome C).comp encodeTable_poly) (const none)
  exact (choose.comp' ((snd C G).fst'.prod table_poly)).of_enc_eq (fun _ => rfl)

attribute [local irreducible] summarize TwoTerminal.checkLayout in
theorem offer_poly : ComputableInPolyTime (fun p : Input => offer p.1 p.2) I (encOption D) := by
  have yes : ComputableInPolyTime (fun p : Input => (summarize p).map (fun g => (p.2,g)))
      I (encOption D) :=
    optionMapWithInput (f := fun p g => (p.2,g)) summarize_poly ((fst I C).snd'.prod (snd I C))
  exact (TwoTerminal.checkLayout_poly.ite yes (const none)).of_enc_eq (fun _ => rfl)

private theorem headOffers (f : CNF Nat) (qs : List Region) :
    (qs.flatMap (fun q => (offer f q).toList)).head? = qs.findSome? (offer f) := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    cases h : offer f q <;> simp [List.findSome?,h,ih]

attribute [local irreducible] offer in
theorem select_poly : ComputableInPolyTime select C (encOption D) := by
  have emit : ComputableInPolyTime (fun p : Input => (offer p.1 p.2).toList) I (encList D) :=
    (optionElimWithInput (body := fun (_ : Input) d => [d]) offer_poly (const [])
      (cons' (snd I D) (const []))).of_enc_eq (fun p => by cases offer p.1 p.2 <;> rfl)
  have all := flatMapWithInput (f := fun f q => (offer f q).toList) TwoTerminal.fullCandidates_poly emit
  have first := listHead?WithInput all
  exact first.of_enc_eq (fun f => congrArg (encOption D) (headOffers f _).symm)

theorem replace_poly :
    ComputableInPolyTime (fun p : CNF Nat × Offer => replace p.1 p.2) (encPair C D) C :=
  listAppend' (TwoTerminal.outsideRows_poly.comp ((fst C D).prod (snd C D).fst'.snd')) (snd C D).snd'

attribute [local irreducible] select replace in
theorem step_poly : ComputableInPolyTime step C C :=
  (optionElimWithInput (body := fun f d => replace f d) select_poly id' replace_poly).of_enc_eq
    (fun f => by cases h : select f <;> simp [step,h])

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

private theorem summary_bits {original : CNF Nat} {z : Input} {g : CNF Nat}
    (left : z.2.1.1 ∈ original.distinctVars) (right : z.2.1.2 ∈ original.distinctVars)
    (out : summarize z = some g) : (encCNF g).length ≤ growth original := by
  have bound := length_encList_le encRow g
    (b := 2 * (4 * (encCNF original).length + 5)) fun r hr => by
      obtain ⟨p,rfl⟩ := summarize_rows out r hr
      exact row_bits left right p
  have count := summarize_length out
  exact bound.trans (by simpa only [growth,show
    2 * (2 * (4 * (encCNF original).length + 5)) + 1 = 16 * (encCNF original).length + 21 by omega]
      using (Nat.mul_le_mul_right (2 * (2 * (4 * (encCNF original).length + 5)) + 1) count))

private theorem step_bits {original f : CNF Nat} (active : f.distinctVars ⊆ original.distinctVars) :
    (encCNF (step f)).length ≤ (encCNF f).length + growth original := by
  cases h : select f with
  | none => simp [step,h]
  | some q =>
    obtain ⟨_,left,right,summary⟩ := selected_spec h
    have old : (encCNF (TwoTerminal.outsideRows f q.1.2)).length ≤ (encCNF f).length :=
      length_encList_sublist encRow List.filter_sublist
    have new := summary_bits (active left) (active right) summary
    simp only [step,h,Option.elim_some,replace,encCNF,encList_append,List.length_append] at *
    exact Nat.add_le_add old new

attribute [local irreducible] step in
theorem run_poly : ComputableInPolyTime run C C := by
  let count := (length_list encNat).comp (CNF.computableInPolyTime_distinctVars encNat)
  have grows : PolyBounded (fun f : CNF Nat => (encCNF f).length) growth :=
    (PolyBounded.const 4).mul (((PolyBounded.const 16).mul .self).add (.const 21))
  have machine := (iterate_spec count id' step_poly
    (fun f i g => g.distinctVars ⊆ f.distinctVars ∧
      (encCNF g).length ≤ (encCNF f).length + i * growth f)
    (fun f => ⟨fun _ h => h,by simp⟩)
    (fun f i g _ h => ⟨fun _ v => h.1 (step_names g v),by
      simpa only [Nat.add_mul,Nat.one_mul,Nat.add_assoc] using
        (step_bits h.1).trans (Nat.add_le_add_right h.2 (growth f))⟩)
    (PolyBounded.self.add (count.polyBounded.mul grows))
    (fun _ _ _ hi h => h.2.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hi) _))).1
  exact machine.of_enc_eq (fun f => by
    change encCNF (run f) = encCNF (step^[f.distinctVars.length] f)
    rw [CNF.length_distinctVars]
    rfl)

def attempt (q : Query) : Option Bool :=
  TwoTerminal.finishBinary (run (SignedQuotient.reduce (UnitGround.prepare q)))

theorem attempt_sound {q : Query} {b : Bool} (h : attempt q = some b) : b = true ↔ Pinned q :=
  (TwoTerminal.finishBinary_sound h).trans ((run_sat _).trans
    ((SignedQuotient.reduce_sat (UnitGround.prepare_width q)).trans (UnitGround.prepare_exact q)))

def solve (limit cap : Nat) (q : Query) : Option Bool :=
  (attempt q).elim (Reuse.solve limit cap q) some

theorem solve_sound {limit cap : Nat} {q : Query} {b : Bool} (h : solve limit cap q = some b) :
    b = true ↔ Pinned q := by
  cases first : attempt q with
  | none =>
    exact Reuse.solve_sound (by simpa only [solve,first,Option.elim_none] using h)
  | some v =>
    have same : v = b := Option.some.inj (by simpa only [solve,first,Option.elim_some] using h)
    exact same ▸ attempt_sound first

theorem solve_retains {limit cap : Nat} {q : Query} {b : Bool} (h : Reuse.solve limit cap q = some b) :
    solve limit cap q = some b := by
  cases first : attempt q with
  | none => simpa only [solve,first,Option.elim_none] using h
  | some v =>
    have same := Bool.eq_iff_iff.mpr ((attempt_sound first).trans (Reuse.solve_sound h).symm)
    simp only [solve,first,Option.elim_some,same]

attribute [local irreducible] TwoTerminal.finishBinary run SignedQuotient.reduce UnitGround.prepare in
theorem attempt_poly : ComputableInPolyTime attempt encQuery O := by
  have reduced : ComputableInPolyTime (fun q : Query => SignedQuotient.reduce (UnitGround.prepare q)) encQuery C :=
    SignedQuotient.reduce_poly.comp UnitGround.prepare_poly
  have projected := run_poly.comp reduced
  exact (TwoTerminal.finishBinary_poly.comp projected).of_enc_eq (fun _ => by unfold attempt; rfl)

attribute [local irreducible] attempt Reuse.solve in
theorem solve_poly (limit cap : Nat) : ComputableInPolyTime (solve limit cap) encQuery O :=
  (optionElimWithInput (body := fun (_ : Query) b => some b) attempt_poly (Reuse.solve_poly limit cap)
    ((optionSome B).comp (snd encQuery B))).of_enc_eq (fun q => by cases h : attempt q <;> simp [solve,h])

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected.SignedQuotient.FactoredPhase.Regions

