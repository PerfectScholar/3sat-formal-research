import ResidualChoiceFrontierMajorityValueSplitTerminalCutIncidentEqualityBatch

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.Batch

open SignedSharing (Form Triple encForm encTriple)
open Merge (Edges)
open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PinSummary.ExteriorScope
open GuardImplicationTable (Rows encRows)

set_option maxHeartbeats 1900000

private abbrev N := encNat
private abbrev B := encBool
private abbrev E := encPair N N
private abbrev V := encList N
private abbrev G := encList E
private abbrev F := encForm
private abbrev T := encTriple
private abbrev Q := encPair F E
private abbrev A := encPair V encRows
private abbrev W := encPair N A
private abbrev O := encOption Q

private theorem dedupNames_poly : ComputableInPolyTime (fun f : Form => (Pivot.names f).dedup) F V :=
  (AutarkyProfile.dedup_poly N).comp Pivot.names_poly

theorem learnedAt_poly : ComputableInPolyTime (fun p : Form × Nat => learnedAt p.1 p.2) (encPair F N) G := by
  let p := snd F N
  let rows := Pivot.incident_poly
  have prepared := p.prod ((dedupNames_poly.comp rows).prod (table_poly.comp (p.prod rows)))
  let w := fst W N
  let x := snd W N
  have selected := filterWithInput (test := fun (u : Nat × ComponentData) x => u.1 != x && forces u.2.2 x)
    (snd N A).fst' (bool_and' (ComputableInPolyTime.bne w.fst' x) (forces_poly.comp (w.snd'.snd'.prod x)))
  have output := mapWithInput (f := fun (u : Nat × ComponentData) x => (u.1,x)) selected (w.fst'.prod x)
  exact output.comp prepared

theorem learned_poly : ComputableInPolyTime learned F G :=
  flatMapWithInput (f := learnedAt) dedupNames_poly learnedAt_poly

theorem vertices_poly : ComputableInPolyTime vertices G V := by
  let p := snd G E
  have two := cons' p.fst' (cons' p.snd' (const ([] : List Nat)))
  have raw := flatMapWithInput (f := fun (_ : Edges) e => [e.1,e.2]) id' two
  exact (AutarkyProfile.dedup_poly N).comp raw

private theorem edgeCNF_poly : ComputableInPolyTime Merge.edgeCNF G encCNF := by
  exact (Merge.pinned_poly.comp (id'.prod (const (([],[]) : List Nat × List Nat)))).of_enc_eq
    (fun _ => rfl)

theorem components_poly : ComputableInPolyTime components G A :=
  vertices_poly.prod (GuardImplicationTable.collect_poly.comp (GuardImplicationTable.graph_poly.comp edgeCNF_poly))

private theorem min_poly : ComputableInPolyTime (fun p : Nat × Nat => min p.1 p.2) E N := by
  exact (binary_le.ite (fst N N) (snd N N)).of_enc_eq (fun p => by
    by_cases h : p.1 ≤ p.2
    · simp [h]
    · simp [h,min_eq_right (Nat.le_of_not_ge h)])

theorem least_poly : ComputableInPolyTime (fun p : ComponentData × Nat => least p.1 p.2) (encPair A N) N := by
  let X := encPair A N
  let p := fst X N
  let y := snd X N
  let x := p.snd'
  have path := GuardImplicationTable.path_poly.comp (p.fst'.snd'.prod
    ((x.prod (const true)).prod (y.prod (const true))))
  have live := filterWithInput (test := fun (u : ComponentData × Nat) y =>
    GuardImplicationTable.path u.1.2 (u.2,true) (y,true)) (fst A N).fst' path
  exact foldl_of_bounded_growth live (snd A N) min_poly (growth := 0) (fun seed v => by
    simpa only [Nat.add_zero] using (length_encNat_mono (min_le_left seed v)))

theorem aliases_poly : ComputableInPolyTime aliases G G := by
  have compiled := mapWithInput (f := fun (t : ComponentData) x => (x,least t x))
    (fst V encRows) ((snd A N).prod least_poly)
  exact compiled.comp components_poly

theorem lookup_poly : ComputableInPolyTime (fun p : Edges × Nat => lookup p.1 p.2) (encPair G N) N := by
  let H := encPair G N
  have found := findWithInput (test := fun (p : Edges × Nat) e => e.1 == p.2) (fst G N)
    (beq (snd H E).fst' (fst H E).snd')
  have result := optionElimWithInput (body := fun (_ : Edges × Nat) (e : Nat × Nat) => e.2) found
    (snd G N) (snd H E).snd'
  exact result.of_enc_eq (fun p => by cases h : p.1.find? (fun e => e.1 == p.2) <;> simp [lookup,h])

theorem renameQuery_poly : ComputableInPolyTime (fun p : Query × Edges => renameQuery p.1 p.2) (encPair Q G) Q := by
  let H := encPair Q G
  let q := fst Q G
  let d := snd Q G
  let r := snd H T
  let labels := (fst H T).snd'
  have step (z : (Query × Edges) × Triple → Nat)
      (cost : ComputableInPolyTime z (encPair H T) N) :=
    lookup_poly.comp (labels.prod cost)
  have row := (step _ r.fst').prod ((step _ r.snd'.fst').prod (step _ r.snd'.snd'))
  have form := mapWithInput (f := fun (p : Query × Edges) r => Pivot.rename (lookup p.2) r) q.fst' row
  have low := lookup_poly.comp (d.prod q.snd'.fst')
  have high := lookup_poly.comp (d.prod q.snd'.snd')
  exact form.prod (low.prod high)

set_option maxHeartbeats 510000 in
theorem together_poly : ComputableInPolyTime together Q Q := by
  have pairs : ComputableInPolyTime (fun q : Query => learned q.1) Q G :=
    learned_poly.comp (fst F E)
  have labels : ComputableInPolyTime (fun q : Query => aliases (learned q.1)) Q G :=
    aliases_poly.comp pairs
  have packed : ComputableInPolyTime (fun q : Query => (q,aliases (learned q.1))) Q (encPair Q G) :=
    (id' (encIn := Q)).prod labels
  exact (renameQuery_poly.comp packed).of_enc_eq (fun _ => rfl)

theorem together_bits (q : Query) : (Q (together q)).length ≤ (Q q).length := by
  let ρ := representative (learned q.1)
  have nat (x : Nat) : (encNat (ρ x)).length ≤ (encNat x).length :=
    length_encNat_mono (representative_min _ (show Merge.Walk (learned q.1) x x from .refl))
  have rows : (F (q.1.map (Pivot.rename ρ))).length ≤ (F q.1).length := by
    apply length_encList_map_le T T
    intro r _
    simp only [T,encTriple,Pivot.rename,length_encPair]
    have a := nat r.1
    have b := nat r.2.1
    have c := nat r.2.2
    omega
  have p := nat q.2.1
  have t := nat q.2.2
  change (Q (q.1.map (Pivot.rename ρ),ρ q.2.1,ρ q.2.2)).length ≤ (Q q).length
  simp only [Q,E,N,length_encPair]
  omega

theorem select_poly : ComputableInPolyTime select Q O := Ports.Closure.cleanStep_poly.comp together_poly

theorem step_bits (q : Query) : (Q (step q)).length ≤ (Q q).length := by
  cases h : select q with
  | none => simp [step,h]
  | some out =>
    rw [step,h,Option.getD_some]
    exact (Ports.Closure.cleanStep_bits h).trans (together_bits q)

theorem step_poly : ComputableInPolyTime step Q Q := by
  have run := optionElimWithInput (body := fun (_ : Query) out => out) select_poly id' (snd Q Q)
  exact run.of_enc_eq (fun q => by cases h : select q <;> simp [step,h])

theorem core_poly : ComputableInPolyTime core Q Q :=
  iterate_of_bounded_growth ((length_list T).comp (fst F E)) id' step_poly (growth := 0)
    (fun q => by simpa only [Nat.add_zero] using step_bits q)

private abbrev K := encPair Q B

theorem advance_poly : ComputableInPolyTime advance K K := by
  let q := fst Q B
  have decision := select_poly.comp q
  have keep := q.prod (const (encOut := B) true)
  have new := (snd K Q).prod (const (encOut := B) false)
  have run := optionElimWithInput (body := fun (_ : Query × Bool) out => (out,false)) decision keep new
  exact ((snd Q B).ite id' run).of_enc_eq (fun s => by
    obtain ⟨p,b⟩ := s
    cases b <;> cases h : select p <;> simp [advance,h])

private theorem advance_bits (s : Query × Bool) : (K (advance s)).length ≤ (K s).length := by
  obtain ⟨q,b⟩ := s
  cases b with
  | true => exact le_rfl
  | false =>
    cases result : select q with
    | none => simp [advance,result,K]
    | some out =>
      have size := (Ports.Closure.cleanStep_bits result).trans (together_bits q)
      change (Q out).length ≤ (Q q).length at size
      simp only [Q,E,N,length_encPair] at size
      simp only [advance,Bool.false_eq_true,ite_false,result,K,Q,E,N,length_encPair]
      omega

theorem execute_poly : ComputableInPolyTime execute Q Q := by
  have all := iterate_of_bounded_growth ((length_list T).comp (fst F E)) (id'.prod (const false))
    advance_poly (growth := 0) (fun s => by simpa only [Nat.add_zero] using advance_bits s)
  exact (fst Q B).comp all

theorem solve_poly : ComputableInPolyTime solve Q (encOption B) := by
  have fast := Wires.solve_poly.comp execute_poly
  have run := optionElimWithInput (body := fun (_ : Query) b => some b) fast Wires.solve_poly
    ((optionSome B).comp (snd Q B))
  exact run.of_enc_eq (fun q => by cases h : Wires.solve (execute q) <;> simp [solve,h])

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.Batch
