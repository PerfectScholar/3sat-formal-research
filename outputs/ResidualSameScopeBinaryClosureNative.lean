import ResidualSameScopeBinaryClosureSolve
import ResidualSameScopeNative
import ResidualHornPairNative
import ResidualSinglePivotSemanticHardnessNative

namespace CanonicalResidual.SameScopeTrim.BinaryClosure

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PhaseJoin.AffineDenialFusion (shorts)

set_option maxRecDepth 8500
set_option maxHeartbeats 2700000
attribute [local irreducible] ComputableInPolyTime fastTwo

private abbrev N := encNat
private abbrev B := encBool
private abbrev V := encList N
private abbrev W := encList B
private abbrev WS := encList W
private abbrev L := encPair N B
private abbrev R := encList L
private abbrev C := encCNF
private abbrev T := encPair V WS
private abbrev TS := encList T
private abbrev O := encOption B

theorem tables_poly : ComputableInPolyTime tables C TS :=
  (map (snd R T)).comp cache_poly

private theorem alphabet_poly : ComputableInPolyTime alphabet V R := by
  let n := snd V N
  let lo := n.prod (const (encOut := B) false)
  let hi := n.prod (const (encOut := B) true)
  exact flatMapWithInput (f := fun (_ : Names) v => [(v,false),(v,true)]) id'
    (cons' lo (cons' hi (const [])))

private theorem shorts_poly (k : Nat) : ComputableInPolyTime (fun l => shorts l k) R C := by
  induction k with
  | zero => exact const [[]]
  | succ k ih =>
    let input := encPair R L
    let h := (fst input R).snd'
    let tail := snd input R
    let prependRow := cons' h tail
    let each := mapWithInput (f := fun (q : Clause Nat × Lit) r => q.2 :: r)
      (ih.comp (fst R L)) prependRow
    exact cons' (const []) (flatMapWithInput (f := fun l v => (shorts l k).map (v :: ·)) id' each)

private theorem consequence_poly : ComputableInPolyTime (fun q : Table × Clause Nat => consequence q.1 q.2)
    (encPair T R) B := by
  let I := encPair T R
  let input := fst (encPair I W) N
  let lookup := value_poly.comp ((input.fst'.fst'.fst'.prod input.snd').prod (snd (encPair I W) N))
  let yes := Clause.computableInPolyTime_eval
    (σ := fun (q : (Table × Clause Nat) × List Bool) => value q.1.1.1 q.2)
    (fst I W).snd' lookup
  exact allWithInput (test := fun (q : Table × Clause Nat) w => q.2.eval (value q.1.1 w))
    (fst T R).snd' yes

theorem binary_poly : ComputableInPolyTime binary T C := by
  let candidates := (shorts_poly 2).comp (alphabet_poly.comp (fst V WS))
  let proper := bool_not.comp (HornPair.tautology_poly.comp (snd T R))
  exact filterWithInput (test := fun t r => !SignedPropagationSubstitution.tautology r && consequence t r)
    candidates (bool_and' proper consequence_poly)

theorem scaffold_poly : ComputableInPolyTime scaffold TS C :=
  flatMapWithInput (f := fun (_ : Tables) t => binary t) id' (binary_poly.comp (snd TS T))

theorem pinned_poly : ComputableInPolyTime (fun q : Table × List Bool => pinned q.1 q.2)
    (encPair T W) C := by
  let I := encPair T W
  let input := fst I N
  let n := snd I N
  let lookup := value_poly.comp ((input.fst'.fst'.prod input.snd').prod n)
  let unit := cons' (n.prod lookup) (const [])
  exact (mapWithInput (f := fun (q : Table × List Bool) v => [(v,value q.1.1 q.2 v)])
    (fst T W).fst' unit).of_enc_eq (fun q => by
      simp [pinned,PinSummary.ClauseHull.Formula.unitPins,List.map_map,Function.comp_def]
      rfl)

theorem fastTwo_poly : ComputableInPolyTime fastTwo C B :=
  (TwoSAT.computableInPolyTime_solve.comp (AutarkyProfile.dedup_poly R)).of_enc_eq
    (fun _ => by rw [fastTwo] <;> rfl)

theorem probe_poly : ComputableInPolyTime (fun q : CNF Nat × (Table × List Bool) => probe q.1 q.2.1 q.2.2)
    (encPair C (encPair T W)) B :=
  fastTwo_poly.comp (listAppend' (fst C (encPair T W))
    (pinned_poly.comp (snd C (encPair T W))))

theorem tighten_poly : ComputableInPolyTime (fun q : CNF Nat × Table => tighten q.1 q.2)
    (encPair C T) T := by
  let I := encPair C T
  let h := fst I W
  let ask := probe_poly.comp (h.fst'.prod (h.snd'.prod (snd I W)))
  let old := snd C T
  have keep := filterWithInput (test := fun (q : CNF Nat × Table) w => probe q.1 q.2 w) old.snd' ask
  exact old.fst'.prod keep

attribute [local irreducible] tighten scaffold step in
theorem step_poly : ComputableInPolyTime step TS TS := by
  let arg := encPair C TS
  let table := snd arg T
  let next := tighten_poly.comp ((fst arg T).fst'.prod table)
  let use := mapWithInput (f := fun (q : CNF Nat × Tables) t => tighten q.1 t) (snd C TS) next
  exact (use.comp (scaffold_poly.prod id')).of_enc_eq (fun ts => by rw [step] <;> rfl)

theorem initial_budget (f : CNF Nat) : tally (tables f) ≤ 8 * f.length := by
  have small (ts : Tables) (each : ∀ t ∈ ts,t.2.length ≤ 8) : tally ts ≤ 8 * ts.length := by
    induction ts with
    | nil => rfl
    | cons t ts ih =>
      simp only [tally,List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_succ]
      have front := each t List.mem_cons_self
      have back := ih (fun u used => each u (List.mem_cons_of_mem _ used))
      change (ts.flatMap Prod.snd).length ≤ 8 * ts.length at back
      omega
  have bound : (tables f).length ≤ f.length := by simpa [tables] using cache_count f
  apply (small (tables f) ?_).trans (Nat.mul_le_mul_left _ bound)
  intro u used
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp used
  obtain ⟨r,_,rfl⟩ := entry_source he
  exact (List.length_filter_le ..).trans (by decide)

private theorem tally_poly : ComputableInPolyTime tally TS encUnary :=
  (length_list W).comp
    (flatMapWithInput (f := fun (_ : Tables) t => t.2) id' (snd TS T).snd')

private theorem tighten_bits (b : CNF Nat) (t : Table) : (T (tighten b t)).length ≤ (T t).length := by
  rw [length_encPair,length_encPair]
  exact Nat.add_le_add_left (length_encList_sublist W List.filter_sublist) _

private theorem map_bits (b : CNF Nat) (ts : Tables) :
    (TS (ts.map (tighten b))).length ≤ (TS ts).length := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp only [List.map_cons,encList_cons,length_frame,List.length_append]
    have head := tighten_bits b t
    change ((encList T) (ts.map (tighten b))).length ≤ ((encList T) ts).length at ih
    omega

theorem close_round_bits (ts : Tables) (n : Nat) : (TS (step^[n] ts)).length ≤ (TS ts).length := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (map_bits ..).trans ih

theorem close_poly : ComputableInPolyTime close TS TS :=
  iterate tally_poly id' step_poly PolyBounded.self (fun ts n _ => close_round_bits ts n)

theorem wordFits_poly : ComputableInPolyTime (fun q : Table × List Bool => wordFits q.1 q.2)
    (encPair T W) B := by
  let I := encPair T W
  let J := encPair I W
  let input := fst J N
  let ns := input.fst'.fst'.fst'
  let var := snd J N
  let l := value_poly.comp ((ns.prod input.snd').prod var)
  let r := value_poly.comp ((ns.prod input.fst'.snd').prod var)
  let agrees := allWithInput (test := fun (q : (Table × List Bool) × List Bool) v =>
      value q.1.1.1 q.2 v == value q.1.1.1 q.1.2 v)
    (fst I W).fst'.fst' (beq l r)
  exact anyWithInput (test := fun (q : Table × List Bool) w =>
    q.1.1.all (fun n => value q.1.1 w n == value q.1.1 q.2 n)) (fst T W).snd' agrees

theorem covered_poly : ComputableInPolyTime (fun q : CNF Nat × Tables => covered q.1 q.2)
    (encPair C TS) B := by
  let I := encPair C TS
  let J := encPair I T
  let state := fst J W
  let w := snd J W
  let byWord := wordFits_poly.comp (state.snd'.prod w)
  let byProbe := probe_poly.comp (state.fst'.fst'.prod (state.snd'.prod w))
  let overWords := allWithInput
    (test := fun (q : (CNF Nat × Tables) × Table) w => wordFits q.2 w || !probe q.1.1 q.2 w)
    (const words) (bool_or' byWord (bool_not.comp byProbe))
  exact allWithInput (test := fun (q : CNF Nat × Tables) t =>
      words.all (fun w => wordFits t w || !probe q.1 t w)) (snd C TS) overWords

attribute [local irreducible] covered scaffold solveClosed in
theorem solveClosed_poly : ComputableInPolyTime solveClosed TS O := by
  let b := fst C TS
  let sat := fastTwo_poly.comp b
  let all := covered_poly.ite (const (encOut := O) (some true)) (const none)
  let program := (sat.ite all (const (some false))).comp (scaffold_poly.prod id')
  exact program.of_enc_eq (fun x => by rw [solveClosed]; rfl)

attribute [local irreducible] close tables solveClosed run in
theorem run_poly : ComputableInPolyTime run C O := by
  let small := filterWidth
  let solve := solveClosed_poly.comp (close_poly.comp tables_poly)
  exact (small.ite solve (const none)).of_enc_eq (fun f => by rw [run]; rfl)
where
  filterWidth : ComputableInPolyTime NAE.SharedSelectors.widthCheck C B :=
    allWithInput (test := fun (_ : CNF Nat) (r : Clause Nat) => decide (r.length ≤ 3))
      (id' (encIn := C)) (unary_le' ((length_list L).comp (snd C R)) (const 3))

theorem runRecovered_poly : ComputableInPolyTime runRecovered C O := by
  have done := run_poly.comp (snd C C)
  exact (optionElimWithInput (body := fun (_ : CNF Nat) f => run f)
    SinglePivotSemantic.recover_poly (const none) done).of_enc_eq (fun g => by
      simp only [runRecovered]
      cases SinglePivotSemantic.recover g <;> rfl)

end CanonicalResidual.SameScopeTrim.BinaryClosure

