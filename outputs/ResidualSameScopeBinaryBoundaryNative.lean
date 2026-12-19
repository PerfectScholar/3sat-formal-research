import ResidualSameScopeBinaryBoundarySolve
import ResidualSameScopeBinaryLeafNative

namespace CanonicalResidual.SameScopeTrim.BinaryClosure.Boundary

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxRecDepth 9000
set_option maxHeartbeats 2900000
attribute [local irreducible] ComputableInPolyTime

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
private abbrev I := encPair TS T
private abbrev U := encPair TS N

theorem shared_poly : ComputableInPolyTime (fun q : Tables × Nat => shared q.1 q.2) U B := by
  let present := contains (snd U T).fst' (fst U T).snd'
  exact anyWithInput (test := fun (q : Tables × Nat) u => u.1.contains q.2) (fst TS N) present

private theorem summaryNames_poly :
    ComputableInPolyTime (fun q : Tables × Table => (summary q.1 q.2).1) I V := by
  let ask := shared_poly.comp ((fst I N).fst'.prod (snd I N))
  exact filterWithInput (test := fun (q : Tables × Table) v => shared q.1 v) (snd TS T).fst' ask

theorem projectWord_poly :
    ComputableInPolyTime
      (fun q : (Tables × Names) × List Bool => projectWord (shared q.1.1) q.1.2 q.2)
      (encPair (encPair TS V) W) W := by
  let J := encPair (encPair TS V) W
  let pairs := (zip N B).comp ((fst (encPair TS V) W).snd'.prod (snd (encPair TS V) W))
  let ask := shared_poly.comp ((fst J L).fst'.fst'.prod (snd J L).fst')
  let keep := filterWithInput
    (test := fun (q : (Tables × Names) × List Bool) (p : Nat × Bool) => shared q.1.1 p.1) pairs ask
  exact (map (snd N B)).comp keep

theorem summary_poly : ComputableInPolyTime (fun q : Tables × Table => summary q.1 q.2) I T := by
  let takeWord := projectWord_poly.comp
    (((fst I W).fst'.prod (fst I W).snd'.fst').prod (snd I W))
  let words := mapWithInput (f := fun (q : Tables × Table) w => projectWord (shared q.1) q.2.1 w)
    (snd TS T).snd' takeWord
  exact summaryNames_poly.prod words

theorem reducible_poly : ComputableInPolyTime (fun q : Tables × Table => reducible q.1 q.2) I B := by
  let pruned := summaryNames_poly.comp (Leaf.strip_poly.prod (snd TS T))
  exact unary_lt' ((length_list N).comp pruned) ((length_list N).comp (snd TS T).fst')

theorem pick_poly : ComputableInPolyTime pick TS (encOption T) :=
  findWithInput (test := reducible) (id' (encIn := TS)) reducible_poly

theorem replace_poly : ComputableInPolyTime (fun q : Tables × Table => replace q.1 q.2) I TS := by
  let left := fst I T
  let right := snd I T
  let same := beq right left.snd'
  let projected := (summary_poly.comp (Leaf.strip_poly.prod (snd TS T))).comp left
  let edit := same.ite projected right
  exact mapWithInput
    (f := fun (q : Tables × Table) u => if u == q.2 then summary (Leaf.strip q.1 q.2) q.2 else u)
    (fst TS T) edit

theorem advance_poly : ComputableInPolyTime advance TS TS :=
  optionElimWithInput (body := fun (ts : Tables) t => replace ts t) pick_poly id' replace_poly

theorem mass_poly : ComputableInPolyTime mass TS encUnary := by
  let names := flatMapWithInput (f := fun (_ : Tables) (t : Table) => t.1)
    (id' (encIn := TS)) (snd TS T).fst'
  exact (length_list N).comp names

theorem summary_bits_le (rest : Tables) (t : Table) : (T (summary rest t)).length ≤ (T t).length := by
  have names := length_encList_sublist N (List.filter_sublist (p := shared rest) (l := t.1))
  have words := length_encList_map_le W W
    (l := t.2) (fun w _ => length_encList_sublist B (projectWord_sublist (shared rest) t.1 w))
  simp only [summary,length_encPair,V,WS]
  omega

theorem advance_bits_le (ts : Tables) : (TS (advance ts)).length ≤ (TS ts).length := by
  cases got : pick ts with
  | none => simp [advance,got]
  | some t =>
    simp only [advance,got,Option.elim_some,replace]
    apply length_encList_map_le T T
    intro u _
    by_cases same : u = t
    · subst u
      simpa using summary_bits_le (Leaf.strip ts t) t
    · simp [same]

theorem reduce_bits_le (ts : Tables) (n : Nat) :
    (TS (advance^[n] ts)).length ≤ (TS ts).length := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (advance_bits_le _).trans ih

theorem reduce_poly : ComputableInPolyTime reduce TS TS :=
  iterate mass_poly id' advance_poly PolyBounded.self (fun ts n _ => reduce_bits_le ts n)

attribute [local irreducible] reduce close solveClosed Leaf.solvePrepared solvePrepared in
theorem solvePrepared_poly : ComputableInPolyTime solvePrepared TS O := by
  let attempt := solveClosed_poly.comp reduce_poly
  let fallback := Leaf.solvePrepared_poly.comp close_poly
  let yes := (optionSome B).comp (snd TS B)
  let entry := optionElimWithInput (body := fun (_ : Tables) bit => some bit) attempt fallback yes
  apply entry.of_enc_eq
  intro ts
  simp only [solvePrepared,Function.comp_apply]
  cases solveClosed (reduce ts) <;> rfl

theorem run_poly : ComputableInPolyTime run C O := by
  let accepted := allWithInput (test := fun (_ : CNF Nat) (r : Clause Nat) => decide (r.length ≤ 3))
    (id' (encIn := C)) (unary_le' ((length_list L).comp (snd C R)) (const 3))
  exact accepted.ite (solvePrepared_poly.comp tables_poly) (const none)

theorem runRecovered_poly : ComputableInPolyTime runRecovered C O := by
  let ask := run_poly.comp (snd C C)
  exact (optionElimWithInput (body := fun (_ : CNF Nat) f => run f)
    SinglePivotSemantic.recover_poly (const none) ask).of_enc_eq (fun g => by
      simp only [runRecovered]
      cases SinglePivotSemantic.recover g <;> rfl)

end CanonicalResidual.SameScopeTrim.BinaryClosure.Boundary

