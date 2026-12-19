import ResidualScopeGuardComparable

/-! Charge the pair table, the triangle scan, output and the whole decision entry. -/
namespace CanonicalResidual.PinSummary.ExteriorScope.GuardComparable

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open GuardComponents (Block Query)
open GuardPrivate (allKeys)

private abbrev B := encBool
private abbrev N := encNat
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev T := encList (encPair R R)
private abbrev Q := encPair C (encList N)
private abbrev O := encOption B
private abbrev OC := encOption C
private abbrev G := encPair R C
private abbrev GS := encList G
private abbrev P := encPair R R
private abbrev E := encList P
private abbrev F := encPair B B
private abbrev D := encPair P F
private abbrev DS := encList D

private theorem allKeys_poly : ComputableInPolyTime allKeys T C :=
  cons' (const (encOut := R) []) GuardComponents.keys_poly

private theorem group_poly : ComputableInPolyTime (fun p : Block × Clause Nat => GuardUnits.group p.1 p.2)
    (encPair T R) C := by
  let ctx := fst (encPair T R) P
  let row := snd (encPair T R) P
  have matching := filterWithInput (test := fun (p : Block × Clause Nat) (r : GuardComponents.Row) => r.1 == p.2)
    (fst T R) (beq row.fst' ctx.snd')
  exact (map (snd R R)).comp matching

private theorem cells_poly : ComputableInPolyTime cells T GS := by
  let bg := group_poly.comp ((id' (encIn := T)).prod (const (encOut := R) []))
  have input := (allKeys_poly.prod ((id' (encIn := T)).prod bg))
  let schema := encPair C (encPair T C)
  let env := fst schema R
  let k := snd schema R
  let guard := group_poly.comp (env.snd'.fst'.prod k)
  let ctx := listAppend' env.snd'.snd' guard
  have emit := mapWithInput (f := fun (p : CNF Nat × (Block × CNF Nat)) k =>
    (k,p.2.2 ++ GuardUnits.group p.2.1 k)) (fst C (encPair T C)) (k.prod ctx)
  exact (emit.comp input).of_enc_eq (fun _ => rfl)

set_option maxHeartbeats 650000 in
theorem record_poly : ComputableInPolyTime (fun p : Cell × Cell => record p.1 p.2) (encPair G G) D := by
  let input := encPair G G
  let a := fst G G
  let b := snd G G
  have probe := TwoSAT.computableInPolyTime_solve.comp (listAppend' a.snd' b.snd')
  have forward := JointPivot.implies_poly.comp (a.snd'.prod b.snd')
  have reverse := JointPivot.implies_poly.comp (b.snd'.prod a.snd')
  let seed := (id' (encIn := input)).prod probe
  let pair := fst input B
  let bit := snd input B
  let compare := (bool_not.comp (bool_or' forward reverse)).comp pair
  let endpoint := (a.fst'.prod b.fst').comp pair
  have emit := endpoint.prod (bit.prod (bit.ite compare (const false)))
  have gate (s t : Bool) : (s && t) = (if s then t else false) := by cases s <;> rfl
  apply (emit.comp seed).of_enc_eq
  intro p
  apply congrArg (fun r : Record => D r)
  simp only [record,Function.comp_apply,gate]

theorem table_poly : ComputableInPolyTime table GS DS := by
  let inner := encPair GS G
  let env := fst inner G
  let b := snd inner G
  have row := mapWithInput (f := fun (p : List Cell × Cell) b => record p.2 b)
    (fst GS G) (record_poly.comp (env.snd'.prod b))
  exact flatMapWithInput (f := fun (xs : List Cell) a => xs.map (record a)) id' row

private theorem loose_poly : ComputableInPolyTime loose DS E :=
  (map (fst P F)).comp (filter (snd P F).snd')

private theorem clauses_poly : ComputableInPolyTime clauseRows DS C :=
  (map (listAppend' (fst P F).fst' (fst P F).snd')).comp
    (filter (bool_not.comp (snd P F).fst'))

private abbrev K0 := encPair C E
private abbrev K1 := encPair K0 R
private abbrev K2 := encPair K1 R
private abbrev Input := CNF Nat × List Pair

set_option maxHeartbeats 650000 in
theorem noTriangle_poly : ComputableInPolyTime (fun p : Input => noTriangle p.1 p.2) K0 B := by
  let context := fst K2 R
  let a := context.fst'.snd'
  let b := context.snd'
  let c := snd K2 R
  let edges := context.fst'.fst'.snd'
  have ab := contains edges (a.prod b)
  have ac := contains edges (a.prod c)
  have bc := contains edges (b.prod c)
  let test := bool_not.comp (bool_and' (bool_and' ab ac) bc)
  have last := allWithInput (test := fun (p : (Input × Clause Nat) × Clause Nat) c =>
    !(p.1.1.2.contains (p.1.2,p.2) && p.1.1.2.contains (p.1.2,c) && p.1.1.2.contains (p.2,c)))
    (fst K1 R).fst'.fst' test
  have middle := allWithInput (test := fun (p : Input × Clause Nat) b =>
    p.1.1.all fun c => !(p.1.2.contains (p.2,b) && p.1.2.contains (p.2,c) && p.1.2.contains (b,c)))
    (fst K0 R).fst' last
  exact allWithInput (test := fun (p : Input) a => p.1.all fun b => p.1.all fun c =>
    !(p.2.contains (a,b) && p.2.contains (a,c) && p.2.contains (b,c))) (fst C E) middle

private theorem finish_poly : ComputableInPolyTime (fun p : CNF Nat × List Record => finish p.1 p.2)
    (encPair C DS) OC := by
  let records := snd C DS
  let test := noTriangle_poly.comp ((fst C DS).prod (loose_poly.comp records))
  exact test.ite ((optionSome C).comp (clauses_poly.comp records)) (const none)

theorem compileBlock_poly : ComputableInPolyTime compileBlock T OC := by
  have wide := GuardGroups.guardNarrow_poly.comp (map (snd R R))
  have plans := allKeys_poly.prod (table_poly.comp cells_poly)
  exact wide.ite (finish_poly.comp plans) (const none)

theorem compile_poly : ComputableInPolyTime compile Q OC := compileBlock_poly.comp GuardComponents.splitRows_poly

private theorem attempt_poly : ComputableInPolyTime attempt Q O := by
  have first := optionElimWithInput (body := fun (_ : Query) c => GuardGroups.finishBinary c) compile_poly
    (const (encOut := O) none) (GuardGroups.finishBinary_poly.comp (snd Q C))
  exact first.of_enc_eq (fun q => by cases h : compile q <;> simp [attempt,h])

theorem run_poly : ComputableInPolyTime run Q O := by
  have first := optionElimWithInput (body := fun (_ : Query) b => some b) attempt_poly GuardPrivate.run_poly
    ((optionSome B).comp (snd Q B))
  exact first.of_enc_eq (fun q => by cases h : attempt q <;> simp [run,h])

theorem table_length (xs : List Cell) : (table xs).length = xs.length ^ 2 := by
  have size (ys : List Cell) : (ys.flatMap fun a => xs.map (record a)).length = ys.length * xs.length := by
    induction ys with
    | nil => simp
    | cons a ys ih => simp [ih,Nat.succ_mul,Nat.add_comm]
  rw [pow_two]
  exact size xs

theorem learned_length (b : Block) :
    (clauseRows (table (cells b))).length ≤ (allKeys b).length ^ 2 := by
  have count : (table (cells b)).length = (allKeys b).length ^ 2 := by
    rw [table_length]
    simp [cells]
  rw [← count]
  simp only [clauseRows,List.length_map]
  exact List.length_filter_le _ _

theorem attempt_covered {q : Query} (short : narrow (GuardComponents.splitRows q) = true)
    (checks : noTriangle (allKeys (GuardComponents.splitRows q))
      (loose (table (cells (GuardComponents.splitRows q)))) = true)
    (single : ∀ k ∈ allKeys (GuardComponents.splitRows q), k.length ≤ 1) :
    ∃ b, attempt q = some b := by
  let b := GuardComponents.splitRows q
  let g := clauseRows (table (cells b))
  have made : compile q = some g := by simp [compile,compileBlock,finish,b,g,short,checks]
  have width : GuardGroups.guardNarrow g = true := by
    apply (GuardGroups.guardNarrow_exact _).mpr
    intro c found
    obtain ⟨r,used,rfl⟩ := List.mem_map.mp found
    obtain ⟨p,hp,row⟩ := List.mem_flatMap.mp (List.mem_filter.mp used).1
    obtain ⟨right,hq,rfl⟩ := List.mem_map.mp row
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hp
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hq
    change (k ++ l).length ≤ 2
    rw [List.length_append]
    have a := single k hk
    have d := single l hl
    omega
  exact ⟨TwoSAT.solve g,by simp [attempt,made,GuardGroups.finishBinary,width]⟩

end CanonicalResidual.PinSummary.ExteriorScope.GuardComparable
