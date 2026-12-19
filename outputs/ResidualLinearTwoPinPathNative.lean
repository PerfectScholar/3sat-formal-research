import ResidualLinearTwoPinPathProjection
import ResidualBinaryTorsoPathRelationsNative

namespace CanonicalResidual.LinearTwoPinMinimum.PathSummary

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open BinaryTorsoPath (admits)

abbrev Arcs := Nat × (List Link × List Link)
abbrev Report := Option Pair × Option Pair

def checkArcs (q : Arcs) : Bool :=
  let start := q.1
  let (left,right) := q.2
  let stop := finish start left
  !left.isEmpty && !right.isEmpty && decide (points start left).Nodup &&
    decide (points start right).Nodup && (finish start right == stop) &&
    (points start left).all (fun v => (v == start) || (v == stop) || !(points start right).contains v)

theorem checkArcs_exact (q : Arcs) : checkArcs q = true ↔ ClosedArcs q.1 q.2.1 q.2.2 := by
  rcases q with ⟨start,left,right⟩
  simp only [checkArcs,Bool.and_eq_true,Bool.not_eq_true',List.isEmpty_eq_false_iff,decide_eq_true_eq,
    beq_iff_eq,List.all_eq_true,ClosedArcs,Bool.or_eq_true,List.contains_eq_mem]
  constructor
  · rintro ⟨⟨⟨⟨⟨hl,hr⟩,dl⟩,dr⟩,stop⟩,apart⟩
    refine ⟨hl,hr,dl,dr,stop,?_⟩
    intro v used hits
    rcases apart v used with (atStart | atStop) | away
    · exact .inl atStart
    · exact .inr atStop
    · simp [hits] at away
  · rintro ⟨hl,hr,dl,dr,stop,apart⟩
    refine ⟨⟨⟨⟨⟨hl,hr⟩,dl⟩,dr⟩,stop⟩,?_⟩
    intro v used
    by_cases hits : v ∈ points start right
    · exact .inl (apart v used hits)
    · exact .inr (by simpa using hits)

def scan (q : Arcs) : Option Report :=
  if checkArcs q then some (blocked q.2.1,blocked q.2.2) else none

theorem scan_exact {q : Arcs} {out : Report} (answer : scan q = some out) (a b : Bool) :
    Both out.1 out.2 a b ↔ admits (cycle q.1 q.2.1 q.2.2) q.1 (finish q.1 q.2.1) a b := by
  unfold scan at answer
  split at answer
  · rename_i ready
    obtain rfl := Option.some.inj answer
    exact cycle_exact ((checkArcs_exact q).mp ready) a b
  · contradiction

theorem scan_total {q : Arcs} (ok : ClosedArcs q.1 q.2.1 q.2.2) : ∃ out, scan q = some out :=
  ⟨(blocked q.2.1,blocked q.2.2),by simp [scan,(checkArcs_exact q).mpr ok]⟩

def emit (start stop : Nat) (p : Option Pair) : CNF Nat := p.elim [] (fun x => [row start stop x])

def render (q : Arcs) (out : Report) : CNF Nat :=
  emit q.1 (finish q.1 q.2.1) out.1 ++ emit q.1 (finish q.1 q.2.1) out.2

def Exterior (q : Arcs) (v : Nat) : Prop :=
  v = q.1 ∨ v = finish q.1 q.2.1 ∨ (v ∉ points q.1 q.2.1 ∧ v ∉ points q.1 q.2.2)

def outside (q : Arcs) (v : Nat) : Bool :=
  (v == q.1) || (v == finish q.1 q.2.1) || (!(points q.1 q.2.1).contains v && !(points q.1 q.2.2).contains v)

def exteriorRows (q : Arcs) (tail : CNF Nat) : Bool := tail.all fun r => r.all fun l => outside q l.1

def reduce (p : Arcs × CNF Nat) : Option (CNF Nat) :=
  if exteriorRows p.1 p.2 then (scan p.1).map (fun out => render p.1 out ++ p.2) else none

theorem outside_exact (q : Arcs) (v : Nat) : outside q v = true ↔ Exterior q v := by
  simp [outside,Exterior,Bool.or_eq_true,or_assoc]

theorem exteriorRows_exact (q : Arcs) (tail : CNF Nat) :
    exteriorRows q tail = true ↔ ∀ v ∈ tail.vars, Exterior q v := by
  simp only [exteriorRows,List.all_eq_true,outside_exact]
  constructor
  · intro each v used
    obtain ⟨r,hr,b,lit⟩ := CNF.mem_vars.mp used
    exact each r hr (v,b) lit
  · intro each r hr l lit
    exact each l.1 (CNF.mem_vars.mpr ⟨r,hr,l.2,lit⟩)

theorem emit_exact (start stop : Nat) (p : Option Pair) (a : Nat → Bool) :
    (emit start stop p).eval a = true ↔ Permits p (a start) (a stop) := by
  cases p with
  | none => simp [emit]
  | some p => simpa [emit,CNF.eval_cons] using row_exact start stop p a

theorem render_exact {q : Arcs} {out : Report} (answer : scan q = some out) (a : Nat → Bool) :
    (render q out).eval a = true ↔ admits (cycle q.1 q.2.1 q.2.2) q.1 (finish q.1 q.2.1) (a q.1) (a (finish q.1 q.2.1)) := by
  rw [render,CNF.eval_append,Bool.and_eq_true,emit_exact,emit_exact]
  exact scan_exact answer _ _

theorem reduce_models {q : Arcs} {tail out : CNF Nat} (answer : reduce (q,tail) = some out) (a : Nat → Bool) :
    out.eval a = true ↔ ∃ b : Nat → Bool, (∀ v, Exterior q v → b v = a v) ∧
      (cycle q.1 q.2.1 q.2.2 ++ tail : CNF Nat).eval b = true := by
  unfold reduce at answer
  split at answer
  next checked =>
    have scope := (exteriorRows_exact q tail).mp checked
    obtain ⟨s,reported,eq⟩ := Option.map_eq_some_iff.mp answer
    subst out
    rw [CNF.eval_append,Bool.and_eq_true,render_exact reported]
    constructor
    · rintro ⟨⟨c,holds,atStart,atStop⟩,onTail⟩
      let w (v : Nat) := if v ∈ points q.1 q.2.1 ∨ v ∈ points q.1 q.2.2 then c v else a v
      have keep (v : Nat) (ext : Exterior q v) : w v = a v := by
        rcases ext with eq | eq | ⟨left,right⟩
        · subst v; simp [w,atStart]
        · subst v; simp [w,atStop]
        · simp [w,left,right]
      have onCycle (v : Nat) (used : v ∈ (cycle q.1 q.2.1 q.2.2).vars) : w v = c v := by
        obtain ⟨r,hr,sign,lit⟩ := CNF.mem_vars.mp used
        rcases List.mem_append.mp hr with left | right
        · have hit := formula_vars (CNF.mem_vars.mpr ⟨r,left,sign,lit⟩)
          simp [w,hit]
        · have hit := formula_vars (CNF.mem_vars.mpr ⟨r,right,sign,lit⟩)
          simp [w,hit]
      exact ⟨w,keep,by simp [CNF.eval_append,CNF.eval_congr onCycle,CNF.eval_congr (fun v hv => keep v (scope v hv)),holds,onTail]⟩
    · rintro ⟨w,keep,model⟩
      have hit : (cycle q.1 q.2.1 q.2.2).eval w = true ∧ tail.eval w = true := by
        simpa only [CNF.eval_append,Bool.and_eq_true] using model
      refine ⟨⟨w,hit.1,keep _ (.inl rfl),keep _ (.inr (.inl rfl))⟩,?_⟩
      exact (CNF.eval_congr (fun v hv => keep v (scope v hv))).symm.trans hit.2
  next => contradiction

theorem reduce_sat {q : Arcs} {tail out : CNF Nat} (answer : reduce (q,tail) = some out) :
    out.Satisfiable ↔ (cycle q.1 q.2.1 q.2.2 ++ tail : CNF Nat).Satisfiable := by
  constructor
  · rintro ⟨a,model⟩
    obtain ⟨b,_,holds⟩ := (reduce_models answer a).mp model
    exact ⟨b,holds⟩
  · rintro ⟨a,model⟩
    exact ⟨a,(reduce_models answer a).mpr ⟨a,fun _ _ => rfl,model⟩⟩

theorem reduce_total {q : Arcs} {tail : CNF Nat} (ok : ClosedArcs q.1 q.2.1 q.2.2)
    (scope : ∀ v ∈ tail.vars, Exterior q v) : ∃ out, reduce (q,tail) = some out := by
  obtain ⟨report,hit⟩ := scan_total ok
  exact ⟨render q report ++ tail,by simp [reduce,(exteriorRows_exact q tail).mpr scope,hit]⟩

theorem reduce_size {q : Arcs} {tail out : CNF Nat} (answer : reduce (q,tail) = some out) :
    out.length ≤ 2 + tail.length := by
  unfold reduce at answer
  split at answer
  · obtain ⟨⟨l,r⟩,_,eq⟩ := Option.map_eq_some_iff.mp answer
    subst out
    cases l <;> cases r <;> simp [render,emit]
    omega
  · contradiction

private abbrev N := encNat
private abbrev P := encPair encBool encBool
private abbrev O := encOption P
private abbrev E := encPair N P
private abbrev L := encList E
private abbrev Ns := encList N
private abbrev Q := encPair N (encPair L L)

private theorem append_poly : ComputableInPolyTime (fun p : Option Pair × Pair => append p.1 p.2)
    (encPair O P) O := by
  let prior := snd (encPair O P) P
  let edge := (fst (encPair O P) P).snd'
  have body := (beq prior.snd' edge.fst').ite (const none (encOut := O))
    ((optionSome P).comp (prior.fst'.prod edge.snd'))
  exact (optionElimWithInput (body := fun (p : Option Pair × Pair) r =>
    if r.2 == p.2.1 then none else some (r.1,p.2.2)) (fst O P) (const none) body).of_enc_eq (by
      rintro ⟨_ | ⟨a,b⟩,c,d⟩
      · rfl
      · cases b <;> cases c <;> rfl)

theorem compress_poly : ComputableInPolyTime (fun p : Pair × List Pair => compress p.1 p.2)
    (encPair P (encList P)) O := by
  have bounded (s : Option Pair) : (O s).length ≤ 16 := by
    rcases s with _ | ⟨a,b⟩
    · decide
    · cases a <;> cases b <;> decide
  exact foldl_of_bounded_growth (snd P (encList P)) ((optionSome P).comp (fst P (encList P)))
    append_poly (growth := 16) (fun prior next => (bounded (append prior next)).trans (by omega))

theorem blocked_poly : ComputableInPolyTime blocked L O := by
  let namesAndSigns : ComputableInPolyTime (fun xs : List Link => xs.map Prod.snd) L (encList P) :=
    mapWithInput id' (snd N P |>.comp (snd L E))
  let signs := (headD (encA := P) (encL := encList P) (false,false)).prod (listTail P)
  have run := ((listIsEmpty' P).ite (const none) (compress_poly.comp signs)).comp namesAndSigns
  exact run.of_enc_eq (fun xs => by cases xs <;> rfl)

private theorem finish_view (start : Nat) (xs : List Link) :
    finish start xs = (xs.reverse.headD (start,(false,false))).1 := by
  induction xs generalizing start with
  | nil => rfl
  | cons link rest ih =>
      rw [show finish start (link :: rest) = finish link.1 rest from rfl,ih,List.reverse_cons]
      cases rest.reverse <;> rfl

private theorem finish_poly : ComputableInPolyTime (fun p : Nat × List Link => finish p.1 p.2) (encPair N L) N := by
  let head := listHeadDWithInput ((listReverse E).comp (snd N L))
    ((fst N L).prod (const (false,false) (encOut := P)))
  exact head.fst'.of_enc_eq (fun p => congrArg N (finish_view p.1 p.2))

private theorem points_poly : ComputableInPolyTime (fun p : Nat × List Link => points p.1 p.2) (encPair N L) Ns :=
  cons' (fst N L) (mapWithInput (snd N L) ((fst N P).comp (snd (encPair N L) E)))

theorem checkArcs_poly : ComputableInPolyTime checkArcs Q encBool := by
  let start := fst N (encPair L L)
  let paths := snd N (encPair L L)
  let left := paths.fst'
  let right := paths.snd'
  let leftNames := points_poly.comp (start.prod left)
  let rightNames := points_poly.comp (start.prod right)
  let stop := finish_poly.comp (start.prod left)
  let last := finish_poly.comp (start.prod right)
  let inQuery := fst Q N
  let v := snd Q N
  let allowed := bool_or' (bool_or' (beq v (start.comp inQuery)) (beq v (stop.comp inQuery)))
    (bool_not.comp (contains (rightNames.comp inQuery) v))
  have shared := allWithInput (test := fun (p : Arcs) v =>
    (v == p.1) || (v == finish p.1 p.2.1) || !(points p.1 p.2.2).contains v) leftNames allowed
  have nonempty := bool_and' (bool_not.comp ((listIsEmpty' E).comp left)) (bool_not.comp ((listIsEmpty' E).comp right))
  exact bool_and' (bool_and' (bool_and' (bool_and' nonempty (decide_nodup leftNames))
    (decide_nodup rightNames)) (beq last stop)) shared

theorem scan_poly : ComputableInPolyTime scan Q (encOption (encPair O O)) := by
  let paths := snd N (encPair L L)
  have value := (blocked_poly.comp paths.fst').prod (blocked_poly.comp paths.snd')
  exact checkArcs_poly.ite ((optionSome (encPair O O)).comp value) (const none)

private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev T := encPair Q C
private abbrev S := encPair O O

private theorem emit_poly : ComputableInPolyTime (fun p : (Nat × Nat) × Option Pair => emit p.1.1 p.1.2 p.2)
    (encPair (encPair N N) O) C := by
  let X := encPair (encPair N N) O
  let ends := ((fst X P).fst')
  let signs := snd X P
  let left := ends.fst'.prod (bool_not.comp signs.fst')
  let right := ends.snd'.prod (bool_not.comp signs.snd')
  have output := cons' (cons' left (cons' right (const ([] : Clause Nat) (encOut := R)))) (const ([] : CNF Nat))
  exact (optionElimWithInput (body := fun (p : (Nat × Nat) × Option Pair) r => [row p.1.1 p.1.2 r])
    (snd (encPair N N) O) (const []) output).of_enc_eq (by rintro ⟨⟨a,b⟩,r⟩; cases r <;> rfl)

private theorem render_poly : ComputableInPolyTime (fun p : Arcs × Report => render p.1 p.2) (encPair Q S) C := by
  let q := fst Q S
  let out := snd Q S
  let a := (fst N (encPair L L)).comp q
  let left := ((snd N (encPair L L)).fst').comp q
  let ends := a.prod (finish_poly.comp (a.prod left))
  exact listAppend' (emit_poly.comp (ends.prod out.fst')) (emit_poly.comp (ends.prod out.snd'))

private theorem outside_poly : ComputableInPolyTime (fun p : Arcs × Nat => outside p.1 p.2) (encPair Q N) encBool := by
  let q := fst Q N
  let v := snd Q N
  let start := (fst N (encPair L L)).comp q
  let paths := (snd N (encPair L L)).comp q
  let l := start.prod paths.fst'
  let r := start.prod paths.snd'
  let finish := finish_poly.comp l
  exact bool_or' (bool_or' (beq v start) (beq v finish))
    (bool_and' (bool_not.comp (contains (points_poly.comp l) v)) (bool_not.comp (contains (points_poly.comp r) v)))

private theorem exteriorRows_poly :
    ComputableInPolyTime (fun p : Arcs × CNF Nat => exteriorRows p.1 p.2) T encBool := by
  let pair := fst (encPair T R) BatchBinary.encLit
  let q := (fst Q C).comp pair.fst'
  let v := (snd (encPair T R) BatchBinary.encLit).fst'
  exact allWithInput (snd Q C) (allWithInput (snd T R) (outside_poly.comp (q.prod v)))

theorem reduce_poly : ComputableInPolyTime reduce T (encOption C) := by
  let p := fst T S
  let report := snd T S
  let rendered := render_poly.comp (((fst Q C).comp p).prod report)
  let output := (optionSome C).comp (listAppend' rendered ((snd Q C).comp p))
  let scanned := scan_poly.comp (fst Q C)
  have replace := optionElimWithInput (body := fun (p : Arcs × CNF Nat) r => some (render p.1 r ++ p.2))
    scanned (const none) output
  exact (exteriorRows_poly.ite replace (const none)).of_enc_eq (fun p => by
    cases tested : exteriorRows p.1 p.2 <;> cases hit : scan p.1 <;> simp [reduce,tested,hit])

end CanonicalResidual.LinearTwoPinMinimum.PathSummary
