import ResidualAffinePhaseMaskPlaneWords

/-! Try shared plane directions before any global assignment enumeration. -/
namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.PlaneWords

open Cslib.Logic.PL Cslib.Complexity
open AffineRows (Eqn Equations)
open Cofactor (Assignment)
open TwoTerminal (Names)
open ParityElimination (evalSupport)
open AffineClauseVolume (Satisfiable)

abbrev Denials := List Equations
abbrev Chart := Names × Names
abbrev Plan := Names × (Axes × Denials)

def active (ds : Denials) : Denials := ds.filter XORSAT.solve

def vocabulary (ds : Denials) : Names := (ds.flatMap XORSAT.labels).dedup

def profile (ns : Names) (rows : Equations) : Axes :=
  ((rows.map fun e => canonical ns e.vars).filter fun s => !s.isEmpty).dedup

def plane (ns : Names) (rows : Equations) : Axes :=
  match profile ns rows with
  | x::y::_ => [x,y,add ns x y]
  | _ => []

def samePlane (p q : Axes) : Bool := p.all q.contains && q.all p.contains

theorem samePlane_exact (p q : Axes) : samePlane p q = true ↔ p ⊆ q ∧ q ⊆ p := by
  simp only [samePlane,Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem]
  rfl

def representative (ps : List Axes) (p : Axes) : Axes :=
  (ps.find? (samePlane p)).getD p

theorem representative_eq {ps : List Axes} {p q : Axes} (listed : q ∈ ps) (same : samePlane p q = true) :
    representative ps p = representative ps q := by
  obtain ⟨pq,qp⟩ := (samePlane_exact ..).mp same
  have tests : samePlane p = samePlane q := by
    funext t
    apply Bool.eq_iff_iff.mpr
    rw [samePlane_exact,samePlane_exact]
    exact ⟨fun h => ⟨fun _ v => h.1 (qp v),fun _ v => pq (h.2 v)⟩,
      fun h => ⟨fun _ v => h.1 (pq v),fun _ v => qp (h.2 v)⟩⟩
  unfold representative
  rw [tests]
  cases hit : ps.find? (samePlane q) with
  | none =>
    exact False.elim ((List.find?_eq_none.mp hit) q listed ((samePlane_exact ..).mpr
      ⟨fun _ h => h,fun _ h => h⟩))
  | some _ => rfl

def sharedIn (ps : List Axes) (p : Axes) : Axes :=
  p.filter fun s => ps.any fun q => !samePlane p q && q.contains s

def localAxes (ps : List Axes) (p : Axes) : Axes :=
  let fixed := sharedIn ps p
  fixed ++ ((p.filter fun s => !fixed.contains s).take (2-fixed.length))

def charts (axes : Axes) : List Chart := ([]::axes).flatMap fun x => ([]::axes).map fun y => (x,y)

theorem chart_mem {axes : Axes} {p : Chart} (hp : p ∈ charts axes) : p.1 ∈ []::axes ∧ p.2 ∈ []::axes := by
  obtain ⟨x,hx,hy⟩ := List.mem_flatMap.mp hp
  obtain ⟨y,listed,rfl⟩ := List.mem_map.mp hy
  exact ⟨hx,listed⟩

def code (ns : Names) (p : Chart) (s : Names) : Option (Bool × Bool) :=
  let t := canonical ns s
  if t.isEmpty then some (false,false)
  else if t == p.1 then some (true,false)
  else if t == p.2 then some (false,true)
  else if t == add ns p.1 p.2 then some (true,true)
  else none

def covers (ns : Names) (r : Equations) (p : Chart) : Bool :=
  r.all fun e => (code ns p e.vars).isSome

def chartFor (ns : Names) (axes : Axes) (r : Equations) : Option Chart :=
  (charts axes).find? (covers ns r)

def extra (ns : Names) (axes : Axes) (r : Equations) : Axes :=
  match profile ns r with
  | [x] => if (chartFor ns axes r).isSome then [] else [x]
  | _ => []

def dictionary (ns : Names) (rs : Denials) : Axes :=
  let ps := rs.map (plane ns)
  let common := (ps.flatMap fun p => localAxes ps (representative ps p)).dedup
  (common ++ rs.flatMap (extra ns common)).dedup

def prepare (ds : Denials) : Plan :=
  let rs := active ds
  let ns := vocabulary rs
  (ns,(dictionary ns rs,rs))

def chartVars (axes : Axes) (p : Chart) (bits : Bool × Bool) : Names :=
  (if bits.1 && !p.1.isEmpty then [axes.idxOf p.1] else []) ++
  (if bits.2 && !p.2.isEmpty then [axes.idxOf p.2] else [])

def rewriteRow (ns : Names) (axes : Axes) (p : Chart) (e : Eqn) : Eqn :=
  ⟨chartVars axes p ((code ns p e.vars).getD (false,false)),e.rhs⟩

def emit (ns : Names) (axes : Axes) (r : Equations) : Option (CNF Nat) :=
  (chartFor ns axes r).bind fun p => SeedBinary.encode (r.map (rewriteRow ns axes p))

def axesValid (ns : Names) (axes : Axes) : Bool :=
  axes.all fun x => canonical ns x == x

def decidePlan (p : Plan) : Option (CNF Nat) :=
  if axesValid p.1 p.2.1 && full p.2.1 then SeedBinary.gather (p.2.2.map (emit p.1 p.2.1))
  else none

def translate (ds : Denials) : Option (CNF Nat) := decidePlan (prepare ds)

theorem axesValid_exact {ns : Names} {axes : Axes} (ok : axesValid ns axes = true)
    (unique : ns.Nodup) {x : Names} (used : x ∈ []::axes) : x.Nodup ∧ x ⊆ ns := by
  rcases List.mem_cons.mp used with rfl | later
  · simp
  · have canonicalEq := beq_iff_eq.mp (List.all_eq_true.mp ok x later)
    exact ⟨canonicalEq ▸ unique.filter _,canonicalEq ▸ canonical_subset ns x⟩

private theorem chartVars_bound {axes : Axes} {p : Chart} {bits : Bool × Bool}
    (left : p.1 ∈ []::axes) (right : p.2 ∈ []::axes) :
    ∀ i ∈ chartVars axes p bits, i < axes.length := by
  intro i hi
  rcases List.mem_append.mp hi with hl | hr
  · split at hl
    · rename_i on
      obtain rfl := List.mem_singleton.mp hl
      apply List.idxOf_lt_length_iff.mpr
      exact (List.mem_cons.mp left).resolve_left fun eq => by simp [eq] at on
    · cases hl
  · split at hr
    · rename_i on
      obtain rfl := List.mem_singleton.mp hr
      apply List.idxOf_lt_length_iff.mpr
      exact (List.mem_cons.mp right).resolve_left fun eq => by simp [eq] at on
    · cases hr

private theorem chunk_eval (axes : Axes) (s : Names) (listed : s ∈ []::axes)
    (b : Bool) (a : Assignment) :
    ((if b && !s.isEmpty then [axes.idxOf s] else []).map (coord axes a)).sum =
      if b then evalSupport s a else false := by
  rcases List.mem_cons.mp listed with rfl | used
  · cases b <;> rfl
  · cases b
    · rfl
    · cases s with
      | nil => rfl
      | cons v tail =>
        simp [coord_idx used,show (false : Bool) = 0 from rfl]

theorem code_eval {ns : Names} {axes : Axes} {p : Chart} {s : Names} {bits : Bool × Bool}
    (hit : code ns p s = some bits) (left : p.1 ∈ []::axes) (right : p.2 ∈ []::axes)
    (valid : axesValid ns axes = true) (unique : ns.Nodup) (distinct : s.Nodup) (inside : s ⊆ ns)
    (a : Assignment) : ((chartVars axes p bits).map (coord axes a)).sum = evalSupport s a := by
  have lx := axesValid_exact valid unique left
  have ly := axesValid_exact valid unique right
  have nsEval := canonical_eval unique distinct inside a
  let t := canonical ns s
  change (if t.isEmpty then some (false,false) else if t == p.1 then some (true,false)
    else if t == p.2 then some (false,true) else if t == add ns p.1 p.2 then some (true,true)
    else none) = some bits at hit
  have whole (b : Bool × Bool) :
      ((chartVars axes p b).map (coord axes a)).sum =
        (if b.1 then evalSupport p.1 a else false) + (if b.2 then evalSupport p.2 a else false) := by
    rw [chartVars,List.map_append,List.sum_append,chunk_eval axes _ left,chunk_eval axes _ right]
  rw [whole,← nsEval]
  split at hit
  · rename_i empty
    obtain rfl := Option.some.inj hit
    have emptyEq : t = [] := List.isEmpty_iff.mp empty
    rw [show canonical ns s = [] from emptyEq]
    rfl
  · split at hit
    · rename_i same
      obtain rfl := Option.some.inj hit
      rw [show canonical ns s = p.1 from beq_iff_eq.mp same]
      exact add_zero _
    · split at hit
      · rename_i same
        obtain rfl := Option.some.inj hit
        rw [show canonical ns s = p.2 from beq_iff_eq.mp same]
        exact zero_add _
      · split at hit
        · rename_i equal
          obtain rfl := Option.some.inj hit
          rw [show canonical ns s = add ns p.1 p.2 from beq_iff_eq.mp equal,
            add_eval unique lx.1 ly.1 lx.2 ly.2]
          rfl
        · cases hit

theorem emit_exact {ns : Names} {axes : Axes} {r : Equations} {out : CNF Nat}
    (hit : emit ns axes r = some out) (valid : axesValid ns axes = true) (unique : ns.Nodup)
    (within : ∀ e ∈ r, e.vars ⊆ ns) (distinct : ∀ e ∈ r, e.vars.Nodup) (a : Assignment) :
    out.eval (coord axes a) = true ↔ ¬ r.Holds a := by
  unfold emit at hit
  cases got : chartFor ns axes r with
  | none => simp [got] at hit
  | some p =>
    have found : SeedBinary.encode (r.map (rewriteRow ns axes p)) = some out := by simpa [got] using hit
    have ⟨left,right⟩ := chart_mem (List.mem_of_find?_eq_some got)
    have coversAll : covers ns r p = true :=
      (List.find?_eq_some_iff_append (p := covers ns r)).mp got |>.1
    rw [SeedBinary.encode_exact found]
    apply not_congr
    simp only [List.forall_mem_map,AffineSystem.Holds]
    refine forall₂_congr fun e he => ?_
    have existsCode := List.all_eq_true.mp coversAll e he
    cases bits : code ns p e.vars with
    | none => simp [bits] at existsCode
    | some w =>
      simpa only [rewriteRow,bits,Option.getD_some,AffineEquation.Holds,evalSupport] using
        (show ((chartVars axes p w).map (coord axes a)).sum = e.rhs ↔ evalSupport e.vars a = e.rhs by
          rw [code_eval bits left right valid unique (distinct e he) (within e he) a])

theorem emit_width {ns : Names} {axes : Axes} {r : Equations} {out : CNF Nat}
    (hit : emit ns axes r = some out) : ∀ c ∈ out, c.length ≤ 2 := by
  unfold emit at hit
  cases got : chartFor ns axes r with
  | none => simp [got] at hit
  | some p => exact SeedBinary.encode_width (show SeedBinary.encode _ = some out from by simpa [got] using hit)

private theorem seedBinary_uses {E : Equations} {out : CNF Nat}
    (hit : SeedBinary.encode E = some out) {c : Row} (listed : c ∈ out) {l : Literal Nat} (used : l ∈ c) :
    l.1 ∈ XORSAT.labels E := by
  unfold SeedBinary.encode at hit
  split at hit
  · obtain rfl := Option.some.inj hit
    cases listed
  · split at hit
    · obtain rfl := Option.some.inj hit
      obtain ⟨w,_,rfl⟩ := List.mem_map.mp listed
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp used
      exact hv
    · cases hit

theorem emit_bounded_names {ns : Names} {axes : Axes} {r : Equations} {out : CNF Nat}
    (hit : emit ns axes r = some out) {c : Row} (listed : c ∈ out) {l : Literal Nat} (used : l ∈ c) :
    l.1 < axes.length := by
  unfold emit at hit
  cases got : chartFor ns axes r with
  | none => simp [got] at hit
  | some p =>
    have found : SeedBinary.encode (r.map (rewriteRow ns axes p)) = some out := by simpa [got] using hit
    have ⟨left,right⟩ := chart_mem (List.mem_of_find?_eq_some got)
    obtain ⟨e,he,hv⟩ := XORSAT.mem_labels.mp (seedBinary_uses found listed used)
    obtain ⟨old,_,rfl⟩ := List.mem_map.mp he
    exact chartVars_bound left right l.1 hv

private theorem gather_rows {ns : Names} {axes : Axes} {rs : Denials} {out : CNF Nat}
    (got : SeedBinary.gather (rs.map (emit ns axes)) = some out) :
    (∀ r ∈ rs, ∃ f, emit ns axes r = some f) ∧
      out = rs.flatMap fun r => (emit ns axes r).getD [] := by
  unfold SeedBinary.gather at got
  split at got
  · rename_i all
    refine ⟨fun r hr => ?_,?_⟩
    · have ready := List.all_eq_true.mp all _ (List.mem_map_of_mem hr)
      cases produced : emit ns axes r with
      | none => simp [produced] at ready
      | some f => exact ⟨f,rfl⟩
    · simpa only [List.flatMap_map,Function.comp_apply] using (Option.some.inj got).symm
  · cases got

theorem translate_width {ds : Denials} {out : CNF Nat} (hit : translate ds = some out) :
    ∀ c ∈ out, c.length ≤ 2 := by
  unfold translate decidePlan at hit
  split at hit
  · obtain ⟨each,eq⟩ := gather_rows hit
    intro c hc
    rw [eq] at hc
    obtain ⟨r,hr,inR⟩ := List.mem_flatMap.mp hc
    obtain ⟨f,found⟩ := each r hr
    rw [found,Option.getD_some] at inR
    exact emit_width found c inR
  · cases hit

theorem translate_exact {ds : Denials} {out : CNF Nat} (hit : translate ds = some out)
    (distinct : ∀ r ∈ ds, ∀ e ∈ r, e.vars.Nodup) :
    out.Satisfiable ↔ ∃ a : Assignment, ∀ r ∈ ds, ¬ r.Holds a := by
  let rs := active ds
  let ns := vocabulary rs
  let axes := dictionary ns rs
  change (if axesValid ns axes && full axes then SeedBinary.gather (rs.map (emit ns axes)) else none) = some out at hit
  split at hit
  · rename_i checked
    obtain ⟨valid,wide⟩ := Bool.and_eq_true_iff.mp checked
    obtain ⟨each,eq⟩ := gather_rows hit
    have reading (a : Assignment) :
        out.eval (coord axes a) = true ↔ ∀ r ∈ ds, ¬ r.Holds a := by
      rw [eq,CNF.eval_eq_true_iff]
      simp only [List.forall_mem_flatMap]
      have block (r : Equations) (hr : r ∈ rs) :
          ((emit ns axes r).getD []).eval (coord axes a) = true ↔ ¬ r.Holds a := by
        obtain ⟨f,found⟩ := each r hr
        rw [found,Option.getD_some]
        exact emit_exact found valid (List.nodup_dedup _)
          (fun e he v hv => List.mem_dedup.mpr (List.mem_flatMap.mpr ⟨r,hr,XORSAT.mem_labels.mpr ⟨e,he,hv⟩⟩))
          (distinct r (List.mem_filter.mp hr).1) a
      constructor
      · intro h r hr denied
        have live := (XORSAT.solve_eq_true_iff r).mpr ⟨a,denied⟩
        have inRs : r ∈ rs := List.mem_filter.mpr ⟨hr,live⟩
        exact (block r inRs).mp ((CNF.eval_eq_true_iff ..).mpr (h r inRs)) denied
      · exact fun h r hr => (CNF.eval_eq_true_iff ..).mp ((block r hr).mpr (h r (List.mem_filter.mp hr).1))
    constructor
    · rintro ⟨expected,yes⟩
      obtain ⟨a,reads⟩ := (full_exact axes).mp wide expected
      have same : out.eval (coord axes a) = out.eval expected := by
        apply CNF.eval_congr
        intro v hv
        obtain ⟨c,hc,b,used⟩ := CNF.mem_vars.mp hv
        rw [eq] at hc
        obtain ⟨r,hr,inside⟩ := List.mem_flatMap.mp hc
        obtain ⟨f,found⟩ := each r hr
        rw [found,Option.getD_some] at inside
        exact reads v (emit_bounded_names found inside used)
      exact ⟨a,(reading a).mp (same.trans yes)⟩
    · rintro ⟨a,good⟩
      exact ⟨_,(reading a).mpr good⟩
  · cases hit

def denials (f : CNF Nat) (d : SeedBinary.Catalog) : Denials :=
  f.map fun r => r.map (SeedBinary.read d)

def compile (q : Query) : Option (CNF Nat) :=
  let F := SeedBinary.extend q
  let data := SignedAffineStamps.analyze F
  if data.1 then translate (denials q.2 (XORSAT.labels F,data.2)) else some [[]]

theorem compile_exact {q : Query} {out : CNF Nat} (hit : compile q = some out) :
    out.Satisfiable ↔ Satisfiable q := by
  let F := SeedBinary.extend q
  change (if (SignedAffineStamps.analyze F).1 then
    translate (denials q.2 (SeedBinary.data F)) else some [[]]) = some out at hit
  split at hit
  · rename_i live
    have tape : (SignedAffineStamps.certificate F).2 = true := live
    have simple : ∀ r ∈ denials q.2 (SeedBinary.data F), ∀ e ∈ r, e.vars.Nodup := by
      intro r hr e he
      obtain ⟨c,_,rfl⟩ := List.mem_map.mp hr
      obtain ⟨l,_,rfl⟩ := List.mem_map.mp he
      exact SeedBinary.read_nodup F l
    rw [translate_exact hit simple]
    have reading {seed model : Assignment} (agrees : SeedBinary.Reads F seed model) :
        (∀ r ∈ denials q.2 (SeedBinary.data F), ¬ r.Holds seed) ↔ q.2.eval model = true := by
      rw [CNF.eval_eq_true_iff]
      simp only [denials,List.forall_mem_map]
      apply forall₂_congr
      intro r hr
      rw [SeedBinary.denial_exact agrees r (fun _ hl => SeedBinary.ordinary_named hr hl)]
      cases r.eval model <;> decide
    constructor
    · rintro ⟨seed,allowed⟩
      have size : ((XORSAT.labels F).map seed).length = (XORSAT.labels F).length := List.length_map _
      obtain ⟨model,board,reads⟩ := SignedAffineStamps.seed_model F tape size
      exact ⟨model,(SeedBinary.extend_holds ..).mp board,(reading reads).mp allowed⟩
    · rintro ⟨model,board,ordinary⟩
      have valid : F.Holds model := (SeedBinary.extend_holds ..).mpr board
      exact ⟨model,(reading (fun _ hv => SignedAffineStamps.stamp_value F valid hv)).mpr ordinary⟩
  · rename_i no
    obtain rfl := Option.some.inj hit
    constructor
    · rintro ⟨a,ha⟩
      simp [CNF.eval_cons,Clause.eval_nil] at ha
    · rintro ⟨a,ha,_⟩
      exact (no ((SignedAffineStamps.analyze_live F).mpr ⟨a,(SeedBinary.extend_holds ..).mpr ha⟩)).elim

theorem compile_width {q : Query} {out : CNF Nat} (hit : compile q = some out) :
    ∀ c ∈ out, c.length ≤ 2 := by
  unfold compile at hit
  dsimp only at hit
  split at hit
  · exact translate_width hit
  · obtain rfl := Option.some.inj hit
    simp

def solve (q : Query) : Option Bool :=
  match compile q with
  | some out => some (TwoSAT.solve out)
  | none => SeedBinary.solve q

theorem solve_exact {q : Query} {b : Bool} (hit : solve q = some b) : b = true ↔ Satisfiable q := by
  cases got : compile q with
  | none => exact SeedBinary.solve_exact (by simpa only [solve,got] using hit)
  | some out =>
    have eq : TwoSAT.solve out = b := by simpa only [solve,got,Option.some.injEq] using hit
    rw [← eq,TwoSAT.solve_eq_true_iff,and_iff_right (compile_width got)]
    exact compile_exact got

def tryMask (p : Probe) : Option Bool := solve (compileMixed p)

theorem tryMask_exact {p : Probe} {b : Bool} (hit : tryMask p = some b) : b = true ↔ HasMask p :=
  (solve_exact hit).trans (compileMixed_exact p)

def prune (p : Probe) : Query :=
  if tryMask p == some true then pinState p.1 p.2.1 (!p.2.2) else p.1

theorem prune_sat (p : Probe) : Satisfiable (prune p) ↔ Satisfiable p.1 := by
  unfold prune
  split
  · rename_i test
    exact hasMask_prune ((tryMask_exact (beq_iff_eq.mp test)).mp rfl)
  · rfl

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.PlaneWords
