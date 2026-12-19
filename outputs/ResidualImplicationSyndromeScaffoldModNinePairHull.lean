import ResidualImplicationSyndromeScaffoldModNineClosure
import ResidualImplicationSyndromeScaffoldZeroSums

/-! Project pairs of Boolean coordinates from one saturated affine trace. The
state of each two-coordinate projection contains at most nine field pairs. -/
namespace CanonicalResidual.ImplicationSyndrome.SharedFrame.LeafMessages.History.Scaffold.Periods.Counting.Nine.Projection.Closure.PairHull

open Cslib.Logic.PL
open ModThreeDense (F Input dot)
open ModThreeDense.Signatures (Trace)
open Differences (Entry)

set_option maxHeartbeats 1800000
set_option maxRecDepth 15000

abbrev Point := F × F

def entries3 : List F := [0,1,2]

theorem mem_entries3 : ∀ x : F, x ∈ entries3 := by decide +kernel

def shift (p c : Point) (d : F) : Point := (p.1 + c.1*d,p.2 + c.2*d)

def spread (points : List Point) (c : Point) : List Point :=
  (points.flatMap fun p => entries3.map (shift p c)).dedup

theorem mem_spread {points : List Point} {c atPoint : Point} :
    atPoint ∈ spread points c ↔ ∃ p ∈ points,∃ d : F,shift p c d = atPoint := by
  simp only [spread,List.mem_dedup,List.mem_flatMap,List.mem_map,mem_entries3,true_and]

theorem spread_small (ps : List Point) (c : Point) : (spread ps c).length ≤ 9 := by
  have card : Fintype.card Point = 9 := by decide +kernel
  exact card ▸ List.Nodup.length_le_card (List.nodup_dedup _)

theorem fold_exact {xs ys : List F} (len : xs.length = ys.length)
    (points : List Point) (v : Point) :
    v ∈ (xs.zip ys).foldl spread points ↔
      ∃ p ∈ points,∃ seed : List F,seed.length = xs.length ∧
        (p.1 + dot xs seed,p.2 + dot ys seed) = v := by
  induction xs generalizing ys points with
  | nil =>
    cases ys with
    | nil => simp [dot]
    | cons => simp at len
  | cons x xs ih =>
    cases ys with
    | nil => simp at len
    | cons y ys =>
      have tail : xs.length = ys.length := by simpa using len
      rw [List.zip_cons_cons,List.foldl_cons,ih tail]
      constructor
      · rintro ⟨w,hw,seed,hs,eq⟩
        obtain ⟨p,hp,d,rfl⟩ := mem_spread.mp hw
        refine ⟨p,hp,d :: seed,by simp [hs],?_⟩
        exact (show (p.1 + dot (x::xs) (d::seed),p.2 + dot (y::ys) (d::seed)) =
            ((shift p (x,y) d).1 + dot xs seed,(shift p (x,y) d).2 + dot ys seed) by
          simp only [shift,dot]; congr 1 <;> ring).trans eq
      · rintro ⟨p,hp,seed,hs,eq⟩
        cases seed with
        | nil => simp at hs
        | cons d seed =>
          refine ⟨shift p (x,y) d,mem_spread.mpr ⟨p,hp,d,rfl⟩,seed,by simpa using hs,?_⟩
          exact (show ((shift p (x,y) d).1 + dot xs seed,(shift p (x,y) d).2 + dot ys seed) =
              (p.1 + dot (x::xs) (d::seed),p.2 + dot (y::ys) (d::seed)) by
            simp only [shift,dot]; congr 1 <;> ring).trans eq

def image (x y : ModThreeDense.Row) : List Point :=
  (x.coeffs.zip y.coeffs).foldl spread [(-x.rhs,-y.rhs)]

theorem image_exact {x y : ModThreeDense.Row} (len : x.coeffs.length = y.coeffs.length) (v : Point) :
    v ∈ image x y ↔ ∃ seed : List F,seed.length = x.coeffs.length ∧
      (ModThreeDense.value x seed,ModThreeDense.value y seed) = v := by
  rw [image,fold_exact len]
  simp only [List.mem_singleton]
  simp [ModThreeDense.value,sub_eq_add_neg,add_comm]

theorem image_signature_exact {q : Input} (width : ModThreeDense.Width q.width q.rows)
    (feasible : ModThreeDense.Satisfiable q.width q.rows) {x y : ModThreeDense.Row}
    (lx : x.coeffs.length = q.width) (ly : y.coeffs.length = q.width) (v : Point) :
    let ps := ModThreeDense.Signatures.trace q.width q.rows
    v ∈ image (ModThreeDense.Signatures.signature ps x) (ModThreeDense.Signatures.signature ps y) ↔
      ∃ a : List F,a.length = q.width ∧ ModThreeDense.Holds q.rows a ∧
        (ModThreeDense.value x a,ModThreeDense.value y a) = v := by
  intro ps
  simp only [ModThreeDense.Signatures.signature_exact]
  have length (r : ModThreeDense.Row) : (ModThreeDense.Signatures.normal ps r).coeffs.length = q.width :=
    (ModThreeDense.Signatures.normal_length ..).trans (ModThreeDense.Signatures.trace_length ..)
  rw [image_exact ((length x).trans (length y).symm),length x]
  constructor
  · rintro ⟨seed,len,eq⟩
    obtain ⟨a,ha,model,free⟩ := ModThreeDense.Signatures.choose_free width feasible len
    have same (r : ModThreeDense.Row) (lr : r.coeffs.length = q.width) :
        ModThreeDense.value (ModThreeDense.Signatures.normal ps r) seed = ModThreeDense.value r a := by
      rw [← ModThreeDense.Signatures.normal_value width lr ha model]
      rw [ModThreeDense.Signatures.normal_mask,← free,← ModThreeDense.Signatures.normal_mask]
    exact ⟨a,ha,model,by simpa only [same x lx,same y ly] using eq⟩
  · rintro ⟨a,ha,model,eq⟩
    refine ⟨a,ha,?_⟩
    dsimp only [ps]
    rw [ModThreeDense.Signatures.normal_value width lx ha model,
      ModThreeDense.Signatures.normal_value width ly ha model]
    exact eq

def phases : List (Bool × Bool) := [(false,false),(false,true),(true,false),(true,true)]

private theorem mem_phases : ∀ p : Bool × Bool,p ∈ phases := by decide +kernel

def point (p : Bool × Bool) : Point := (fromBool p.1,fromBool p.2)

def forbid (x y : Nat) (p : Bool × Bool) : Clause Nat := [(x,!p.1),(y,!p.2)]

private theorem forbid_exact (a : Nat → Bool) (x y : Nat) (p : Bool × Bool) :
    (forbid x y p).eval a = true ↔ (a x,a y) ≠ p := by
  rcases p with ⟨u,v⟩
  cases u <;> cases v <;> cases hx : a x <;> cases hy : a y <;>
    simp [forbid,Clause.eval,Literal.eval,hx,hy]

def report (x y : Entry) : CNF Nat :=
  if x.1 == y.1 then [] else
    let allowed := image x.2 y.2
    (phases.filter fun p => !allowed.contains (point p)).map (forbid x.1 y.1)

theorem report_exact {x y : Entry} (different : x.1 ≠ y.1) (a : Nat → Bool) :
    (report x y).eval a = true ↔ point (a x.1,a y.1) ∈ image x.2 y.2 := by
  simp only [report,beq_iff_eq,ite_eq_right different,CNF.eval_map_eq_true_iff,
    List.mem_filter,mem_phases,true_and,Bool.not_eq_true',Bool.eq_false_iff,forbid_exact]
  constructor
  · intro all
    by_contra missing
    exact all (a x.1,a y.1) (fun seen => missing (List.contains_iff_mem.mp seen)) rfl
  · intro existsPoint p missing eq
    exact missing (List.contains_iff_mem.mpr (eq ▸ existsPoint))

def hull (bank : List Entry) : CNF Nat :=
  (bank.flatMap fun x => bank.flatMap (report x)).dedup

theorem hull_width (bank : List Entry) : ∀ r ∈ hull bank,r.length ≤ 2 := by
  intro r member
  obtain ⟨x,_,inside⟩ := List.mem_flatMap.mp (List.mem_dedup.mp member)
  obtain ⟨y,_,hit⟩ := List.mem_flatMap.mp inside
  unfold report at hit
  split at hit
  · simp at hit
  · obtain ⟨p,_,rfl⟩ := List.mem_map.mp hit
    simp [forbid]

theorem hull_sound {labels : List Nat} {q : Input} (len : q.width = labels.length)
    (width : ModThreeDense.Width q.width q.rows) {a : Nat → Bool}
    (model : ModThreeDense.Holds q.rows (labels.map (fromBool ∘ a))) :
    (hull (Differences.entries labels (ModThreeDense.Signatures.trace q.width q.rows))).eval a = true := by
  let bank := Differences.entries labels (ModThreeDense.Signatures.trace q.width q.rows)
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r member
  obtain ⟨x,hx,inside⟩ := List.mem_flatMap.mp (List.mem_dedup.mp member)
  obtain ⟨y,hy,hit⟩ := List.mem_flatMap.mp inside
  change x ∈ bank at hx
  change y ∈ bank at hy
  by_cases same : x.1 = y.1
  · simp [report,same] at hit
  apply (CNF.eval_eq_true_iff ..).mp ((report_exact same a).mpr ?_) r hit
  have size {e : Entry} (used : e ∈ bank) : e.2.coeffs.length = q.width := by
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp used
    rw [ModThreeDense.Signatures.signature_exact,ModThreeDense.Signatures.normal_length,
      ModThreeDense.Signatures.trace_length]
  apply (image_exact ((size hx).trans (size hy).symm) _).mpr
  refine ⟨labels.map (fromBool ∘ a),by simpa [size hx] using len.symm,?_⟩
  exact Prod.ext (Projection.entry_value len width a model hx) (Projection.entry_value len width a model hy)

def afterClosure (p : Problem) : Option (List Entry) :=
  (close p).elim none fun w => (ModThreeDense.Signatures.prepare (restrict p w.2)).map (Differences.entries p.1)

def discover (f : CNF Nat) : Option (List Entry) := (prepare f).bind afterClosure

theorem discover_materializes {f : CNF Nat} {a : Nat → Bool} (model : f.eval a = true) :
    ∃ (labels : List Nat) (q : Input),
      discover f = some (Differences.entries labels (ModThreeDense.Signatures.trace q.width q.rows)) ∧
      q.width = labels.length ∧ ModThreeDense.Width q.width q.rows ∧
        ModThreeDense.Holds q.rows (labels.map (fromBool ∘ a)) := by
  obtain ⟨q,hq,holds⟩ := Projection.boolean_projects model
  let p : Problem := (columns (recover f),q)
  have good : Good p := ModNineDense.Projection.project_width (compileWidth (recover f)) hq
  obtain ⟨active,pins,done,valid⟩ := close_sound good holds
  have ready : prepare f = some p := by simp [prepare,hq,p]
  have inScope : Scoped p.1 pins := by
    have final := close_valid p
    rw [done] at final
    exact final.2.1
  let restricted := restrict p pins
  have width := restrict_width good pins
  have ht := (restrict_exact inScope).mpr ⟨holds,valid⟩
  have len : restricted.width = p.1.length := good.1
  have yes : ModThreeDense.decide restricted = true := (ModThreeDense.decide_exact _).mpr
    ⟨width,_,(List.length_map _).trans len.symm,ht⟩
  have existsTrace := ModThreeDense.Signatures.prepare_exact restricted width
  rw [ite_eq_left yes] at existsTrace
  refine ⟨p.1,restricted,?_,len,width,ht⟩
  simp only [discover,ready,Option.bind_some,afterClosure,done,Option.elim_some]
  change (ModThreeDense.Signatures.prepare restricted).map (Differences.entries p.1) = _
  rw [existsTrace]
  rfl

theorem discover_sound {f : CNF Nat} {a : Nat → Bool} (model : f.eval a = true) :
    ∃ bank, discover f = some bank ∧ (hull bank).eval a = true := by
  obtain ⟨_,_,hit,len,width,holds⟩ := discover_materializes model
  exact ⟨_,hit,hull_sound len width holds⟩

open CanonicalResidual.ProjectionWidth
open CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot
open CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected

def board (bank : List Entry) : Projected.State := (hull bank,[])

def contractRows (h f : CNF Nat) : CNF Nat :=
  SignedQuotient.contract (SignedQuotient.buildPlan (h,[])) (f ++ h)

theorem contractRows_model (h f : CNF Nat) (a : Nat → Bool) :
    (contractRows h f).eval a = (f ++ h).eval
      (SignedPropagationSubstitution.restore (SignedQuotient.substitution (h,[])) a) := by
  rw [contractRows,SignedQuotient.contract,HornPair.clean_eval,SignedPropagationSubstitution.rewrite_eval]
  rfl

theorem contractRows_exact {h f : CNF Nat} (width : ∀ r ∈ h,r.length ≤ 2)
    (sound : ∀ a,f.eval a = true → h.eval a = true) : (contractRows h f).Satisfiable ↔ f.Satisfiable := by
  constructor
  · rintro ⟨a,model⟩
    rw [contractRows_model,CNF.eval_append,Bool.and_eq_true] at model
    exact ⟨_,model.1⟩
  · rintro ⟨a,model⟩
    have held := sound a model
    have full : (f ++ h).eval a = true := by simp only [CNF.eval_append,model,held,Bool.and_self]
    refine ⟨a,(contractRows_model h f a).trans ((CNF.eval_congr fun v _ => ?_).trans full)⟩
    let state : Projected.State := (h,[])
    by_cases named : v ∈ Projected.keys state
    · exact (SignedQuotient.board_restores (s := state) width held named).symm
    · have no : (SignedQuotient.buildPlan state).find? (fun p => p.1 == v) = none := by
        apply List.find?_eq_none.mpr
        intro p hp
        obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hp
        have ne : x ≠ v := fun h => named (h ▸ hx)
        simp [ne]
      change SignedPropagationSubstitution.restore (SignedQuotient.substitution state) a v = a v
      simp [SignedQuotient.substitution,CommonQuotient.lookup,no,SignedPropagationSubstitution.restore,
        SignedPropagationSubstitution.signedValue]

def contract (bank : List Entry) (f : CNF Nat) : CNF Nat := contractRows (hull bank) f

theorem contract_model (bank : List Entry) (f : CNF Nat) (a : Nat → Bool) :
    (contract bank f).eval a = (f ++ hull bank).eval
      (SignedPropagationSubstitution.restore (SignedQuotient.substitution (board bank)) a) :=
  contractRows_model (hull bank) f a

theorem contract_exact {f : CNF Nat} {bank : List Entry} (hit : discover f = some bank) :
    (contract bank f).Satisfiable ↔ f.Satisfiable := by
  apply contractRows_exact (hull_width bank)
  intro a model
  obtain ⟨actual,seen,held⟩ := discover_sound model
  cases Option.some.inj (hit.symm.trans seen)
  exact held

def tryHull (k cap : Nat) (f : CNF Nat) : Option Bool :=
  (discover f).elim (some false) fun bank => Closure.decideCNF k cap (contract bank f)

theorem tryHull_exact {k cap : Nat} {f : CNF Nat} {b : Bool} (hit : tryHull k cap f = some b) :
    b = true ↔ f.Satisfiable := by
  cases test : discover f with
  | none =>
    have eq : false = b := by simpa [tryHull,test] using hit
    subst b
    exact iff_of_false Bool.false_ne_true fun ⟨a,h⟩ => by
      obtain ⟨bank,seen,_⟩ := discover_sound h
      simp [test] at seen
  | some bank =>
    exact (Closure.decideCNF_exact (by simpa [tryHull,test] using hit)).trans (contract_exact test)

def decideCNF (k cap : Nat) (f : CNF Nat) : Option Bool :=
  (tryHull k cap f).orElse fun _ => Closure.decideCNF k cap f

theorem decideCNF_exact {k cap : Nat} {f : CNF Nat} {b : Bool} (hit : decideCNF k cap f = some b) :
    b = true ↔ f.Satisfiable := by
  cases first : tryHull k cap f with
  | none => exact Closure.decideCNF_exact (by simpa [decideCNF,first] using hit)
  | some answer =>
    have eq : answer = b := by simpa [decideCNF,first] using hit
    subst b
    exact tryHull_exact first

theorem decideCNF_retains {k cap : Nat} {f : CNF Nat} {b : Bool} (old : Closure.decideCNF k cap f = some b) :
    decideCNF k cap f = some b := by
  cases first : tryHull k cap f with
  | none => simpa [decideCNF,first] using old
  | some a =>
    have eq : a = b := Bool.eq_iff_iff.mpr ((tryHull_exact first).trans (Closure.decideCNF_exact old).symm)
    simp [decideCNF,first,eq]

end CanonicalResidual.ImplicationSyndrome.SharedFrame.LeafMessages.History.Scaffold.Periods.Counting.Nine.Projection.Closure.PairHull
