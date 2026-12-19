import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierLayerCutBinaryTrimRelPivotProjectedMixedRegionCoreNative

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected.UnitGround

open SignedSharing (Form Triple Source)
open Cslib.Logic.PL
open PinSummary.ExteriorScope

abbrev Facts := Cslib.Logic.PL.Clause Nat

def learn (board : CNF Nat) : Facts :=
  let oracle := GuardImplicationTable.build board
  (GuardImplicationTable.vertices board).filter fun l =>
    BinaryFrameMonomials.SharedProjection.clauseCheck oracle [l]

theorem learn_exact {board : CNF Nat} (narrow : ∀ r ∈ board,r.length ≤ 2) (l : Literal Nat) :
    l ∈ learn board ↔ l.1 ∈ board.vars ∧ ∀ a : Nat → Bool,board.eval a = true → a l.1 = l.2 := by
  simp only [learn,List.mem_filter,GuardImplicationTable.vertices_mem]
  have spec := BinaryFrameMonomials.SharedProjection.clauseCheck_exact narrow [l] (by change 1 ≤ 2; decide)
  have one (a : Nat → Bool) : Cslib.Logic.PL.Clause.eval a [l] = true ↔ a l.1 = l.2 := by
    simp [Cslib.Logic.PL.Clause.eval_cons,Cslib.Logic.PL.Clause.eval_nil,Literal.eval]
  exact and_congr_right (fun _ => spec.trans (forall_congr' fun a => forall_congr' fun _ => one a))

def units (known : Facts) : CNF Nat := known.map fun l => [l]

def Agrees (known : Facts) (a : Nat → Bool) : Prop := ∀ l ∈ known,a l.1 = l.2

theorem units_exact (known : Facts) (a : Nat → Bool) :
    (units known).eval a = true ↔ Agrees known a := by
  simp only [units,Agrees,CNF.eval_eq_true_iff,List.forall_mem_map]
  exact forall_congr' fun l => forall_congr' fun _ => by
    simp [Cslib.Logic.PL.Clause.eval_cons,Cslib.Logic.PL.Clause.eval_nil,Literal.eval]

def reduceClause (known : Facts) (r : Facts) : CNF Nat :=
  if r.any known.contains then []
  else [r.filter fun l => !known.contains l.negate]

private theorem opposite_literal (known : Facts) {a : Nat → Bool} (fixed : Agrees known a)
    {l : Literal Nat} (opposite : l.negate ∈ known) : l.eval a = false := by
  have bit := fixed _ opposite
  rcases l with ⟨v,b⟩
  cases b <;> simp [Std.Sat.Literal.negate,Literal.eval] at bit ⊢ <;> simp [bit]

theorem reduceClause_exact {known : Facts} {a : Nat → Bool} (fixed : Agrees known a) (r : Facts) :
    (reduceClause known r).eval a = true ↔ r.eval a = true := by
  unfold reduceClause
  split
  · rename_i checked
    obtain ⟨l,used,recorded⟩ := List.any_eq_true.mp checked
    exact ⟨fun _ => (Cslib.Logic.PL.Clause.eval_eq_true_iff ..).mpr
      ⟨l,used,by simpa [Literal.eval] using fixed l (List.contains_iff_mem.mp recorded)⟩,fun _ => rfl⟩
  · simp only [CNF.eval_cons,CNF.eval_nil,Bool.and_true]
    rw [Cslib.Logic.PL.Clause.eval_eq_true_iff,Cslib.Logic.PL.Clause.eval_eq_true_iff]
    constructor
    · rintro ⟨l,shown,t⟩
      exact ⟨l,(List.mem_filter.mp shown).1,t⟩
    · rintro ⟨l,old,t⟩
      refine ⟨l,List.mem_filter.mpr ⟨old,?_⟩,t⟩
      cases yes : known.contains l.negate with
      | false => rfl
      | true =>
        have litTrue : l.eval a = true := by simp [Literal.eval,t]
        exact (Bool.noConfusion
          ((opposite_literal known fixed (List.contains_iff_mem.mp yes)).symm.trans litTrue))

theorem reduceClause_vars {known r c : Facts} (live : c ∈ reduceClause known r) :
    c.Sublist r := by
  unfold reduceClause at live
  split at live
  · exact (List.not_mem_nil live).elim
  · obtain rfl := List.mem_singleton.mp live
    exact List.filter_sublist

def touched (known : Facts) (t : Triple) : Bool :=
  (Pivot.rowNames t).any fun x => known.contains (x,true) || known.contains (x,false)

def groundRow (known : Facts) (t : Triple) : CNF Nat :=
  (Anchors.rowCNF t).flatMap (reduceClause known)

def harvest (known : Facts) (t : Triple) : CNF Nat :=
  if touched known t then groundRow known t else []

private theorem eval_flatMap {T : Type} (xs : List T) (emit : T → CNF Nat) (a : Nat → Bool) :
    CNF.eval a (xs.flatMap emit) = true ↔ ∀ x ∈ xs,(emit x).eval a = true := by
  simp only [CNF.eval_eq_true_iff]
  exact ⟨fun all x hx c hc => all c (List.mem_flatMap.mpr ⟨x,hx,hc⟩),fun each c inside => by
    obtain ⟨x,hx,hc⟩ := List.mem_flatMap.mp inside
    exact each x hx c hc⟩

theorem groundRow_exact {known : Facts} {a : Nat → Bool} (fixed : Agrees known a) (t : Triple) :
    (groundRow known t).eval a = true ↔ SignedSharing.rowHolds t a := by
  rw [groundRow,eval_flatMap,←Anchors.rowCNF_exact a t,CNF.eval_eq_true_iff]
  exact forall_congr' fun c => forall_congr' fun _ => reduceClause_exact fixed c

private theorem member_in_rowCNF {t : Triple} {c : Facts} (used : c ∈ Anchors.rowCNF t)
    {x : Nat} (inRow : x ∈ Pivot.rowNames t) : ∃ l ∈ c,l.1 = x := by
  simp only [Anchors.rowCNF,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl
  all_goals
    simp only [Pivot.rowNames,List.mem_cons,List.not_mem_nil,or_false] at inRow
    rcases inRow with rfl | rfl | rfl
    all_goals simp only [List.mem_cons,List.not_mem_nil,or_false]; first
      | exact ⟨_,Or.inl rfl,rfl⟩
      | exact ⟨_,Or.inr (Or.inl rfl),rfl⟩
      | exact ⟨_,Or.inr (Or.inr rfl),rfl⟩

theorem groundRow_width {known : Facts} {t : Triple} (touch : touched known t = true) :
    ∀ c ∈ groundRow known t,c.length ≤ 2 := by
  intro c present
  obtain ⟨r,source,kept⟩ := List.mem_flatMap.mp present
  obtain ⟨x,xIn,isKnown⟩ := List.any_eq_true.mp touch
  obtain ⟨l,onR,atX⟩ := member_in_rowCNF source xIn
  have fixed : (x,true) ∈ known ∨ (x,false) ∈ known := by
    simpa only [Bool.or_eq_true,List.contains_iff_mem] using isKnown
  have exactLength : r.length = 3 := by
    simp only [Anchors.rowCNF,List.mem_cons,List.not_mem_nil,or_false] at source
    rcases source with rfl | rfl <;> rfl
  unfold reduceClause at kept
  split at kept
  · exact (List.not_mem_nil kept).elim
  · rename_i noTrue
    obtain rfl := List.mem_singleton.mp kept
    have either : l ∈ known ∨ l.negate ∈ known := by
      rcases l with ⟨v,b⟩
      change v = x at atX
      subst v
      cases b <;> simpa [Std.Sat.Literal.negate,or_comm] using fixed
    have bad : l.negate ∈ known := either.resolve_left fun yes =>
      noTrue (List.any_eq_true.mpr ⟨l,onR,List.contains_iff_mem.mpr yes⟩)
    have shorter : (r.filter fun l => !known.contains l.negate).length < r.length :=
      List.length_filter_lt_length_iff_exists.mpr
      ⟨l,onR,by rw [List.contains_iff_mem.mpr bad]; decide⟩
    omega

def rewrite (known : Facts) (s : State) : State :=
  (units known ++ s.1.flatMap (reduceClause known) ++ s.2.flatMap (harvest known),
    s.2.filter fun t => !touched known t)

theorem rewrite_exact (known : Facts) (s : State) (a : Nat → Bool) :
    Model (rewrite known s) a ↔ Agrees known a ∧ Model s a := by
  change (CNF.eval a (units known ++ s.1.flatMap (reduceClause known) ++ s.2.flatMap (harvest known)) = true ∧
    Source (s.2.filter fun t => !touched known t) a) ↔ _
  rw [CNF.eval_append,CNF.eval_append,Bool.and_eq_true,Bool.and_eq_true,units_exact,eval_flatMap,eval_flatMap]
  constructor
  · rintro ⟨⟨⟨fixed,board⟩,compiled⟩,rest⟩
    refine ⟨fixed,(CNF.eval_eq_true_iff ..).mpr
      (fun c live => (reduceClause_exact fixed c).mp (board c live)),?_⟩
    intro r used
    cases h : touched known r with
    | false => exact rest r (List.mem_filter.mpr ⟨used,by simp [h]⟩)
    | true =>
      have got : (groundRow known r).eval a = true := by simpa [harvest,h] using compiled r used
      exact (groundRow_exact fixed r).mp got
  · rintro ⟨fixed,board,raw⟩
    have all := (CNF.eval_eq_true_iff ..).mp board
    refine ⟨⟨⟨fixed,fun c h => (reduceClause_exact fixed c).mpr (all c h)⟩,?_⟩,
      fun r h => raw r (List.mem_filter.mp h).1⟩
    intro r used
    cases h : touched known r with
    | false => simp [harvest,h,CNF.eval_nil]
    | true => simpa [harvest,h] using (groundRow_exact fixed r).mpr (raw r used)

theorem rewrite_width (known : Facts) {s : State} (width : Width s) : Width (rewrite known s) := by
  intro c hc
  rcases List.mem_append.mp hc with fromBoard | fromRaw
  · rcases List.mem_append.mp fromBoard with fact | earlier
    · obtain ⟨l,_,rfl⟩ := List.mem_map.mp fact
      change 1 ≤ 2
      decide
    · obtain ⟨r,old,rest⟩ := List.mem_flatMap.mp earlier
      exact (reduceClause_vars rest).length_le.trans (width r old)
  · obtain ⟨r,_,rest⟩ := List.mem_flatMap.mp fromRaw
    cases yes : touched known r with
    | false => simp [harvest,yes] at rest
    | true => exact groundRow_width yes c (by simpa [harvest,yes] using rest)

theorem rewrite_frame_implies (known : Facts) (s : State) (a : Nat → Bool)
    (now : (rewrite known s).1.eval a = true) : s.1.eval a = true := by
  change CNF.eval a (units known ++ s.1.flatMap (reduceClause known) ++ s.2.flatMap (harvest known)) = true at now
  rw [CNF.eval_append,CNF.eval_append,Bool.and_eq_true,Bool.and_eq_true,units_exact,eval_flatMap] at now
  exact (CNF.eval_eq_true_iff ..).mpr (fun c h => (reduceClause_exact now.1.1 c).mp (now.1.2 c h))

def normalize (s : State) : State := rewrite (learn s.1) s

theorem normalize_exact {s : State} (width : Width s) (a : Nat → Bool) :
    Model (normalize s) a ↔ Model s a := by
  rw [normalize,rewrite_exact]
  exact ⟨And.right,fun m => ⟨fun l used => (learn_exact width l).mp used |>.2 a m.1,m⟩⟩

theorem normalize_sat {s : State} (width : Width s) : Sat (normalize s) ↔ Sat s :=
  exists_congr (normalize_exact width)

theorem normalize_width {s : State} (width : Width s) : Width (normalize s) :=
  rewrite_width _ width

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected.UnitGround
