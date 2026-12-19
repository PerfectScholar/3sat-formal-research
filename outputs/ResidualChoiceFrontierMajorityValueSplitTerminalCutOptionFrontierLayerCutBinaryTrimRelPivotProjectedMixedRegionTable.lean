import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierLayerCutBinaryTrimRelPivotProjectedRegionPeelNative
import ResidualScopeGuardPrivateNative
import ResidualBinaryFrameSharedProjectionNative

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected.MixedRegion

open SignedSharing (Form Triple Source)
open Cslib.Logic.PL
open Ports (Names)
open PinSummary.ExteriorScope
open CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.Separator (casesAt casesAt_exact)

abbrev Packet := State × (Names × Names)

def interface (board : CNF Nat) (names : Names) : Names :=
  names.filter board.distinctVars.contains

private theorem interface_exact (board : CNF Nat) (names : Names) (x : Nat) :
    x ∈ interface board names ↔ x ∈ names ∧ x ∈ board.vars := by
  simp only [interface,List.mem_filter,List.contains_iff_mem,CNF.mem_distinctVars]

def binaryProject (board : CNF Nat) (names : Names) : CNF Nat :=
  let oracle := GuardImplicationTable.build board
  (BinaryCoreSummary.catalog (interface board names)).filter
    (BinaryFrameMonomials.SharedProjection.clauseCheck oracle)

theorem binaryProject_as_summary {board : CNF Nat} (width : ∀ c ∈ board,c.length ≤ 2)
    (names : Names) :
    binaryProject board names = PinSummary.ExteriorScope.GuardPrivate.summary board (interface board names) := by
  apply List.filter_congr
  intro c offered
  have short := ((BinaryCoreSummary.catalog_spec _ _).mp offered).1
  exact Bool.eq_iff_iff.mpr ((BinaryFrameMonomials.SharedProjection.clauseCheck_exact width c short).trans
    (PinSummary.ExteriorScope.GuardPrivate.rejects_exact width c).symm)

theorem binaryProject_scope {board : CNF Nat} {names : Names} :
    (binaryProject board names).vars ⊆ names := by
  intro x used
  obtain ⟨c,hc,b,lit⟩ := CNF.mem_vars.mp used
  have offered := (List.mem_filter.mp hc).1
  have part := ((BinaryCoreSummary.catalog_spec _ _).mp offered).2 (x,b) lit
  exact ((interface_exact ..).mp part).1

theorem binaryProject_exact {board : CNF Nat} (width : ∀ c ∈ board,c.length ≤ 2)
    (names : Names) (a : Nat → Bool) :
    (binaryProject board names).eval a = true ↔ ∃ b,board.eval b = true ∧ GuardedCoreProjection.Agree names b a := by
  rw [binaryProject_as_summary width,PinSummary.ExteriorScope.GuardPrivate.summary_exact width
    (fun _ live => ((interface_exact ..).mp live).2)]
  constructor
  · rintro ⟨b,good,agrees⟩
    let next (x : Nat) := if x ∈ board.vars then b x else a x
    refine ⟨next,(CNF.eval_congr (fun x hx => show next x = b x from ite_eq_left hx)).trans good,?_⟩
    intro x member
    by_cases occurs : x ∈ board.vars
    · exact (ite_eq_left occurs).trans (agrees x ((interface_exact ..).mpr ⟨member,occurs⟩))
    · exact ite_eq_right occurs
  · rintro ⟨b,good,agree⟩
    exact ⟨b,good,fun x hx => agree x ((interface_exact ..).mp hx).1⟩

def alphabet (p : Packet) : Names := p.2.1 ++ p.2.2

def prepare (p : Packet) : Packet := ((binaryProject p.1.1 (alphabet p),p.1.2),p.2)

def assignment (names : Names) (bits : List Bool) : Nat → Bool :=
  UniformAutarky.read (names.zip bits)

def trial (p : Packet) (w v : List Bool) : Bool :=
  let names := alphabet p
  let a := assignment names (w++v)
  (names.map a == w++v) && p.1.1.eval a && p.1.2.all (fun r => Ports.rowEval r a)

def reads (limit : Nat) (p : Packet) (w : List Bool) : Bool :=
  (casesAt limit p.2.2).any (trial p w)

def table (limit : Nat) (p : Packet) : CNF Nat :=
  ((casesAt 2 p.2.1).filter (fun w => !reads limit p w)).map (Separator.Binary.ban p.2.1)

def summary (limit : Nat) (p : Packet) : CNF Nat := table limit (prepare p)

theorem table_count {p : Packet} (fit : p.2.1.length ≤ 2) (limit : Nat) :
    (table limit p).length ≤ 2^p.2.1.length := by
  rw [table,List.length_map,←Separator.assignments_count fit]
  exact List.length_filter_le ..

theorem tests_bound {p : Packet} {limit : Nat}
    (fits : p.2.1.length ≤ 2) (small : p.2.2.length ≤ limit) :
    (casesAt 2 p.2.1).length * (casesAt limit p.2.2).length ≤ 4 * 2^limit := by
  rw [Separator.assignments_count fits,Separator.assignments_count small]
  exact Nat.mul_le_mul
    (Nat.pow_le_pow_right (by decide) fits) (Nat.pow_le_pow_right (by decide) small)

private theorem zip_name {xs : Names} {bs : List Bool} {p : Nat × Bool} (used : p ∈ xs.zip bs) :
    p.1 ∈ xs := by
  induction xs generalizing bs with
  | nil => cases used
  | cons x xs ih =>
    cases bs with
    | nil => cases used
    | cons v vs =>
      change p ∈ (x,v) :: xs.zip vs at used
      rcases List.mem_cons.mp used with rfl | rest
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih rest)

theorem table_rows {limit : Nat} {p : Packet} {c : Cslib.Logic.PL.Clause Nat}
    (listed : c ∈ table limit p) :
    c.length ≤ p.2.1.length ∧ ∀ l ∈ c,l.1 ∈ p.2.1 := by
  obtain ⟨w,_,rfl⟩ := List.mem_map.mp listed
  refine ⟨Separator.Binary.ban_width ..,?_⟩
  intro lit used
  obtain ⟨item,seen,rfl⟩ := List.mem_map.mp used
  exact zip_name (p := item) seen

private theorem pattern_exists {n : Nat} {names : Names} (fit : names.length ≤ n) (a : Nat → Bool) :
    names.map a ∈ casesAt n names := by
  rw [casesAt_exact fit,words_exact,List.length_map]

private theorem pattern_full {n : Nat} {names : Names} {w : List Bool} (fit : names.length ≤ n)
    (used : w ∈ casesAt n names) : w.length = names.length := by
  rwa [casesAt_exact fit,words_exact] at used

theorem raw_reads_exact {limit : Nat} {p : Packet} (width : Width p.1)
    (small : p.2.2.length ≤ limit)
    (covers : Pivot.names p.1.2 ⊆ alphabet p) (a : Nat → Bool) :
    reads limit (prepare p) (p.2.1.map a) = true ↔ ∃ b,Model p.1 b ∧ GuardedCoreProjection.Agree p.2.1 b a := by
  constructor
  · intro accepted
    obtain ⟨v,_,yes⟩ := List.any_eq_true.mp accepted
    let w := p.2.1.map a
    let localA := assignment (alphabet p) (w++v)
    change (((alphabet p).map localA == w++v) && (binaryProject p.1.1 (alphabet p)).eval localA) &&
      p.1.2.all (fun r => Ports.rowEval r localA) = true at yes
    obtain ⟨⟨consistent,frame⟩,rows⟩ := (Bool.and_eq_true_iff.mp yes).imp_left Bool.and_eq_true_iff.mp
    obtain ⟨b,original,agree⟩ := (binaryProject_exact width _ _).mp frame
    have word := beq_iff_eq.mp consistent
    have phase : p.2.1.map localA = p.2.1.map a :=
      List.append_inj_left (by simpa only [alphabet,List.map_append] using word) (by simp)
    have atPorts := List.map_inj_left.mp phase
    refine ⟨b,⟨original,?_⟩,fun x used =>
      (agree x (List.mem_append_left _ used)).trans (atPorts x used)⟩
    intro r used
    have yesRow := (Ports.rowEval_exact r localA).mp (List.all_eq_true.mp rows r used)
    exact (Ports.row_congr (fun x hx => agree x (covers
      (List.mem_flatMap.mpr ⟨r,used,hx⟩)))).mpr yesRow
  · rintro ⟨b,⟨frame,rows⟩,same⟩
    let v := p.2.2.map b
    let w := p.2.1.map a
    have agree : p.2.1.map b = w := List.map_inj_left.mpr same
    have join : w++v = (alphabet p).map b := by simp only [alphabet,List.map_append,agree,v]
    let localA := assignment (alphabet p) (w++v)
    have equal (x : Nat) (listed : x ∈ alphabet p) : localA x = b x := by
      change UniformAutarky.read ((alphabet p).zip (w++v)) x = b x
      rw [join]
      exact Ports.BoundedFree.read_zip _ _ listed
    have legal : (alphabet p).map localA == w++v := by
      rw [join,List.map_inj_left.mpr equal]
      exact beq_self_eq_true _
    have pre := (binaryProject_exact width (alphabet p) b).mpr ⟨b,frame,fun _ _ => rfl⟩
    have live : (binaryProject p.1.1 (alphabet p)).eval localA = true :=
      (CNF.eval_congr (fun x hx => equal x (binaryProject_scope hx))).trans pre
    refine List.any_eq_true.mpr ⟨v,pattern_exists small b,?_⟩
    change (((alphabet p).map localA == w++v) && (binaryProject p.1.1 (alphabet p)).eval localA) &&
      p.1.2.all (fun r => Ports.rowEval r localA) = true
    refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨legal,live⟩,List.all_eq_true.mpr ?_⟩
    intro r used
    apply (Ports.rowEval_exact ..).mpr
    exact (Ports.row_congr (fun x hx => equal x (covers (List.mem_flatMap.mpr ⟨r,used,hx⟩)))).mpr
      (rows r used)

theorem summary_exact {limit : Nat} {p : Packet} (width : Width p.1) (narrow : p.2.1.length ≤ 2)
    (small : p.2.2.length ≤ limit) (covers : Pivot.names p.1.2 ⊆ alphabet p) (a : Nat → Bool) :
    (summary limit p).eval a = true ↔ ∃ b,Model p.1 b ∧ GuardedCoreProjection.Agree p.2.1 b a := by
  rw [← raw_reads_exact width small covers a]
  simp only [summary,table,CNF.eval_eq_true_iff,List.forall_mem_map,List.mem_filter]
  change (∀ w, w ∈ casesAt 2 p.2.1 ∧ !reads limit (prepare p) w = true →
    (Separator.Binary.ban p.2.1 w).eval a = true) ↔ _
  constructor
  · intro good
    cases h : reads limit (prepare p) (p.2.1.map a)
    · have hit := good _ ⟨pattern_exists narrow a,by simp [h]⟩
      have bad := (Separator.Binary.ban_false a (ns := p.2.1) (List.length_map _)).mpr rfl
      exact (Bool.noConfusion (bad.symm.trans hit))
    · rfl
  · rintro localW w ⟨used,banned⟩
    apply Bool.eq_true_of_not_eq_false
    intro deny
    have word := (Separator.Binary.ban_false a (pattern_full narrow used)).mp deny
    rw [word,localW] at banned
    contradiction

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected.MixedRegion
