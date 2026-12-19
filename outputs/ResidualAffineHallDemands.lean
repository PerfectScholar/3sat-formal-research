import ResidualContextGroundPairSaturationNative
import ResidualSemanticSupportChoiceMatchingNative
import ResidualBinaryFrameSharedProjectionNative

/-! Read affine demands on the binary interface and use verified capacity classes. -/
namespace CanonicalResidual.AffineHallDemands

open Cslib.Logic.PL Cslib.Complexity PhaseJoin
open CanonicalResidual.ProjectionWidth
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch
open CanonicalResidual.SemanticSupport
open AffineClauseVolume (Satisfiable deny deny_exact)
open BinaryTorsoPath
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank (Mixed)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw.ContextGround.Fixed.Factor.Separator.Pair.Relaxation (binaryFrame binary_frame_keeps)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw.ContextGround.Fixed.Factor.Separator.Pair.Relaxation.Prune.Conditioned.Feedback.PairDenial
open PinSummary.ExteriorScope
open ChoicePair (Choice options offer)
open ChoiceMatching (Tag Lists Matchable)

set_option maxHeartbeats 1250000
attribute [local irreducible] GuardImplicationTable.build ChoiceMatching.decideMatch
  AffineRows.project

def classPair (table : CNF Nat) (colour : Choice) (a b : Tag) : Bool :=
  !((a.2 == colour && b.2 == colour) && (a.1.1 != b.1.1)) || !ChoicePath.compatible table a.1.2 b.1.2

def classSafe (table : CNF Nat) (ts : List Tag) (colour : Choice) : Bool :=
  ts.all fun a => ts.all (classPair table colour a)

def keepLabels (table : CNF Nat) (ts : List Tag) : List Choice :=
  (ts.map Prod.snd).dedup.filter (classSafe table ts)

def merged (c : Choice) : Choice := (2*c.1,c.2)
def singleton (c : Choice) : Choice := (2*c.1+1,c.2)

def relabel (keep : List Choice) (t : Tag) : Tag :=
  (t.1,if keep.contains t.2 then merged t.2 else singleton t.1)

def menus (table rows : CNF Nat) : Lists :=
  let ds := rows.zipIdx
  let ts := ChoiceMatching.tags table (options ds)
  let safe := keepLabels table ts
  ChoiceMatching.lists (ts.map (relabel safe)) ds

def refutesMenus (table rows : CNF Nat) : Bool := !ChoiceMatching.decideMatch (menus table rows)

theorem class_safe_iff (table : CNF Nat) (ts : List Tag) (colour : Choice) :
    classSafe table ts colour = true ↔
      ∀ a ∈ ts,∀ b ∈ ts,a.2 = colour → b.2 = colour → a.1.1 ≠ b.1.1 →
        ChoicePath.compatible table a.1.2 b.1.2 = false := by
  simp only [classSafe,classPair,List.all_eq_true,Bool.or_eq_true_iff,Bool.not_eq_true']
  constructor
  · intro safe a ha b hb ca cb apart
    have yes : ((a.2 == colour && b.2 == colour) && (a.1.1 != b.1.1)) = true := by
      simp [ca,cb,apart]
    exact (safe a ha b hb).resolve_left (fun no => Bool.false_ne_true (no.symm.trans yes))
  · intro fits a ha b hb
    cases active : (a.2 == colour && b.2 == colour) && (a.1.1 != b.1.1)
    · exact .inl rfl
    · obtain ⟨⟨ca,cb⟩,apart⟩ := by simpa using active
      exact .inr (fits a ha b hb ca cb apart)

private theorem merged_injective : Function.Injective merged := by
  intro a b eq
  have idx := congrArg Prod.fst eq
  change 2*a.1 = 2*b.1 at idx
  have lit := congrArg Prod.snd eq
  exact Prod.ext (by omega) lit

private theorem singleton_injective : Function.Injective singleton := by
  intro a b eq
  have idx := congrArg Prod.fst eq
  change 2*a.1+1 = 2*b.1+1 at idx
  have lit := congrArg Prod.snd eq
  exact Prod.ext (by omega) lit

private theorem labels_separate (x y : Choice) : merged x ≠ singleton y := by
  intro eq
  have idx := congrArg Prod.fst eq
  change 2*x.1 = 2*y.1+1 at idx
  omega

theorem collision_sound (table : CNF Nat) (ts : List Tag) {a b : Tag} (ha : a ∈ ts) (hb : b ∈ ts)
    (apart : a.1.1 ≠ b.1.1)
    (same : (relabel (keepLabels table ts) a).2 = (relabel (keepLabels table ts) b).2) :
    ChoicePath.compatible table a.1.2 b.1.2 = false := by
  let keep := keepLabels table ts
  change (relabel keep a).2 = (relabel keep b).2 at same
  by_cases x : keep.contains a.2 = true <;> by_cases y : keep.contains b.2 = true
  · have eq := merged_injective (by simpa only [relabel,ite_eq_left x,ite_eq_left y] using same)
    have ok : classSafe table ts a.2 = true := (List.mem_filter.mp (List.contains_iff_mem.mp x)).2
    exact (class_safe_iff table ts a.2).mp ok a ha b hb rfl eq.symm apart
  · exact (labels_separate a.2 b.1 (by simpa only [relabel,ite_eq_left x,ite_eq_right y] using same)).elim
  · exact (labels_separate b.2 a.1 (by simpa only [relabel,ite_eq_right x,ite_eq_left y] using same.symm)).elim
  · have eq := singleton_injective (by simpa only [relabel,ite_eq_right x,ite_eq_right y] using same)
    exact (apart (congrArg Prod.fst eq)).elim

private theorem compatible_model {table : CNF Nat} {a : Nat → Bool} (valid : table.eval a = true)
    {l m : Literal Nat} (onL : a l.1 = l.2) (onM : a m.1 = m.2) :
    ChoicePath.compatible table l m = true := by
  unfold ChoicePath.compatible
  rw [Bool.not_eq_true']
  apply Bool.eq_false_iff.mpr
  intro blocks
  obtain ⟨q,known,all⟩ := List.any_eq_true.mp blocks
  have no := (BinaryAffine.pins_miss q a).mp (by
    intro k hk
    obtain ⟨v,used,rfl⟩ := List.mem_map.mp hk
    have pin := List.contains_iff_mem.mp (List.all_eq_true.mp all v used)
    rcases List.mem_pair.mp pin with eq | eq
    · simpa only [eq] using onL
    · simpa only [eq] using onM)
  exact Bool.false_ne_true (no.symm.trans ((CNF.eval_eq_true_iff ..).mp valid q known))

theorem model_gives_matching (table rows : CNF Nat) (a : Nat → Bool)
    (base : table.eval a = true) (needed : rows.eval a = true) : Matchable (menus table rows) := by
  let ds := rows.zipIdx
  let ss := options ds
  let ts := ChoiceMatching.tags table ss
  let good := keepLabels table ts
  let coloured := ts.map (relabel good)
  have size : (menus table rows).length = rows.length := by simp [menus,ChoiceMatching.lists]
  have chooses (i : Fin rows.length) : ∃ l ∈ rows[i.val],a l.1 = l.2 :=
    (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp needed _ (List.getElem_mem i.isLt))
  classical
  let lit (i : Fin rows.length) := Classical.choose (chooses i)
  have yes (i : Fin rows.length) : lit i ∈ rows[i.val] ∧ a (lit i).1 = (lit i).2 := Classical.choose_spec (chooses i)
  let tag (i : Fin rows.length) : Tag := ((i.val,lit i),ChoiceMatching.label table ss (i.val,lit i))
  have listed (i : Fin rows.length) : tag i ∈ ts :=
    List.mem_map_of_mem (ChoicePair.offer_mem (ChoiceMatching.at_zip rows i) (yes i).1)
  let selected (i : Fin (menus table rows).length) : Choice := (relabel good (tag (Fin.cast size i))).2
  refine ⟨selected,?_,?_⟩
  · intro i j equal
    by_contra different
    let l := Fin.cast size i
    let r := Fin.cast size j
    have apart : (tag l).1.1 ≠ (tag r).1.1 := fun h => different (Fin.ext h)
    have off := collision_sound table ts (listed l) (listed r) apart equal
    exact Bool.false_ne_true (off.symm.trans (compatible_model base (yes l).2 (yes r).2))
  · intro i
    let j := Fin.cast size i
    have row : (menus table rows)[i.val] = ChoiceMatching.rowColors coloured (rows[j.val],j.val) := by
      simp [menus,ChoiceMatching.lists,coloured,ts,ss,ds,good,j,List.getElem_zipIdx]
      rfl
    rw [row]
    exact List.mem_map.mpr ⟨relabel good (tag j),
      List.mem_filter.mpr ⟨List.mem_map_of_mem (listed j),by simp [relabel,tag]⟩,rfl⟩

theorem refutesMenus_sound (table rows : CNF Nat) (bad : refutesMenus table rows = true) :
    ¬ ∃ a, table.eval a = true ∧ rows.eval a = true := by
  rintro ⟨a,model,demand⟩
  have yes := (ChoiceMatching.decideMatch_exact _).mpr (model_gives_matching table rows a model demand)
  simp [refutesMenus,yes] at bad

abbrev Cache := XORSAT.System × (CNF Nat × CNF Nat)

def negative (f : CNF Nat) : Bool := f.all fun r => r.all fun l => !l.2

def consequenceTable (f : CNF Nat) : CNF Nat :=
  if negative f then f else
    let o := GuardImplicationTable.build f
    (BinaryCoreSummary.catalog f.distinctVars).filter (BinaryFrameMonomials.SharedProjection.clauseCheck o)

def prepare (s : Mixed) : Cache :=
  let frame := binaryFrame s
  (s.1,frame,consequenceTable frame)

def projected (p : Cache) (r : Clause Nat) : XORSAT.System :=
  let rows := p.1 ++ deny r
  AffineRows.project rows (AffineAbsorption.hidden ((rows,p.2.1),[]))

def positiveDemand (e : AffineEquation Nat) : Clause Nat := e.vars.map fun v => (v,true)

def demands (es : XORSAT.System) : CNF Nat := (es.filter AffineEquation.rhs).map positiveDemand

def refutes (p : Cache) (r : Clause Nat) : Bool :=
  refutesMenus p.2.2 (demands (projected p r))

private theorem sum_zero (ns : List Nat) : (ns.map fun _ => false).sum = false := by
  induction ns with
  | nil => rfl
  | cons n ns ih => simp only [List.map_cons,List.sum_cons,ih]; rfl

theorem demand_sound (es : XORSAT.System) {a : Nat → Bool} (valid : es.Holds a) :
    (demands es).eval a = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro c hc
  obtain ⟨e,odd,rfl⟩ := List.mem_map.mp hc
  obtain ⟨inBoard,sign⟩ := List.mem_filter.mp odd
  have parity := valid e inBoard
  change (e.vars.map a).sum = e.rhs at parity
  apply Bool.eq_true_of_not_eq_false
  intro absent
  have zero (v : Nat) (inRow : v ∈ e.vars) : a v = false := by
    apply Bool.eq_false_iff.mpr
    intro yes
    exact Bool.false_ne_true (absent.symm.trans ((Clause.eval_eq_true_iff ..).mpr
      ⟨(v,true),List.mem_map_of_mem inRow,yes⟩))
  rw [List.map_congr_left zero,sum_zero,sign] at parity
  contradiction

theorem table_sound {f : CNF Nat} (thin : ∀ c ∈ f,c.length ≤ 2) {a : Nat → Bool}
    (model : f.eval a = true) : (consequenceTable f).eval a = true := by
  unfold consequenceTable
  split
  · exact model
  apply (CNF.eval_eq_true_iff ..).mpr
  intro c used
  obtain ⟨inside,check⟩ := List.mem_filter.mp used
  exact (BinaryFrameMonomials.SharedProjection.clauseCheck_exact thin c
    ((BinaryCoreSummary.catalog_spec _ _).mp inside).1).mp check a model

theorem refutes_sound (s : Mixed) {r : Clause Nat} (bad : refutes (prepare s) r = true)
    {a : Nat → Bool} (board : s.1.Holds a) (frame : (binaryFrame s).eval a = true) : r.eval a = true := by
  apply Bool.eq_true_of_not_eq_false
  intro off
  have rows : (s.1 ++ deny r).Holds a :=
    (AffineRelativeBasis.holds_append ..).mpr ⟨board,(deny_exact r a).mpr off⟩
  have inProjection : (projected (prepare s) r).Holds a :=
    (AffineRows.project_exact _ _ a).mpr ⟨a,fun _ _ => rfl,rows⟩
  exact refutesMenus_sound _ _ bad ⟨a,
    table_sound (fun _ h => of_decide_eq_true (List.mem_filter.mp h).2) frame,demand_sound _ inProjection⟩

def drop (p : Cache) (r : Clause Nat) : Bool := Decidable.decide (r.length = 3) && refutes p r

def pruneWith (p : Cache) (s : Mixed) : Mixed := (s.1,s.2.filter fun r => !drop p r)

theorem frame_stays (p : Cache) (s : Mixed) : binaryFrame (pruneWith p s) = binaryFrame s := by
  change (s.2.filter _).filter AffineBinaryAbsorption.binary = s.2.filter AffineBinaryAbsorption.binary
  rw [List.filter_filter]
  apply List.filter_congr
  intro r _
  cases short : AffineBinaryAbsorption.binary r
  · simp
  · have width : r.length ≤ 2 := of_decide_eq_true short
    have other : r.length ≠ 3 := by omega
    simp [drop,other]

theorem prune_exact (s : Mixed) (a : Nat → Bool) :
    ((pruneWith (prepare s) s).1.Holds a ∧ (pruneWith (prepare s) s).2.eval a = true) ↔
      (s.1.Holds a ∧ s.2.eval a = true) := by
  constructor
  · intro reduced
    have frame := binary_frame_keeps (s := pruneWith (prepare s) s) (a := a) reduced
    rw [frame_stays] at frame
    refine ⟨reduced.1,(CNF.eval_eq_true_iff ..).mpr ?_⟩
    intro r used
    cases removed : drop (prepare s) r
    · exact (CNF.eval_eq_true_iff ..).mp reduced.2 r (List.mem_filter.mpr ⟨used,by simp [removed]⟩)
    · exact refutes_sound s (Bool.and_eq_true_iff.mp removed).2 reduced.1 frame
  · intro model
    exact ⟨model.1,(CNF.eval_eq_true_iff ..).mpr fun r used =>
      (CNF.eval_eq_true_iff ..).mp model.2 r (List.mem_filter.mp used).1⟩

def attempt (rank cap held width : Nat) (s : Mixed) : Option Bool :=
  let p := prepare s
  if refutes p [] then some false else FixedPoint.attempt rank cap held width (pruneWith p s)

theorem attempt_exact {rank cap held width : Nat} {s : Mixed} {b : Bool}
    (hit : attempt rank cap held width s = some b) : b = true ↔ Satisfiable s := by
  simp only [attempt] at hit
  split at hit
  · rename_i bad
    obtain rfl := Option.some.inj hit
    exact iff_of_false Bool.false_ne_true (by
      rintro ⟨a,board,ordinary⟩
      exact Bool.false_ne_true (refutes_sound s (r := []) bad board (binary_frame_keeps ⟨board,ordinary⟩)))
  · exact (FixedPoint.attempt_exact hit).trans (exists_congr (prune_exact s))

def solveCNF (rank cap held width : Nat) (f : CNF Nat) : Option Bool :=
  (attempt rank cap held width (Raw.decode f)).orElse fun _ => FixedPoint.solveCNF rank cap held width f

theorem solve_cnf_exact {rank cap held width : Nat} {f : CNF Nat} {b : Bool}
    (hit : solveCNF rank cap held width f = some b) : b = true ↔ f.Satisfiable := by
  rw [solveCNF] at hit
  cases direct : attempt rank cap held width (Raw.decode f) with
  | none =>
    rw [direct,Option.orElse_none] at hit
    exact FixedPoint.solve_cnf_exact hit
  | some d =>
    rw [direct,Option.orElse_some,Option.some.injEq] at hit
    subst d
    exact (attempt_exact direct).trans (Raw.decode_sat f)

theorem solve_cnf_retains {rank cap held width : Nat} {f : CNF Nat} {b : Bool}
    (prior : FixedPoint.solveCNF rank cap held width f = some b) :
    solveCNF rank cap held width f = some b := by
  rw [solveCNF]
  cases direct : attempt rank cap held width (Raw.decode f) with
  | none => exact prior
  | some a =>
    have agrees : a = true ↔ b = true :=
      ((attempt_exact direct).trans (Raw.decode_sat f)).trans (FixedPoint.solve_cnf_exact prior).symm
    exact congrArg some (Bool.eq_iff_iff.mpr agrees)

end CanonicalResidual.AffineHallDemands
