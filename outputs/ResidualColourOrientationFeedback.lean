import ResidualColourDiamondReductionNative
import ResidualColourSquareParityPaddingNative
import ResidualAffineSharedEliminationSparse

/-! Read endpoint colour relations from a common board of edge orientations. -/
namespace CanonicalResidual.ColourApexFold.OrientationFeedback

open Cslib.Logic.PL Cslib.Complexity PhaseJoin
open AffineClauseVolume (Satisfiable)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank (Mixed)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation
open PairQuotient (ScopedEdges Feasible Within candidates normalize identify addEdge potential fuel)

set_option maxHeartbeats 1300000

abbrev Path := Edge × Nat
abbrev Offer := Path × Bool

def pathRow (bound : Nat) (path : Path) (same : Bool) : AffineEquation Nat :=
  let ((u,v),w) := path
  ⟨[SquareParity.label bound u w,SquareParity.label bound w v],
    same ^^ (decide (w < u) ^^ decide (v < w))⟩

theorem two_edge_same {a b c : Fin 3} (ab : a ≠ b) (bc : b ≠ c) :
    (SquareParity.backwards a b ^^ SquareParity.backwards b c) = decide (a = c) := by
  revert ab bc
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

private theorem reorder_bits (a b c d : Bool) :
    ((a ^^ c) ^^ (b ^^ d)) = ((a ^^ b) ^^ (c ^^ d)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

private theorem xor_cancel_right (a b c : Bool) : (a = (b ^^ c)) ↔ (a ^^ c) = b := by
  cases a <;> cases b <;> cases c <;> decide

theorem path_row_iff {g : Graph} {paint : Nat → Fin 3} (proper : Proper g paint)
    {u v w : Nat} (hu : u ∈ g.1) (hv : v ∈ g.1) (hw : w ∈ g.1)
    (first : adjacent g u w = true) (last : adjacent g w v = true) (same : Bool) :
    (pathRow (ApexLift.bound g) ((u,v),w) same).Holds (SquareParity.assignment (ApexLift.bound g) paint) ↔
      decide (paint u = paint v) = same := by
  have uw := proper u hu w hw first
  have wv := proper w hw v hv last
  let left := SquareParity.assignment (ApexLift.bound g) paint (SquareParity.label (ApexLift.bound g) u w)
  let right := SquareParity.assignment (ApexLift.bound g) paint (SquareParity.label (ApexLift.bound g) w v)
  let leftRev : Bool := decide (w < u)
  let rightRev : Bool := decide (v < w)
  have answer := two_edge_same uw wv
  rw [SquareParity.directed (ApexLift.below_bound hu) (ApexLift.below_bound hw) uw,
    SquareParity.directed (ApexLift.below_bound hw) (ApexLift.below_bound hv) wv] at answer
  change ((left ^^ leftRev) ^^ (right ^^ rightRev)) = decide (paint u = paint v) at answer
  rw [reorder_bits left right leftRev rightRev] at answer
  change (([left,right] : List Bool).sum = (same ^^ (leftRev ^^ rightRev))) ↔ _
  simp only [List.sum_cons,List.sum_nil,add_zero,Bool.add_eq_xor]
  rw [xor_cancel_right,answer]

abbrev Triangle := Nat × Nat × Nat

def triangles (g : Graph) : List Triangle :=
  g.1.flatMap fun a => (SquareParity.ahead g a a).flatMap fun b =>
    ((SquareParity.ahead g b b).filter (adjacent g a)).map fun c => (a,b,c)

private theorem triangle_facts {g : Graph} {a b c : Nat} (listed : (a,b,c) ∈ triangles g) :
    a ∈ g.1 ∧ b ∈ g.1 ∧ c ∈ g.1 ∧
    adjacent g a b = true ∧ adjacent g b c = true ∧ adjacent g a c = true := by
  obtain ⟨u,hu,rest⟩ := List.mem_flatMap.mp listed
  obtain ⟨v,hv,rest⟩ := List.mem_flatMap.mp rest
  obtain ⟨w,hw,eq⟩ := List.mem_map.mp rest
  simp only [Prod.mk.injEq] at eq
  obtain ⟨rfl,rfl,rfl⟩ := eq
  have ab := mem_shadows.mp (List.mem_filter.mp hv).1
  have both := List.mem_filter.mp hw
  have bc := mem_shadows.mp (List.mem_filter.mp both.1).1
  exact ⟨hu,ab.1,bc.1,ab.2,bc.2,both.2⟩

def triangleRows (bound : Nat) (t : Triangle) : XORSAT.System :=
  let (a,b,c) := t
  [pathRow bound ((a,c),b) false,pathRow bound ((a,b),c) false]

def board (g : Graph) : XORSAT.System :=
  SquareParity.system g ++ (triangles g).flatMap (triangleRows (ApexLift.bound g))

theorem board_holds {g : Graph} {paint : Nat → Fin 3} (proper : Proper g paint) :
    (board g).Holds (SquareParity.assignment (ApexLift.bound g) paint) := by
  intro row member
  rcases List.mem_append.mp member with old | fresh
  · obtain ⟨⟨a,b,c,d⟩,used,rfl⟩ := List.mem_map.mp old
    obtain ⟨ha,hb,hc,hd,ab,bc,cd,da⟩ := SquareParity.square_facts used
    exact SquareParity.row_holds proper ha hb hc hd ab bc cd da
  · obtain ⟨⟨a,b,c⟩,used,shape⟩ := List.mem_flatMap.mp fresh
    obtain ⟨ha,hb,hc,ab,bc,ac⟩ := triangle_facts used
    simp only [triangleRows,List.mem_cons,List.not_mem_nil,or_false] at shape
    rcases shape with rfl | rfl
    · exact (path_row_iff proper ha hc hb ab bc false).mpr
        (decide_eq_false_iff_not.mpr (proper a ha c hc ac))
    · exact (path_row_iff proper ha hb hc ac ((adjacent_symm g c b).trans bc) false).mpr
        (decide_eq_false_iff_not.mpr (proper a ha b hb ab))

def middle (g : Graph) (e : Edge) : Option Nat :=
  (shadows g e.1).find? (adjacent g e.2)

def paths (g : Graph) : List Path :=
  (candidates g).filterMap fun e => (middle g e).map (e,·)

def offers (g : Graph) : List Offer := (paths g).flatMap fun p => [(p,true),(p,false)]

theorem offer_facts {g : Graph} {o : Offer} (used : o ∈ offers g) :
    o.1.1 ∈ candidates g ∧ o.1.2 ∈ g.1 ∧
      adjacent g o.1.1.1 o.1.2 = true ∧ adjacent g o.1.2 o.1.1.2 = true := by
  obtain ⟨p,hp,pairs⟩ := List.mem_flatMap.mp used
  simp only [List.mem_cons,List.not_mem_nil,or_false] at pairs
  have unpack : p.1 ∈ candidates g ∧ p.2 ∈ g.1 ∧
      adjacent g p.1.1 p.2 = true ∧ adjacent g p.2 p.1.2 = true := by
    obtain ⟨e,ce,hit⟩ := List.mem_filterMap.mp hp
    cases found : middle g e with
    | none => simp [found] at hit
    | some w =>
      have eq : (e,w) = p := by simpa [found] using hit
      subst p
      obtain ⟨inGraph,first⟩ := mem_shadows.mp (List.mem_of_find?_eq_some found)
      have last := List.find?_some (p := adjacent g e.2) found
      exact ⟨ce,inGraph,first,(adjacent_symm g _ _).trans last⟩
  rcases pairs with rfl | rfl <;> exact unpack

def batch (g : Graph) : AffineSharedElimination.Batch :=
  (board g,(offers g).map fun o => pathRow (ApexLift.bound g) o.1 o.2)

def survey (g : Graph) : Bool × List Bool := AffineSharedElimination.run (batch g)

def select (g : Graph) (replies : List Bool) : Option Offer :=
  (((offers g).zip replies).find? Prod.snd).map Prod.fst

theorem survey_live {g : Graph} (h : Colourable g 3) : (survey g).1 = true := by
  obtain ⟨paint,proper⟩ := h
  exact (AffineSharedElimination.run_live (batch g)).mpr ⟨_,board_holds proper⟩

theorem selected_sound {g : Graph} {o : Offer} (learned : select g (survey g).2 = some o) :
    o ∈ offers g ∧ ∀ paint : Nat → Fin 3,Proper g paint →
      decide (paint o.1.1.1 = paint o.1.1.2) = o.2 := by
  unfold select at learned
  cases first : ((offers g).zip (survey g).2).find? Prod.snd with
  | none => simp [first] at learned
  | some p =>
    have eq : p.1 = o := by simpa [first] using learned
    have bit : p.2 = true := List.find?_some (p := Prod.snd) first
    have samePair : p = (o,true) := Prod.ext eq bit
    have found : (o,true) ∈ (offers g).zip (survey g).2 :=
      samePair ▸ List.mem_of_find?_eq_some first
    obtain ⟨i,bound,atPair⟩ := List.mem_iff_getElem.mp found
    have limits := (Nat.lt_min.mp (by simpa only [List.length_zip] using bound) :
      i < (offers g).length ∧ i < (survey g).2.length)
    rw [List.getElem_zip] at atPair
    obtain ⟨atOffer,atTrue⟩ := Prod.mk.inj atPair
    have input : (offers g)[i]? = some o := by rw [List.getElem?_eq_getElem limits.1,atOffer]
    have response : (survey g).2[i]? = some true := by rw [List.getElem?_eq_getElem limits.2,atTrue]
    obtain ⟨row,hrow,entails⟩ := (AffineSharedElimination.run_replies (batch g) i).mp response
    have output : row = pathRow (ApexLift.bound g) o.1 o.2 := by
      change ((offers g).map (fun t => pathRow (ApexLift.bound g) t.1 t.2))[i]? = some row at hrow
      rw [List.getElem?_map,input,Option.map_some] at hrow
      exact (Option.some.inj hrow).symm
    have used := List.mem_of_getElem? input
    refine ⟨used,fun paint proper => ?_⟩
    obtain ⟨candidate,hw,first,last⟩ := offer_facts used
    obtain ⟨hu,hv,_,_⟩ := PairQuotient.mem_candidates.mp candidate
    exact (path_row_iff proper hu hv hw first last o.2).mp (output ▸ entails _ (board_holds proper))

def replace (g : Graph) (o : Offer) : Graph :=
  if o.2 then normalize (identify g o.1.1) else normalize (addEdge g o.1.1)

theorem replace_exact {g : Graph} {o : Offer} (scope : ScopedEdges g) (listed : o ∈ offers g)
    (valid : ∀ paint : Nat → Fin 3,Proper g paint →
      decide (paint o.1.1.1 = paint o.1.1.2) = o.2) :
    Colourable (replace g o) 3 ↔ Colourable g 3 := by
  obtain ⟨hu,hv,lt,_⟩ := PairQuotient.mem_candidates.mp (offer_facts listed).1
  cases same : o.2
  · change o.2 = false at same
    rw [replace,same]
    refine (PairQuotient.normalize_exact _ 3).trans ((PairQuotient.add_exact hu hv 3).trans ?_)
    exact ⟨fun ⟨paint,fit,_⟩ => ⟨paint,fit⟩,fun ⟨paint,fit⟩ =>
      ⟨paint,fit,of_decide_eq_false ((valid paint fit).trans same)⟩⟩
  · change o.2 = true at same
    rw [replace,same]
    refine (PairQuotient.normalize_exact _ 3).trans ((PairQuotient.identify_exact scope hu lt.ne 3).trans ?_)
    exact ⟨fun ⟨paint,fit,_⟩ => ⟨paint,fit⟩,fun ⟨paint,fit⟩ =>
      ⟨paint,fit,of_decide_eq_true ((valid paint fit).trans same)⟩⟩

theorem replace_progress {g : Graph} {o : Offer} (listed : o ∈ offers g) :
    (replace g o).1.Sublist g.1 ∧ (replace g o).2.Sublist (PairQuotient.pool (replace g o).1) ∧
      potential (replace g o) < potential g := by
  have needed := (offer_facts listed).1
  cases same : o.2
  · simpa only [replace,same,Bool.false_eq_true,ite_false] using
      (show (normalize (addEdge g o.1.1)).1.Sublist g.1 ∧ _ from
        ⟨List.Sublist.refl _,PairQuotient.normalize_edges _,PairQuotient.add_progress needed⟩)
  · simpa only [replace,same,ite_true] using
      (show (normalize (identify g o.1.1)).1.Sublist g.1 ∧ _ from
        ⟨List.filter_sublist,PairQuotient.normalize_edges _,PairQuotient.identify_progress needed⟩)

def step (g : Graph) : Option Graph :=
  let report := survey g
  if DiamondReduction.looped g || !report.1 then none
  else some (((select g report.2).map (replace g)).getD g)

theorem step_exact {g : Graph} (scope : ScopedEdges g) : Feasible (step g) ↔ Colourable g 3 := by
  dsimp only [step]
  split
  · rename_i bad
    have impossible : ¬ Colourable g 3 := fun yes => by
      rcases Bool.or_eq_true_iff.mp bad with loop | clash
      · exact DiamondReduction.looped_sound loop yes
      · have live := survey_live yes
        simp [live] at clash
    exact iff_of_false (by simp [Feasible]) impossible
  · cases learned : select g (survey g).2 with
    | none => rfl
    | some o =>
      obtain ⟨listed,sound⟩ := selected_sound learned
      exact replace_exact scope listed sound

theorem step_progress {g t : Graph} (done : step g = some t) :
    t = g ∨ (t.1.Sublist g.1 ∧ t.2.Sublist (PairQuotient.pool t.1) ∧ potential t < potential g) := by
  dsimp only [step] at done
  split at done
  · contradiction
  · cases found : select g (survey g).2 with
    | none =>
      have same : g = t := by simpa only [found,Option.map_none,Option.getD_none,Option.some.injEq] using done
      exact .inl same.symm
    | some o =>
      have same : replace g o = t := by simpa only [found,Option.map_some,Option.getD_some,Option.some.injEq] using done
      subst t
      exact .inr (replace_progress (selected_sound found).1)

def advance (st : Option Graph) : Option Graph := st.bind step

theorem advance_within {g : Graph} {s : Option Graph} (bound : Within g s) : Within g (advance s) := by
  intro t created
  cases s with
  | none => contradiction
  | some old =>
    have before := bound old rfl
    rcases step_progress created with rfl | ⟨smaller,edges,_⟩
    · exact before
    · have inside := smaller.trans before.1
      exact ⟨inside,edges.trans (PairQuotient.pool_sublist inside)⟩

private theorem step_scoped {g h : Graph} (scope : ScopedEdges g) (used : step g = some h) : ScopedEdges h := by
  rcases step_progress used with rfl | ⟨_,subset,_⟩
  · exact scope
  · intro e he
    obtain ⟨x,y,_⟩ := PairQuotient.mem_pool.mp (subset.subset he)
    exact ⟨x,y⟩

theorem iterate_exact (n : Nat) (st : Option Graph) (scope : ∀ g,st = some g → ScopedEdges g) :
    Feasible (advance^[n] st) ↔ Feasible st := by
  induction n generalizing st with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    cases st with
    | none =>
      exact ih none (fun _ no => by contradiction)
    | some g =>
      have localScope := scope g rfl
      exact (ih (step g) (fun _ done => step_scoped localScope done)).trans (step_exact localScope)

def run (g : Graph) : Option Graph := advance^[fuel g] (some (normalize g))

theorem run_exact (g : Graph) : Feasible (run g) ↔ Colourable g 3 :=
  (iterate_exact _ _ (fun _ found =>
    (Option.some.inj found) ▸ PairQuotient.normalize_scoped g)).trans (PairQuotient.normalize_exact g 3)

private theorem stays_after (n : Nat) (st : Option Graph) (bound : ∀ g,st = some g → potential g < n) :
    advance (advance^[n] st) = advance^[n] st := by
  induction n generalizing st with
  | zero =>
    cases st with
    | none => rfl
    | some g => exact (Nat.not_lt_zero _ (bound g rfl)).elim
  | succ n ih =>
    by_cases stable : advance st = st
    · rw [Function.iterate_fixed stable,stable]
    · rw [Function.iterate_succ_apply]
      apply ih
      intro t found
      cases st with
      | none => contradiction
      | some g =>
        rcases step_progress found with same | ⟨_,_,smaller⟩
        · exact (stable (found.trans (congrArg some same))).elim
        · have former := bound g rfl
          omega

theorem run_fixed (g : Graph) : advance (run g) = run g := by
  apply stays_after
  intro h found
  obtain rfl := Option.some.inj found
  have count := (List.length_filter_le (PairQuotient.missing (normalize g)) (PairQuotient.pool g.1)).trans
    (PairQuotient.pool_count g.1)
  change (candidates (normalize g)).length ≤ g.1.length*g.1.length at count
  change g.1.length + (candidates (normalize g)).length < 1 + g.1.length + g.1.length*g.1.length
  omega

theorem run_none_of_round (g : Graph) {n : Nat} (budget : n ≤ fuel g)
    (found : advance^[n] (some (normalize g)) = none) : run g = none := by
  have rounds : fuel g = (fuel g-n)+n := by omega
  unfold run
  rw [rounds,Function.iterate_add_apply,found,Function.iterate_fixed (f := advance) (x := none) rfl]

def rejects (g : Graph) : Bool := !(run g).isSome

theorem rejects_sound {g : Graph} (bad : rejects g = true) : ¬ Colourable g 3 := by
  intro yes
  have missing : run g = none := by simpa [rejects,Option.isSome_iff_ne_none] using bad
  have contradiction' := (run_exact g).mpr yes
  rw [missing] at contradiction'
  exact contradiction'

def direct (s : Mixed) : Option Bool :=
  match readGraph s with
  | some g => if rejects g then some false else none
  | none => none

theorem direct_exact {s : Mixed} {b : Bool} (hit : direct s = some b) : b = true ↔ Satisfiable s := by
  unfold direct at hit
  cases found : readGraph s with
  | none => simp [found] at hit
  | some g =>
    cases bad : rejects g
    · simp [found,bad] at hit
    · have no : b = false := by simpa [found,bad] using hit.symm
      subst b
      exact iff_of_false Bool.false_ne_true (fun sat => rejects_sound bad ((read_graph_exact found).mp sat))

def compactStandard (g : SquareParityPadding.InputGraph) : Graph :=
  (g.distinctVertices,(SquareParityPadding.fromStandard g).2)

theorem compact_standard_exact (g : SquareParityPadding.InputGraph) :
    Colourable (compactStandard g) 3 ↔ g ∈ ThreeColoring := by
  rw [← SquareParityPadding.fromStandard_exact]
  apply exists_congr
  intro paint
  simp only [Proper,compactStandard,SquareParityPadding.fromStandard,Cslib.Complexity.Graph.mem_distinctVertices]
  rfl

def compile (f : CNF Nat) : Graph := compactStandard (SAT.toThreeColoring f)

theorem compile_exact (f : CNF Nat) : Colourable (compile f) 3 ↔ f.Satisfiable :=
  (compact_standard_exact _).trans (SAT.toThreeColoring_mem_iff f)

def translated (f : CNF Nat) : Option Bool := if rejects (compile f) then some false else none

theorem translated_exact {f : CNF Nat} {b : Bool} (hit : translated f = some b) :
    b = true ↔ f.Satisfiable := by
  unfold translated at hit
  split at hit
  · rename_i miss
    obtain rfl := Option.some.inj hit.symm
    exact iff_of_false Bool.false_ne_true (fun yes => rejects_sound miss ((compile_exact f).mpr yes))
  · contradiction

def solveCNF (rank cap held width : Nat) (f : CNF Nat) : Option Bool :=
  (direct (Raw.decode f)).orElse fun _ =>
    (translated f).orElse fun _ => DiamondReduction.solveCNF rank cap held width f

theorem solve_cnf_exact {rank cap held width : Nat} {f : CNF Nat} {b : Bool}
    (hit : solveCNF rank cap held width f = some b) : b = true ↔ f.Satisfiable := by
  unfold solveCNF at hit
  cases first : direct (Raw.decode f) with
  | some d =>
    rw [first,Option.orElse_some,Option.some.injEq] at hit
    subst d
    exact (direct_exact first).trans (Raw.decode_sat f)
  | none =>
    rw [first,Option.orElse_none] at hit
    cases next : translated f with
    | none =>
      rw [next,Option.orElse_none] at hit
      exact DiamondReduction.solve_cnf_exact hit
    | some d =>
      rw [next,Option.orElse_some,Option.some.injEq] at hit
      subst d
      exact translated_exact next

theorem solve_cnf_retains {rank cap held width : Nat} {f : CNF Nat} {b : Bool}
    (prior : DiamondReduction.solveCNF rank cap held width f = some b) :
    solveCNF rank cap held width f = some b := by
  cases extended : solveCNF rank cap held width f with
  | some d =>
    exact congrArg some (Bool.eq_iff_iff.mpr ((solve_cnf_exact extended).trans
      (DiamondReduction.solve_cnf_exact prior).symm))
  | none =>
    cases first : direct (Raw.decode f) <;> cases next : translated f <;>
      simp [solveCNF,first,next,prior] at extended

end CanonicalResidual.ColourApexFold.OrientationFeedback
