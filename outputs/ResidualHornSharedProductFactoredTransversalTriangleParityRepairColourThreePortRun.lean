import ResidualHornSharedProductFactoredTransversalTriangleParityRepairColourThreePort

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.ThreePort

open Cslib.Logic.PL
open ColourApexFold (Colourable Proper Edge)
open ColourApexFold.SquareParityPadding (Scoped)
open ColourApexFold.TwoPortProjection
  (indexedColour indexedPaint indexedPaint_last lookup_zip paletteWords properIndexed properIndexed_exact phaseColour)
open CanonicalResidual.WideRelativeCompletion.PairCompatibility.ObservedColour (Color)
open ColourApexFold.TwoPortProjection.Discovery (pairs mem_pairs)

set_option maxRecDepth 15000
set_option maxHeartbeats 3900000

abbrev LocalInput := ColourGraph × Triple × PinCode
abbrev LocalCheck := LocalInput → Option Bool

def LocalSound (check : LocalCheck) : Prop :=
  ∀ {g t k b}, Ordered g t → Scoped g → check (g,t,k) = some b → (b = true ↔ Extends g (pins t) (target t k))

def freeFor (g : ColourGraph) (t : Triple) : List Nat :=
  outsideNames g [t.1,t.2.1]

def atTwo (t : Triple) : Edge := (t.1,t.2.1)

def checkWord (p : LocalInput) (word : List Nat) : Bool :=
  let labels := (freeFor p.1 p.2.1).zip word
  properIndexed ((p.1,atTwo p.2.1,p.2.2.1),labels) &&
    (indexedColour (atTwo p.2.1) p.2.2.1 labels p.2.1.2.2 == p.2.2.2 % 3)

def capped (cap : Nat) : LocalCheck := fun p =>
  if (freeFor p.1 p.2.1).length ≤ cap+1 then
    some ((paletteWords (cap+1)).any (checkWord p))
  else none

private theorem word_agrees {g : ColourGraph} {t : Triple} {k : PinCode}
    (ordered : Ordered g t) {paint : Nat → Color}
    (pinned : ∀ v ∈ pins t, paint v = target t k v)
    {v : Nat} (live : v ∈ g.1) :
    indexedPaint (atTwo t) k.1 ((freeFor g t).zip ((freeFor g t).map fun x => (paint x).val)) v = paint v := by
  by_cases first : v = t.1
  · subst v
    have pin := (pinned _ (by simp [pins])).trans (target_first t k)
    apply Fin.ext
    simp [indexedPaint,indexedColour,atTwo,pin]
  by_cases second : v = t.2.1
  · subst v
    have pin := (pinned _ (by simp [pins])).trans (target_second ordered k)
    exact (indexedPaint_last ordered.2.1.ne _ _).trans pin.symm
  have free : v ∈ freeFor g t :=
    mem_outside.mpr ⟨live,by simp [first,second]⟩
  apply Fin.ext
  simp only [indexedPaint,indexedColour,atTwo,beq_iff_eq,first,second,ite_false,
    lookup_zip paint free,Nat.mod_eq_of_lt (paint v).isLt]

theorem capped_exact (cap : Nat) : LocalSound (capped cap) := by
  intro g t k b ordered scope result
  unfold capped at result
  split at result
  · rename_i small
    have flag := Option.some.inj result
    rw [← flag,List.any_eq_true]
    constructor
    · rintro ⟨word,_,passes⟩
      have tests := Bool.and_eq_true_iff.mp passes
      let labels := (freeFor g t).zip word
      let paint := indexedPaint (atTwo t) k.1 labels
      refine ⟨paint,(properIndexed_exact scope).mp tests.1,?_⟩
      intro v used
      simp only [pins,List.mem_cons,List.not_mem_nil,or_false] at used
      rcases used with first | second | third
      · subst v
        rw [target_first]
        exact Fin.ext (by simp [paint,indexedPaint,indexedColour,atTwo])
      · subst v
        rw [target_second ordered]
        exact indexedPaint_last ordered.2.1.ne _ _
      · subst v
        rw [target_third ordered]
        exact Fin.ext (beq_iff_eq.mp tests.2)
    · rintro ⟨paint,proper,pinned⟩
      let word := (freeFor g t).map fun v => (paint v).val
      refine ⟨word,List.mem_listsUpTo.mpr ⟨by simpa [word] using small,?_⟩,?_⟩
      · intro c listed
        obtain ⟨v,_,rfl⟩ := List.mem_map.mp listed
        have lt := (paint v).isLt
        simp only [List.mem_cons,List.not_mem_nil,or_false]
        omega
      · apply Bool.and_eq_true_iff.mpr
        constructor
        · apply (properIndexed_exact scope).mpr
          intro u hu v hv edge
          rw [word_agrees ordered pinned hu,word_agrees ordered pinned hv]
          exact proper u hu v hv edge
        · have last := (pinned _ (by simp [pins])).trans (target_third ordered k)
          have known := (word_agrees ordered pinned (ordered.1 (by simp [pins]))).trans last
          exact beq_iff_eq.mpr (congrArg Fin.val known)
  · contradiction

def collect (want : Bool) (xs : List (Option Bool)) : Option Bool :=
  if xs.contains (some want) then some want
  else if xs.all (· == some (!want)) then some (!want)
  else none

theorem collect_exact {A : Type} {xs : List A} {ask : A → Option Bool} {P : A → Prop} {want b : Bool}
    (sound : ∀ a ∈ xs, ∀ {v}, ask a = some v → (v = want ↔ P a))
    (answer : collect want (xs.map ask) = some b) :
    b = want ↔ ∃ a ∈ xs,P a := by
  classical
  unfold collect at answer
  split at answer
  · rename_i hit
    obtain ⟨a,used,value⟩ := List.mem_map.mp (List.contains_iff_mem.mp hit)
    exact ⟨fun _ => ⟨a,used,(sound a used value).mp rfl⟩,fun _ => (Option.some.inj answer).symm⟩
  · split at answer
    · rename_i checked
      have value := (Option.some.inj answer).symm
      have different : (!want) ≠ want := by cases want <;> decide
      refine ⟨fun eq => (different (value.symm.trans eq)).elim,?_⟩
      rintro ⟨a,used,positive⟩
      have listed := List.mem_map_of_mem (f := ask) used
      have flag := beq_iff_eq.mp (List.all_eq_true.mp checked _ listed)
      exact (different ((sound a used flag).mpr positive)).elim
    · contradiction

theorem collect_of_total {xs : List (Option Bool)} (total : ∀ a ∈ xs, ∃ v, a = some v)
    (want : Bool) : ∃ b, collect want xs = some b := by
  unfold collect
  split
  · exact ⟨_,rfl⟩
  · rename_i missing
    have all : xs.all (· == some (!want)) = true := by
      apply List.all_eq_true.mpr
      intro a used
      obtain ⟨v,rfl⟩ := total a used
      have apart : v ≠ want := by
        intro eq
        subst v
        exact missing (List.contains_iff_mem.mpr used)
      have other : v = !want := by cases v <;> cases want <;> simp_all
      simp [other]
    exact ⟨_,by rw [ite_eq_left all]⟩

def blocks (q : Cut) : List ColourGraph :=
  (regions q.1 (pins q.2)).map (block q.1 (pins q.2))

def codeResult (check : LocalCheck) (q : Cut) (k : PinCode) : Option Bool :=
  collect false ((blocks q).map fun g => check (g,q.2,k))

def onBlocks (check : LocalCheck) (t : Triple) (gs : List ColourGraph) : Option Bool :=
  collect true (codes.map fun k => collect false (gs.map fun g => check (g,t,k)))

def solveAt (check : LocalCheck) (q : Cut) : Option Bool :=
  onBlocks check q.2 (blocks q)

theorem block_ordered {q : Cut} (valid : Ordered q.1 q.2) (r : List Nat) :
    Ordered (block q.1 (pins q.2) r) q.2 :=
  ⟨fun _ used => List.mem_append_left _ used,valid.2⟩

theorem code_result_exact {check : LocalCheck} (sound : LocalSound check) {q : Cut}
    (valid : Ordered q.1 q.2) {k : PinCode} {b : Bool} (out : codeResult check q k = some b) :
    b = true ↔ Extends q.1 (pins q.2) (target q.2 k) := by
  classical
  have fact : b = false ↔ ∃ r ∈ regions q.1 (pins q.2), ¬ Extends (block q.1 (pins q.2) r) (pins q.2) (target q.2 k) := by
    unfold codeResult blocks at out
    rw [List.map_map] at out
    apply collect_exact (answer := out)
    intro r _ value hit
    have agree := sound (block_ordered valid r) (ColourApexFold.OnePortPeel.induced_scope _ _) hit
    cases value <;> simp_all
  rw [boundary_factors valid.1]
  constructor
  · intro accepted r used
    by_contra refused
    have bad := fact.mpr ⟨r,used,refused⟩
    rw [accepted] at bad
    cases bad
  · intro all
    cases b
    · obtain ⟨r,used,no⟩ := fact.mp rfl
      exact (no (all r used)).elim
    · rfl

theorem solve_at_exact {check : LocalCheck} (sound : LocalSound check) {q : Cut}
    (valid : Ordered q.1 q.2) {b : Bool} (out : solveAt check q = some b) :
    b = true ↔ Colourable q.1 3 := by
  rw [colourable_in_codes valid]
  apply collect_exact (answer := out)
  intro phase _ value hit
  exact code_result_exact sound valid hit

def selectThird (g : ColourGraph) (e : Edge) : List Triple :=
  (g.1.filter fun v => decide (e.2 < v)).map (fun v => (e.1,e.2,v))

def candidates (g : ColourGraph) : List Triple :=
  (pairs g).flatMap (selectThird g)

theorem candidate_ordered {g : ColourGraph} {t : Triple} (used : t ∈ candidates g) : Ordered g t := by
  obtain ⟨e,seen,value⟩ := List.mem_flatMap.mp used
  obtain ⟨v,selected,rfl⟩ := List.mem_map.mp value
  obtain ⟨gv,big⟩ := List.mem_filter.mp selected
  obtain ⟨first,second,smaller⟩ := mem_pairs.mp seen
  refine ⟨?_,smaller,of_decide_eq_true big⟩
  intro x member
  simp only [pins,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl <;> assumption

def solveGraph (check : LocalCheck) (g : ColourGraph) : Option Bool :=
  (candidates g).findSome? fun t => solveAt check (g,t)

theorem solve_graph_exact {check : LocalCheck} (sound : LocalSound check) {g : ColourGraph} {b : Bool}
    (answer : solveGraph check g = some b) : b = true ↔ Colourable g 3 := by
  obtain ⟨t,listed,hit⟩ := List.exists_of_findSome?_eq_some answer
  exact solve_at_exact sound (q := (g,t)) (candidate_ordered listed) hit

def solveCNF (cap : Nat) (f : CNF Nat) : Option Bool :=
  (readColourGraph (paritySource f)).bind (solveGraph (capped cap))

theorem solve_cnf_exact (cap : Nat) {f : CNF Nat} {b : Bool} (answer : solveCNF cap f = some b) :
    b = true ↔ f.Satisfiable := by
  obtain ⟨g,read,hit⟩ := Option.bind_eq_some_iff.mp answer
  exact (solve_graph_exact (capped_exact cap) hit).trans
    ((read_colour_exact read).symm.trans (parity_source_sat f))

theorem candidate_exists {g : ColourGraph} {t : Triple} (valid : Ordered g t) : t ∈ candidates g := by
  have first : t.1 ∈ g.1 := valid.1 (by simp [pins])
  have next : t.2.1 ∈ g.1 := valid.1 (by simp [pins])
  have last : t.2.2 ∈ g.1 := valid.1 (by simp [pins])
  exact List.mem_flatMap.mpr ⟨(t.1,t.2.1),mem_pairs.mpr ⟨first,next,valid.2.1⟩,
    List.mem_map.mpr ⟨t.2.2,List.mem_filter.mpr ⟨last,decide_eq_true valid.2.2⟩,rfl⟩⟩

private theorem width_block {q : Cut} {cap : Nat} {r : List Nat} (small : r.length ≤ cap) :
    (freeFor (block q.1 (pins q.2) r) q.2).length ≤ cap+1 := by
  have sized : (freeFor (block q.1 (pins q.2) r) q.2).length ≤ (q.2.2.2::r).length := by
    apply List.Nodup.length_le_of_subset ((List.nodup_dedup _).filter _)
    intro v used
    obtain ⟨live,avoid⟩ := mem_outside.mp used
    rcases List.mem_append.mp live with pin | localVertex
    · simp only [pins,List.mem_cons,List.not_mem_nil,or_false] at pin
      rcases pin with h | h | h
      · exact (avoid (by simp [h])).elim
      · exact (avoid (by simp [h])).elim
      · exact List.mem_cons.mpr (Or.inl h)
    · exact List.mem_cons_of_mem _ localVertex
  simp only [List.length_cons] at sized
  exact Nat.le_trans sized (Nat.succ_le_succ small)

theorem solve_at_of_small_parts (cap : Nat) {q : Cut}
    (small : ∀ r ∈ regions q.1 (pins q.2), r.length ≤ cap) :
    ∃ b, solveAt (capped cap) q = some b := by
  apply collect_of_total
  intro a seen
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp seen
  apply collect_of_total
  intro a seen
  obtain ⟨g,used,rfl⟩ := List.mem_map.mp seen
  obtain ⟨r,listed,rfl⟩ := List.mem_map.mp used
  refine ⟨(paletteWords (cap+1)).any (checkWord (block q.1 (pins q.2) r,q.2,k)),?_⟩
  unfold capped
  rw [ite_eq_left (width_block (q := q) (small r listed))]

theorem solve_cnf_of_small_parts (cap : Nat) {f : CNF Nat} {g : ColourGraph} {t : Triple}
    (read : readColourGraph (paritySource f) = some g) (valid : Ordered g t)
    (small : ∀ r ∈ regions g (pins t), r.length ≤ cap) :
    ∃ b, solveCNF cap f = some b := by
  unfold solveCNF
  rw [read]
  cases out : solveGraph (capped cap) g with
  | none =>
    have missed := List.findSome?_eq_none_iff.mp out t (candidate_exists valid)
    obtain ⟨b,found⟩ := solve_at_of_small_parts cap (q := (g,t)) small
    rw [found] at missed
    contradiction
  | some b => exact ⟨b,out⟩

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.ThreePort
