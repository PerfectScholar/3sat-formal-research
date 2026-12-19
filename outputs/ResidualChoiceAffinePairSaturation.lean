import ResidualChoiceAffinePairClosureNative
import ResidualSemanticSupportPairLearningNative

/-! Binary denials are retained until they can be reused or a contraction
removes a name. This allows a later scan to see consequences unavailable
to a single pass. -/
namespace CanonicalResidual.ProjectionWidth.AffinePairSaturation

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM
open CanonicalResidual.SemanticSupport
open SignedSaturation

def fresh (f : CNF Nat) : CNF Nat :=
  (AffinePairClosure.learned f).dedup.filter (fun r => !(f.contains r))

def appendFresh (f : CNF Nat) : CNF Nat := f ++ fresh f

theorem mem_fresh {f : CNF Nat} {r : Clause Nat} :
    r ∈ fresh f ↔ r ∈ AffinePairClosure.learned f ∧ r ∉ f := by
  simp only [fresh,List.mem_filter,List.mem_dedup,Bool.not_eq_true',Bool.eq_false_iff,
    ne_eq,List.contains_iff_mem]

theorem append_names (f : CNF Nat) : (appendFresh f).vars ⊆ f.vars := by
  intro v hv
  obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp hv
  rcases List.mem_append.mp hr with old | new
  · exact CNF.mem_vars.mpr ⟨r,old,b,hl⟩
  · apply AffinePairClosure.strengthen_names f
    exact CNF.mem_vars.mpr ⟨r,List.mem_append_right _ (mem_fresh.mp new).1,b,hl⟩

theorem append_exact (f : CNF Nat) (a : Nat → Bool) :
    (appendFresh f).eval a = true ↔ f.eval a = true := by
  rw [appendFresh,CNF.eval_append,Bool.and_eq_true]
  refine ⟨And.left,fun model => ⟨model, (CNF.eval_eq_true_iff ..).mpr ?_⟩⟩
  intro r hr
  have all := (AffinePairClosure.strengthen_exact f a).mpr model
  exact (CNF.eval_eq_true_iff ..).mp all r (List.mem_append_right _ (mem_fresh.mp hr).1)

private theorem append_bound {f g : CNF Nat} (h : StateBound f g ∧ g.Nodup) :
    StateBound f (appendFresh g) ∧ (appendFresh g).Nodup :=
  PairLearning.append_short_bound h (append_names g)
    (fun _ hr => Nat.le_of_eq (AffinePairClosure.learned_width (mem_fresh.mp hr).1))
    (fun _ hr => (mem_fresh.mp hr).2) ((List.nodup_dedup _).filter _)

private theorem quotient_bound {f g : CNF Nat} (h : StateBound f g) :
    StateBound f (BinaryQuotient.prepare g) ∧ (BinaryQuotient.prepare g).Nodup := by
  let raw := HornPair.quotientWith g (BinaryQuotient.edges g)
  have names : (BinaryQuotient.prepare g).vars ⊆ f.vars := fun _ hit =>
    h.names (HornPair.quotientWith_names _ _ (HornPair.clean_names _ (dedup_names _ hit)))
  have clean : (wideRows (HornPair.clean raw)).length ≤ (wideRows raw).length :=
    wide_map _ _ (fun r => (List.dedup_sublist r).length_le)
  have wide : (wideRows (BinaryQuotient.prepare g)).length ≤ (wideRows f).length :=
    (wide_sublist (List.dedup_sublist _)).trans (clean.trans ((wide_quotient g _).trans h.wide))
  have unique : (BinaryQuotient.prepare g).Nodup := List.nodup_dedup _
  exact ⟨⟨names,wide,canonical_rows names wide unique,BinaryQuotient.prepare_width h.width⟩,unique⟩

def pairRound (f : CNF Nat) : CNF Nat :=
  let g := appendFresh f
  if AffinePairClosure.binaryReject g then g
  else
    let h := BinaryQuotient.prepare g
    if h.numVars < g.numVars then h else g

theorem pairRound_bound {f g : CNF Nat} (h : StateBound f g ∧ g.Nodup) :
    StateBound f (pairRound g) ∧ (pairRound g).Nodup := by
  have increased := append_bound h
  unfold pairRound
  dsimp only
  split
  · exact increased
  · split
    · exact quotient_bound increased.1
    · exact increased

theorem pairRound_sat (f : CNF Nat) : (pairRound f).Satisfiable ↔ f.Satisfiable := by
  have increased := exists_congr (append_exact f)
  unfold pairRound
  dsimp only
  split
  · exact increased
  · split
    · exact (BinaryQuotient.prepare_sat _).trans increased
    · exact increased

theorem pairRound_rank {B : Nat} {f : CNF Nat} (inside : (pairRound f).length ≤ B)
    (changed : pairRound f ≠ f) : SignedLearning.rank B (pairRound f) < SignedLearning.rank B f := by
  by_cases no : AffinePairClosure.binaryReject (appendFresh f) = true
  · simp only [pairRound,no,ite_true] at inside changed ⊢
    exact PairLearning.append_short_rank (append_names f) inside changed
  · by_cases smaller : (BinaryQuotient.prepare (appendFresh f)).numVars < (appendFresh f).numVars
    · simp only [pairRound,no,smaller,ite_true]
      exact SignedLearning.rank_of_names_drop B (smaller.trans_le (vars_bound (append_names f)))
    · simp only [pairRound,no,smaller,ite_false] at inside changed ⊢
      exact PairLearning.append_short_rank (append_names f) inside changed

theorem pairRound_fixed {f : CNF Nat} (fixed : pairRound f = f) : fresh f = [] := by
  have append_fixed (h : appendFresh f = f) : fresh f = [] := by
    have length := congrArg List.length h
    simp only [appendFresh,List.length_append] at length
    exact List.length_eq_zero_iff.mp (by omega)
  unfold pairRound at fixed
  dsimp only at fixed
  split at fixed
  · exact append_fixed fixed
  · split at fixed
    · rename_i small
      rw [fixed] at small
      exact (Nat.not_lt_of_ge (vars_bound (append_names f)) small).elim
    · exact append_fixed fixed

def halted (f : CNF Nat) : Bool := AffinePhaseClosure.refutes f || AffinePairClosure.binaryReject f

theorem halted_sound {f : CNF Nat} (no : halted f = true) : ¬ f.Satisfiable :=
  ((Bool.or_eq_true _ _).mp no).elim AffinePhaseClosure.refutes_sound AffinePairClosure.binaryReject_sound

def fixLiteral (f : CNF Nat) (l : Literal Nat) : CNF Nat :=
  (AffinePhaseClosure.cofactor f (Unate.flip l)).dedup

private theorem restrict_names (g : CNF Nat) (v : Nat) (b : Bool) : (g.restrict v b).vars ⊆ g.vars :=
  fun _ seen => List.mem_toFinset.mp (Finset.mem_erase.mp (CNF.vars_restrict_subset (List.mem_toFinset.mpr seen))).2

private theorem fixLiteral_bound {f g : CNF Nat} (l : Literal Nat) (h : StateBound f g) :
    StateBound f (fixLiteral g l) ∧ (fixLiteral g l).Nodup := by
  let v := (Unate.flip l).1
  let b := (Unate.flip l).2
  have names : (fixLiteral g l).vars ⊆ f.vars :=
    fun _ use => h.names (restrict_names g v b (dedup_names _ use))
  have reg : (wideRows (g.restrict v b)).length ≤ (wideRows g).length := by
    unfold CNF.restrict
    exact (wide_map _ _ (fun _ => List.length_filter_le ..)).trans (wide_sublist List.filter_sublist)
  have wide := (wide_sublist (List.dedup_sublist (g.restrict v b))).trans (reg.trans h.wide)
  have unique : (fixLiteral g l).Nodup := List.nodup_dedup _
  refine ⟨⟨names,wide,canonical_rows names wide unique,?_⟩,unique⟩
  intro r hr
  obtain ⟨old,seen,_,_,shorter⟩ := CNF.exists_clause_subset_of_mem_restrict (List.mem_dedup.mp hr)
  exact shorter.trans (h.width old seen)

private theorem fixLiteral_agrees {f : CNF Nat} {l : Literal Nat} (live : halted f = false)
    (pick : AffinePhaseClosure.findFailed f = some l) : AffinePhaseClosure.step f =
      AffinePhaseClosure.cofactor f (Unate.flip l) := by
  have no := (Bool.or_eq_false_iff.mp live).1
  simp [AffinePhaseClosure.step,no,pick]

private theorem fixLiteral_rank {f : CNF Nat} {l : Literal Nat}
    (pick : AffinePhaseClosure.findFailed f = some l) : (fixLiteral f l).numVars < f.numVars := by
  have used : l ∈ BinaryAffine.boundary f := List.mem_of_find?_eq_some pick
  have name : l.1 ∈ f.vars := by
    rcases l with ⟨v,b⟩
    exact CNF.mem_distinctVars.mp (ConsequenceClosure.signedNames_mem.mp used)
  have same : (Unate.flip l).1 = l.1 := by cases l; rfl
  have smaller := CNF.numVars_restrict_lt (b := (Unate.flip l).2) (same.symm ▸ name)
  exact (vars_bound (dedup_names (AffinePhaseClosure.cofactor f (Unate.flip l)))).trans_lt smaller

def advance (f : CNF Nat) : CNF Nat :=
  if halted f then f
  else match AffinePhaseClosure.findFailed f with
    | none => pairRound f
    | some l => fixLiteral f l

theorem advance_bound {f g : CNF Nat} (h : StateBound f g ∧ g.Nodup) :
    StateBound f (advance g) ∧ (advance g).Nodup := by
  unfold advance
  split
  · exact h
  · split
    · exact pairRound_bound h
    · exact fixLiteral_bound _ h.1

theorem advance_rank {B : Nat} {f : CNF Nat} (inside : (advance f).length ≤ B)
    (changed : advance f ≠ f) : SignedLearning.rank B (advance f) < SignedLearning.rank B f := by
  cases stop : halted f
  · cases found : AffinePhaseClosure.findFailed f with
    | none =>
      simp only [advance,stop,Bool.false_eq_true,ite_false,found] at inside changed ⊢
      exact pairRound_rank inside changed
    | some l =>
      simp only [advance,stop,Bool.false_eq_true,ite_false,found]
      exact SignedLearning.rank_of_names_drop B (fixLiteral_rank found)
  · exact (changed (by simp [advance,stop])).elim

theorem advance_sat (f : CNF Nat) : (advance f).Satisfiable ↔ f.Satisfiable := by
  unfold advance
  split
  · rfl
  · rename_i no
    split
    · exact pairRound_sat f
    · rename_i l pick
      unfold fixLiteral
      rw [← fixLiteral_agrees (Bool.eq_false_iff.mpr no) pick]
      exact (PairComponents.Barrier.dedup_sat _).trans (AffinePhaseClosure.step_sat f)

theorem advance_width {f : CNF Nat} {w : Nat} (two : 2 ≤ w) (inside : ∀ r ∈ f, r.length ≤ w) :
    ∀ r ∈ advance f, r.length ≤ w := by
  have added : ∀ r ∈ appendFresh f, r.length ≤ w := by
    intro r member
    rcases List.mem_append.mp member with old | new
    · exact inside r old
    · rw [AffinePairClosure.learned_width (mem_fresh.mp new).1]
      exact two
  unfold advance
  split
  · exact inside
  · split
    · unfold pairRound
      dsimp only
      split
      · exact added
      · split
        · exact BinaryQuotient.prepare_width added
        · exact added
    · intro r member
      obtain ⟨old,seen,_,_,shorter⟩ :=
        CNF.exists_clause_subset_of_mem_restrict (List.mem_dedup.mp member)
      exact shorter.trans (inside old seen)

theorem fixed_facts {f : CNF Nat} (fixed : advance f = f) (live : halted f = false) :
    AffinePhaseClosure.findFailed f = none ∧ AffinePairClosure.learned f ⊆ f := by
  cases kind : AffinePhaseClosure.findFailed f with
  | none =>
    have same : pairRound f = f := by simpa [advance,live,kind] using fixed
    refine ⟨rfl,fun r learned => ?_⟩
    by_contra no
    have new := mem_fresh.mpr ⟨learned,no⟩
    simp [pairRound_fixed same] at new
  | some l =>
    have same : fixLiteral f l = f := by simpa [advance,live,kind] using fixed
    have drop := fixLiteral_rank kind
    rw [same] at drop
    exact (Nat.lt_irrefl _ drop).elim


theorem fresh_eq_nil_iff {f : CNF Nat} : fresh f = [] ↔ AffinePairClosure.learned f ⊆ f := by
  constructor
  · intro no r learned
    by_contra absent
    have added := mem_fresh.mpr ⟨learned,absent⟩
    simp [no] at added
  · intro subsumed
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro r added
    exact (mem_fresh.mp added).2 (subsumed (mem_fresh.mp added).1)

theorem fixed_live_iff {f : CNF Nat} (live : halted f = false) :
    advance f = f ↔ AffinePhaseClosure.findFailed f = none ∧
      AffinePairClosure.learned f ⊆ f ∧ f.numVars ≤ (BinaryQuotient.prepare f).numVars := by
  have binary := (Bool.or_eq_false_iff.mp live).2
  constructor
  · intro fixed
    obtain ⟨unary,pairs⟩ := fixed_facts fixed live
    have empty := fresh_eq_nil_iff.mpr pairs
    refine ⟨unary,pairs,?_⟩
    by_contra no
    have smaller : (BinaryQuotient.prepare f).numVars < f.numVars := Nat.lt_of_not_ge no
    have changed : BinaryQuotient.prepare f = f := by
      simpa [advance,live,unary,pairRound,appendFresh,empty,binary,smaller] using fixed
    rw [changed] at smaller
    exact Nat.lt_irrefl _ smaller
  · rintro ⟨unary,pairs,count⟩
    have empty := fresh_eq_nil_iff.mpr pairs
    simp [advance,live,unary,pairRound,appendFresh,empty,binary,Nat.not_lt_of_ge count]

private theorem start_bound (f : CNF Nat) : StateBound f f.dedup ∧ f.dedup.Nodup := by
  have names := dedup_names f
  have wide := wide_sublist (List.dedup_sublist f)
  have unique := List.nodup_dedup f
  refine ⟨⟨names,wide,canonical_rows names wide unique,?_⟩,unique⟩
  intro r hr
  have bits := (length_le_length_encList BatchBinary.encLit r).trans
    (length_le_encList_of_mem BatchBinary.encRow (List.mem_dedup.mp hr))
  exact bits.trans (Nat.le_add_right _ _)

abbrev State := Bool × CNF Nat

def drive (s : State) : State :=
  if s.1 then s
  else
    let next := advance s.2
    (next == s.2,next)

private theorem drive_tracks {s : State} (fixed : s.1 = true → advance s.2 = s.2) :
    (drive s).2 = advance s.2 ∧ ((drive s).1 = true → advance (drive s).2 = (drive s).2) := by
  cases h : s.1
  · have keep (same : advance s.2 = s.2) : advance (advance s.2) = advance s.2 := by
      rw [same]
      exact same
    simpa [drive,h] using keep
  · simp [drive,h,fixed h]

theorem drive_iteration (f : CNF Nat) (n : Nat) :
    (drive^[n] (false,f)).2 = advance^[n] f ∧
      ((drive^[n] (false,f)).1 = true → advance (drive^[n] (false,f)).2 = (drive^[n] (false,f)).2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    have facts := drive_tracks ih.2
    exact ⟨facts.1.trans (congrArg advance ih.1),facts.2⟩

def close (f : CNF Nat) : CNF Nat := (drive^[SignedLearning.fuel f] (false,f.dedup)).2

theorem close_iterate (f : CNF Nat) : close f = advance^[SignedLearning.fuel f] f.dedup :=
  (drive_iteration f.dedup _).1

theorem iterate_bound (f : CNF Nat) (n : Nat) :
    StateBound f (advance^[n] f.dedup) ∧ (advance^[n] f.dedup).Nodup := by
  induction n with
  | zero => exact start_bound f
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact advance_bound ih

theorem close_fixed (f : CNF Nat) : advance (close f) = close f := by
  rw [close_iterate]
  have names := vars_bound (dedup_names f)
  have enough : SignedLearning.rank (rowBudget f) f.dedup ≤ SignedLearning.fuel f := by
    unfold SignedLearning.rank SignedLearning.fuel
    have scaled := Nat.mul_le_mul_left (rowBudget f+1) names
    rw [Nat.mul_succ]
    omega
  exact SignedLearning.stable_with advance (fun h => advance_bound h) (fun h => advance_rank h)
    (SignedLearning.fuel f) (start_bound f) enough

theorem close_sat (f : CNF Nat) : (close f).Satisfiable ↔ f.Satisfiable := by
  rw [close_iterate]
  generalize SignedLearning.fuel f = n
  induction n with
  | zero => exact PairComponents.Barrier.dedup_sat f
  | succ n ih => rw [Function.iterate_succ_apply',advance_sat,ih]

theorem close_width {f : CNF Nat} {w : Nat} (two : 2 ≤ w) (inside : ∀ r ∈ f, r.length ≤ w) :
    ∀ r ∈ close f, r.length ≤ w := by
  rw [close_iterate]
  generalize SignedLearning.fuel f = n
  induction n with
  | zero => exact fun r hr => inside r (List.mem_dedup.mp hr)
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact advance_width two ih

def reject (f : CNF Nat) : Bool := halted (close f)

theorem reject_sound {f : CNF Nat} (no : reject f = true) : ¬ f.Satisfiable :=
  fun model => halted_sound no ((close_sat f).mpr model)

end CanonicalResidual.ProjectionWidth.AffinePairSaturation
