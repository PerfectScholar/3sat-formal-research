import ResidualSharedImplicationRule
import ResidualJointPhaseSweep

/-! Native certificate checking and a shared descent bound with the mixed pivot scan. -/
namespace CanonicalResidual.SharedImplication

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

private abbrev encEdge := encPair encNat encNat
private abbrev encEdges := encList encEdge
private abbrev encNames := encList encNat
private abbrev encPayload := encPair encEdges encNat
abbrev encInput := encPair encCNF encPayload

theorem sources_poly : ComputableInPolyTime sources encEdges encNames :=
  (AutarkyProfile.dedup_poly encNat).comp (map (fst encNat encNat))

theorem targets_poly : ComputableInPolyTime targets encEdges encNames :=
  (AutarkyProfile.dedup_poly encNat).comp (map (snd encNat encNat))

private theorem distinctCount_poly : ComputableInPolyTime (fun es : Edges => es.dedup.length) encEdges encUnary :=
  (length_list encEdge).comp (AutarkyProfile.dedup_poly encEdge)

theorem complete_poly : ComputableInPolyTime complete encEdges encBool :=
  let count := unary_to_binary.comp (length_list encNat)
  decide_eq' (unary_to_binary.comp distinctCount_poly)
    (binary_mul' (count.comp sources_poly) (count.comp targets_poly))

theorem saves_poly : ComputableInPolyTime saves encEdges encBool :=
  unary_lt' (unary_add' ((length_list encNat).comp sources_poly) ((length_list encNat).comp targets_poly))
    distinctCount_poly

theorem row_poly : ComputableInPolyTime row encEdge BatchBinary.encRow := by
  let left := (fst encNat encNat).prod (const (encOut := encBool) false)
  let right := (snd encNat encNat).prod (const (encOut := encBool) true)
  exact cons' left (cons' right (const []))

theorem rows_poly : ComputableInPolyTime rows encEdges encCNF := map row_poly

private abbrev FactorInput := Nat × (List Nat × List Nat)
private abbrev encFactor := encPair encNat (encPair encNames encNames)

private theorem factorEdges_poly :
    ComputableInPolyTime (fun p : FactorInput => factorEdges p.1 p.2.1 p.2.2) encFactor encEdges := by
  let hub := fst encNat (encPair encNames encNames)
  let names := snd encNat (encPair encNames encNames)
  let localHub := hub.comp (fst encFactor encNat)
  let name := snd encFactor encNat
  exact listAppend'
    (mapWithInput (f := fun (p : FactorInput) x => (x,p.1)) names.fst' (name.prod localHub))
    (mapWithInput (f := fun (p : FactorInput) y => (p.1,y)) names.snd' (localHub.prod name))

theorem output_poly : ComputableInPolyTime output encInput encCNF := by
  let frame := fst encCNF encPayload
  let p := snd encCNF encPayload
  have candidate : ComputableInPolyTime
      (fun p : Input => (p.2.2,(sources p.2.1,targets p.2.1))) encInput encFactor :=
    p.snd'.prod ((sources_poly.comp p.fst').prod (targets_poly.comp p.fst'))
  exact listAppend' frame (rows_poly.comp (factorEdges_poly.comp candidate))

theorem fresh_poly : ComputableInPolyTime fresh encInput encBool := by
  let frame := fst encCNF encPayload
  let p := snd encCNF encPayload
  let z := p.snd'
  let frameNames := (CNF.computableInPolyTime_vars encNat).comp frame
  exact bool_and' (bool_not.comp (contains frameNames z))
    (bool_and' (bool_not.comp (contains (sources_poly.comp p.fst') z))
      (bool_not.comp (contains (targets_poly.comp p.fst') z)))

theorem tryFactor_poly : ComputableInPolyTime tryFactor encInput (encOption encCNF) := by
  let es := (snd encCNF encPayload).fst'
  have gate := bool_and' (complete_poly.comp es) (bool_and' fresh_poly (saves_poly.comp es))
  exact gate.ite ((optionSome encCNF).comp output_poly) (const none)

theorem accepted_sat {p : Input} {g : CNF Nat} (h : tryFactor p = some g) :
    g.Satisfiable ↔ (original p).Satisfiable := by
  constructor
  · rintro ⟨a,yes⟩
    exact ⟨a,(accepted_projection h a).mpr ⟨a p.2.2,by simpa only [Function.update_eq_self] using yes⟩⟩
  · rintro ⟨a,yes⟩
    obtain ⟨b,hb⟩ := (accepted_projection h a).mp yes
    exact ⟨_,hb⟩

/-- Descent holds for any interleaving of factorizations with nontrivial mixed pivot steps. -/
def Move (f g : CNF Nat) : Prop :=
  (¬ JointPhaseSelection.fixed f ∧ g = JointPhaseSelection.step f) ∨
    ∃ p : Input, original p = f ∧ tryFactor p = some g

theorem move_decreases {f g : CNF Nat} (h : Move f g) : potential g < potential f := by
  rcases h with ⟨moves,rfl⟩ | ⟨p,rfl,hit⟩
  · have clauses := JointPhaseSelection.step_rows f
    have names := JointPhaseSelection.step_decreases moves
    unfold potential
    omega
  · exact accepted_decreases hit

theorem move_sat {f g : CNF Nat} (h : Move f g) : g.Satisfiable ↔ f.Satisfiable := by
  rcases h with ⟨_,rfl⟩ | ⟨p,rfl,hit⟩
  · constructor
    · rintro ⟨a,yes⟩
      obtain ⟨b,_,model⟩ := (JointPhaseSelection.step_exact f a).mp yes
      exact ⟨b,model⟩
    · rintro ⟨a,yes⟩
      exact ⟨a,(JointPhaseSelection.step_exact f a).mpr ⟨a,fun _ _ => rfl,yes⟩⟩
  · exact accepted_sat hit

theorem trace_length_and_sat (states : Nat → CNF Nat) (n : Nat)
    (steps : ∀ i < n, Move (states i) (states (i+1))) :
    n + potential (states n) ≤ potential (states 0) ∧
    ((states n).Satisfiable ↔ (states 0).Satisfiable) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := steps n (Nat.lt_succ_self _)
    have smaller := move_decreases h
    obtain ⟨steps_le,same⟩ := ih fun i hi => steps i (Nat.lt_succ_of_lt hi)
    exact ⟨by omega,(move_sat h).trans same⟩

/-- A reserved move charges both signs of each new variable to a fixed stored vocabulary. -/
def ReservedMove (seed f g : CNF Nat) : Prop :=
  (¬ JointPhaseSelection.fixed f ∧ g = JointPhaseSelection.step f) ∨
    ∃ p : Input, original p = f ∧ tryFactor p = some g ∧
      (p.2.2,true) ∈ seed.flatten ∧ (p.2.2,false) ∈ seed.flatten

theorem reserved_move_sound {seed f g : CNF Nat} (h : ReservedMove seed f g) : Move f g := by
  rcases h with ordinary | ⟨p,formula,hit,_,_⟩
  · exact Or.inl ordinary
  · exact Or.inr ⟨p,formula,hit⟩

private theorem reserved_invariant {seed f g : CNF Nat} (h : ReservedMove seed f g)
    (old : ∀ r ∈ f, r.Subperm seed.flatten) :
    g.length ≤ f.length ∧ ∀ r ∈ g, r.Subperm seed.flatten := by
  rcases h with ⟨_,rfl⟩ | ⟨p,rfl,hit,positive,negative⟩
  · exact ⟨JointPhaseSelection.step_rows f,JointPhaseSelection.step_row_subperm old⟩
  · exact ⟨(accepted_length hit).le,accepted_ancestry hit old positive negative⟩

theorem reserved_trace_storage (seed : CNF Nat) (states : Nat → CNF Nat) (n : Nat)
    (steps : ∀ i < n, ReservedMove seed (states i) (states (i+1)))
    (initialCount : (states 0).length ≤ seed.length)
    (initialRows : ∀ r ∈ states 0, r.Subperm seed.flatten) :
    (encCNF (states n)).length ≤ seed.length * (encCNF seed).length := by
  have bounded : (states n).length ≤ seed.length ∧ ∀ r ∈ states n, r.Subperm seed.flatten := by
    induction n with
    | zero => exact ⟨initialCount,initialRows⟩
    | succ n ih =>
      obtain ⟨count,rows⟩ := ih fun i hi => steps i (Nat.lt_succ_of_lt hi)
      obtain ⟨smaller,ancestry⟩ := reserved_invariant (steps n (Nat.lt_succ_self _)) rows
      exact ⟨smaller.trans count,ancestry⟩
  exact WidthFreePivot.encoding_bound bounded.1 bounded.2

def reserveLiterals (bound : Nat) : Clause Nat :=
  (List.range (bound + 1)).flatMap fun v => [(v,false),(v,true)]

/-- A bookkeeping formula. Its last row records the names available to future moves. -/
def reserve (f : CNF Nat) : CNF Nat := f ++ [reserveLiterals (potential f)]

theorem reserve_contains {f : CNF Nat} {v : Nat} (small : v ≤ potential f) (b : Bool) :
    (v,b) ∈ (reserve f).flatten := by
  apply List.mem_flatten.mpr
  refine ⟨reserveLiterals (potential f),by simp [reserve],?_⟩
  exact List.mem_flatMap.mpr ⟨v,List.mem_range.mpr (Nat.lt_succ_of_le small),by cases b <;> simp⟩

theorem reserve_has_fresh (f current : CNF Nat) (bound : potential current ≤ potential f) :
    ∃ v ≤ potential f, v ∉ current.vars ∧
      (v,false) ∈ (reserve f).flatten ∧ (v,true) ∈ (reserve f).flatten := by
  have found : ∃ v < potential f + 1, v ∉ current.vars := by
    by_contra! no
    have included : Finset.range (potential f + 1) ⊆ current.vars.toFinset := fun v hv =>
      List.mem_toFinset.mpr (no v (Finset.mem_range.mp hv))
    have many := Finset.card_le_card included
    rw [Finset.card_range] at many
    unfold potential at bound many
    omega
  obtain ⟨v,smaller,unused⟩ := found
  have small : v ≤ potential f := Nat.le_of_lt_succ smaller
  exact ⟨v,small,unused,reserve_contains small false,reserve_contains small true⟩

def findCenter (p : Nat × CNF Nat) : Option Nat :=
  (List.range (p.1 + 1)).find? fun v => !(p.2.vars.contains v)

theorem findCenter_reserved (f current : CNF Nat) (bound : potential current ≤ potential f) :
    ∃ v, findCenter (potential f,current) = some v ∧ v ∉ current.vars ∧
      (v,false) ∈ (reserve f).flatten ∧ (v,true) ∈ (reserve f).flatten := by
  cases result : findCenter (potential f,current) with
  | none =>
    obtain ⟨v,small,unused,_,_⟩ := reserve_has_fresh f current bound
    have absent := List.find?_eq_none.mp result v (List.mem_range.mpr (Nat.lt_succ_of_le small))
    exact (absent (by simp [unused])).elim
  | some v =>
    have test := List.find?_some (p := fun v => !(current.vars.contains v)) result
    have seen := List.mem_of_find?_eq_some result
    have small : v ≤ potential f := Nat.le_of_lt_succ (List.mem_range.mp seen)
    exact ⟨v,rfl,by simpa using test,reserve_contains small false,reserve_contains small true⟩

theorem findCenter_poly :
    ComputableInPolyTime findCenter (encPair encUnary encCNF) (encOption encNat) := by
  let generate := (map unary_to_binary).comp
    (unary_range' (unary_succ.comp (fst encUnary encCNF)))
  have candidate : ComputableInPolyTime (fun p : Nat × CNF Nat => List.range (p.1+1))
      (encPair encUnary encCNF) encNames :=
    generate.of_enc_eq (fun p => by simp)
  let state := fst (encPair encUnary encCNF) encNat
  let name := snd (encPair encUnary encCNF) encNat
  let names := (CNF.computableInPolyTime_vars encNat).comp state.snd'
  exact findWithInput (test := fun (p : Nat × CNF Nat) v => !(p.2.vars.contains v))
    candidate (bool_not.comp (contains names name))

theorem reserve_can_factor (f frame : CNF Nat) (es : Edges)
    (bound : potential (frame ++ rows es) ≤ potential f)
    (shape : complete es = true) (gain : saves es = true) :
    ∃ v g, findCenter (potential f,frame ++ rows es) = some v ∧
      ReservedMove (reserve f) (frame ++ rows es) g := by
  obtain ⟨v,picked,unused,negative,positive⟩ := findCenter_reserved f (frame ++ rows es) bound
  let p : Input := (frame,(es,v))
  have free : fresh p = true := (fresh_iff_original p).mpr unused
  have hit : tryFactor p = some (output p) := by
    have c : complete p.2.1 = true := shape
    have s : saves p.2.1 = true := gain
    simp only [tryFactor,c,free,s,Bool.and_self,ite_true]
  exact ⟨v,output p,picked,.inr ⟨p,rfl,hit,positive,negative⟩⟩

theorem potential_poly : ComputableInPolyTime potential encCNF encUnary := by
  let rowsCount := length_list BatchBinary.encRow
  let namesCount := (length_list encNat).comp (CNF.computableInPolyTime_distinctVars encNat)
  apply (unary_add' (unary_mul' (const 2) rowsCount) namesCount).of_enc_eq
  intro f
  simp only [potential,CNF.length_distinctVars,Function.comp_apply]
  rfl

private theorem reserveLiterals_poly :
    ComputableInPolyTime reserveLiterals encUnary BatchBinary.encRow := by
  let lift := unary_to_binary.comp (snd (encList encUnary) encUnary)
  have signs := cons' (lift.prod (const (encOut := encBool) false))
    (cons' (lift.prod (const (encOut := encBool) true)) (const []))
  have emit := flatMapWithInput (f := fun (_ : List Nat) v => [(v,false),(v,true)]) id' signs
  exact emit.comp (unary_range' unary_succ)

theorem reserve_poly : ComputableInPolyTime reserve encCNF encCNF :=
  listAppend' id' (cons' (reserveLiterals_poly.comp potential_poly) (const []))

theorem budgeted_trace_storage (states : Nat → CNF Nat) (n : Nat)
    (steps : ∀ i < n, ReservedMove (reserve (states 0)) (states i) (states (i+1))) :
    (encCNF (states n)).length ≤ (encCNF (reserve (states 0))).length ^ 2 := by
  have seedCount : (states 0).length ≤ (reserve (states 0)).length := by simp [reserve]
  have seedRows (r : Clause Nat) (seen : r ∈ states 0) :
      r.Subperm (reserve (states 0)).flatten :=
    (WidthFreePivot.row_in_flatten (List.mem_append_left _ seen)).subperm
  have envelope := reserved_trace_storage _ states n steps seedCount seedRows
  rw [pow_two]
  exact envelope.trans (Nat.mul_le_mul_right _
    (length_le_length_encList BatchBinary.encRow (reserve (states 0))))

end CanonicalResidual.SharedImplication

#print axioms CanonicalResidual.SharedImplication.tryFactor_poly
#print axioms CanonicalResidual.SharedImplication.trace_length_and_sat
#print axioms CanonicalResidual.SharedImplication.reserved_trace_storage
#print axioms CanonicalResidual.SharedImplication.reserve_has_fresh
#print axioms CanonicalResidual.SharedImplication.findCenter_reserved
#print axioms CanonicalResidual.SharedImplication.findCenter_poly
#print axioms CanonicalResidual.SharedImplication.reserve_can_factor
#print axioms CanonicalResidual.SharedImplication.reserve_poly
#print axioms CanonicalResidual.SharedImplication.budgeted_trace_storage
