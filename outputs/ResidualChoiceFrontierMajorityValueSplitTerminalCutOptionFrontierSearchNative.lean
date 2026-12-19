import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierSearch
import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionCoverNative
import ResidualChoiceFrontierMajorityValueSplitTerminalCutReduction

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier

open Merge (Edges)
open SignedSharing (encForm)
open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 1500000

private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev V := encList N
private abbrev E := encPair N N
private abbrev P := encPair E E
private abbrev L := encList P
private abbrev G := encList E
private abbrev F := encList G
private abbrev O := encOption F
private abbrev M := encPair G L
private abbrev D := encPair E M
private abbrev X := encPair U D
private abbrev S := encPair (encPair V L) O
private abbrev Q := encPair encForm E

private theorem endpoints_poly : ComputableInPolyTime endpoints E V :=
  cons' (fst N N) (cons' (snd N N) (const []))

theorem graphNames_poly : ComputableInPolyTime graphNames G V :=
  flatMapWithInput (f := fun (_ : Edges) e => endpoints e) id' (endpoints_poly.comp (snd G E))

private theorem clauseNames_poly : ComputableInPolyTime clauseNames P V :=
  listAppend' (endpoints_poly.comp (fst E E)) (endpoints_poly.comp (snd E E))

theorem names_poly : ComputableInPolyTime names L V :=
  flatMapWithInput (f := fun (_ : Clauses) c => clauseNames c) id' (clauseNames_poly.comp (snd L P))

private theorem withPins_poly :
    ComputableInPolyTime (fun h : Ports.Ends × List Nat => withPins h.1 h.2) (encPair E V) V := by
  let p := fst E V
  exact cons' p.fst' (cons' p.snd' (snd E V))

private theorem seenNext_poly :
    ComputableInPolyTime (fun h : List Nat × Clause => seenNext h.1 h.2) (encPair V P) V :=
  (AutarkyProfile.dedup_poly N).comp (listAppend' (clauseNames_poly.comp (snd V P)) (fst V P))

private theorem limit_poly :
    ComputableInPolyTime (fun p : Nat × List Edges => limit p.1 p.2) (encPair U F) O := by
  let st := snd U F
  have test := unary_le' ((length_list G).comp st) (fst U F)
  refine (test.ite ((optionSome F).comp st) (const none)).of_enc_eq ?_
  intro p
  simp only [limit,Function.comp_apply,decide_eq_true_eq]

section
attribute [local irreducible] Merge.connected project boundary seenNext limit
  graphNames names separated prepare layer

private theorem separated_poly :
    ComputableInPolyTime (fun p : Ports.Ends × Edges => separated p.1 p.2) (encPair E G) B := by
  have data : ComputableInPolyTime (fun p : Ports.Ends × Edges => (p.2,p.1)) (encPair E G) (encPair G E) :=
    (snd E G).prod (fst E G)
  exact (bool_not.comp (Merge.connected_poly.comp data)).of_enc_eq (fun p => by unfold separated; rfl)

private abbrev Header := Ports.Ends × (List Nat × Clause)
private abbrev H := encPair E (encPair V P)
private abbrev Hyp := encPair H F

theorem layer_poly : ComputableInPolyTime (fun p : Header × List Edges =>
    layer p.1.1 p.1.2.1 p.1.2.2 p.2) Hyp F := by
  let input := fst Hyp G
  let state := snd Hyp G
  let live := input.fst'.snd'.fst'
  let c := input.fst'.snd'.snd'
  let left := project_poly.comp (live.prod (listAppend' state (cons' c.fst' (const []))))
  let right := project_poly.comp (live.prod (listAppend' state (cons' c.snd' (const []))))
  have each : ComputableInPolyTime (fun p : (Header × List Edges) × Edges =>
      [project p.1.1.2.1 (p.2++[p.1.1.2.2.1]),project p.1.1.2.1 (p.2++[p.1.1.2.2.2])])
      (encPair Hyp G) F := cons' left (cons' right (const []))
  have candidates := flatMapWithInput (f := fun (p : Header × List Edges) g =>
    [project p.1.2.1 (g++[p.1.2.2.1]),project p.1.2.1 (g++[p.1.2.2.2])]) (snd H F) each
  have filtered := filterWithInput (test := fun (p : Header × List Edges) g => separated p.1.1 g)
    candidates (separated_poly.comp ((fst Hyp G).fst'.fst'.prod (snd Hyp G)))
  exact ((AutarkyProfile.dedup_poly G).comp filtered).of_enc_eq (fun _ => by unfold layer; rfl)

private theorem initial_poly : ComputableInPolyTime (fun p : Nat × Data => initial p.1 p.2) X S := by
  let src := snd U D
  let pins := src.fst'
  let fixed := src.snd'.fst'
  let cs := src.snd'.snd'
  have past := (AutarkyProfile.dedup_poly N).comp (withPins_poly.comp (pins.prod (graphNames_poly.comp fixed)))
  have live := boundary_poly.comp (pins.prod (past.prod (names_poly.comp cs)))
  have graph := project_poly.comp (live.prod fixed)
  have survivors := filterWithInput (test := fun (p : Nat × Data) g => separated p.2.1 g)
    (cons' graph (const [])) (separated_poly.comp ((fst X G).snd'.fst'.prod (snd X G)))
  exact ((past.prod cs).prod (limit_poly.comp ((fst U D).prod survivors))).of_enc_eq
    (fun _ => by unfold initial; rfl)

private theorem tick_poly :
    ComputableInPolyTime (fun p : (Nat × Data) × State => tick p.1.1 p.1.2.1 p.2) (encPair X S) S := by
  let ctx := encPair X S
  let x := fst X S
  let cap := x.fst'
  let pins := x.snd'.fst'
  let s := snd X S
  let cs := s.fst'.snd'
  let first := (headD (encA := P) (encL := L) fallback).comp cs
  let tail := (listTail P).comp cs
  let past := seenNext_poly.comp (s.fst'.fst'.prod first)
  let live := boundary_poly.comp (pins.prod (past.prod (names_poly.comp tail)))
  have header : ComputableInPolyTime (fun p : (Nat × Data) × State =>
      (p.1.2.1,boundary p.1.2.1 (seenNext p.2.1.1 (p.2.1.2.headD fallback))
        (names p.2.1.2.tail),p.2.1.2.headD fallback)) ctx H :=
    pins.prod (live.prod first)
  let withStates := fst ctx F
  have candidate := layer_poly.comp ((header.comp withStates).prod (snd ctx F))
  have someStep := limit_poly.comp ((cap.comp withStates).prod candidate)
  have next := optionElimWithInput (body := fun (p : (Nat × Data) × State) gs =>
    limit p.1.1 (layer p.1.2.1
      (boundary p.1.2.1 (seenNext p.2.1.1 (p.2.1.2.headD fallback)) (names p.2.1.2.tail))
      (p.2.1.2.headD fallback) gs)) s.snd' (const none) someStep
  have empty := (listIsEmpty' P).comp cs
  refine (empty.ite s ((past.prod tail).prod next)).of_enc_eq ?_
  rintro ⟨⟨cap,d⟩,⟨⟨seen,cs⟩,states⟩⟩
  cases cs with
  | nil => rfl
  | cons c cs => cases states <;> rfl

end

private def allNames (d : Data) : List Nat := withPins d.1 (graphNames d.2.1 ++ names d.2.2)

private theorem allNames_poly : ComputableInPolyTime allNames D V :=
  withPins_poly.comp ((fst E M).prod (listAppend' (graphNames_poly.comp (snd E M).fst')
    (names_poly.comp (snd E M).snd')))

private def Bounded (cap : Nat) (d : Data) (s : State) : Prop :=
  s.1.1.Nodup ∧ s.1.1 ⊆ allNames d ∧ s.1.2.Sublist d.2.2 ∧
    ∀ ss, s.2 = some ss → ss.length ≤ cap ∧
      ∀ g ∈ ss, Within (allNames d) g ∧ g.length ≤ (allNames d).length^2

attribute [local irreducible] separated project names graphNames boundary layer

private theorem projected_bounded {d : Data} {live : List Nat} (inside : live ⊆ allNames d)
    (distinct : live.Nodup) (g : Edges) :
    Within (allNames d) (project live g) ∧ (project live g).length ≤ (allNames d).length^2 := by
  refine ⟨fun e used => (project_within live g e used).imp (fun h => inside h) (fun h => inside h),?_⟩
  exact (project_size live g).trans (Nat.pow_le_pow_left (distinct.length_le_of_subset inside) 2)

private theorem initial_bounded (cap : Nat) (d : Data) : Bounded cap d (initial cap d) := by
  let past := (withPins d.1 (graphNames d.2.1)).dedup
  let live := boundary d.1 past (names d.2.2)
  let g := project live d.2.1
  have sub : past ⊆ allNames d := by
    intro v h
    simp only [past,List.mem_dedup,withPins,List.mem_cons] at h
    simp only [allNames,withPins,List.mem_cons,List.mem_append]
    exact h.imp id (fun rest => rest.imp id Or.inl)
  refine ⟨List.nodup_dedup _,sub,List.Sublist.refl _,?_⟩
  intro ss hit
  change limit cap ([g].filter (separated d.1)) = some ss at hit
  obtain ⟨eq,small⟩ := limit_some hit
  refine ⟨by simpa only [eq] using small,?_⟩
  intro h used
  rw [← eq] at used
  have same : h = g := by simpa using (List.mem_filter.mp used).1
  subst h
  have inside : live ⊆ past := boundary_in_past (by simp [past,withPins]) (by simp [past,withPins])
  have distinct : live.Nodup := by unfold live boundary; exact List.nodup_dedup _
  exact projected_bounded (fun _ h => sub (inside h)) distinct d.2.1

private theorem tick_bounded {cap : Nat} {d : Data} {s : State} (old : Bounded cap d s) :
    Bounded cap d (tick cap d.1 s) := by
  rcases s with ⟨⟨past,cs⟩,store⟩
  cases cs with
  | nil => exact old
  | cons c cs =>
    let next := seenNext past c
    let live := boundary d.1 next (names cs)
    have parent : c::cs ⊆ d.2.2 := old.2.2.1.subset
    have left : cs.Sublist d.2.2 := (List.sublist_cons_self c cs).trans old.2.2.1
    have nextSub : next ⊆ allNames d := by
      intro v h
      rcases List.mem_append.mp (List.mem_dedup.mp h) with new | previously
      · have namesHit : v ∈ names d.2.2 := by
          unfold names
          exact List.mem_flatMap.mpr ⟨c,parent List.mem_cons_self,new⟩
        simp [allNames,withPins,namesHit]
      · exact old.2.1 previously
    have liveSub : live ⊆ allNames d := by
      intro v h
      rcases mem_boundary.mp h with eq | eq | ⟨inNext,_⟩
      · simp [allNames,withPins,eq]
      · simp [allNames,withPins,eq]
      · exact nextSub inNext
    refine ⟨List.nodup_dedup _,nextSub,left,?_⟩
    intro ss hit
    cases store with
    | none => simp [tick] at hit
    | some gs =>
      change limit cap (layer d.1 live c gs) = some ss at hit
      obtain ⟨eq,small⟩ := limit_some hit
      refine ⟨by simpa only [eq] using small,?_⟩
      intro g used
      rw [← eq] at used
      obtain ⟨_,h,_,e,_,rfl⟩ := mem_layer.mp used
      have distinct : live.Nodup := by unfold live boundary; exact List.nodup_dedup _
      exact projected_bounded liveSub distinct (h++[e])

private def volume (p : Nat × Data) : Nat := (X p).length + (V (allNames p.2)).length

private def graphBits (n : Nat) : Nat := n^2 * (2*(3*n+1)+1)

private def stateBits (n : Nat) : Nat := 2*(2*(n*(2*n+1))+1+n)+1 + (1+n*(2*graphBits n+1))

private theorem volume_cap (p : Nat × Data) : p.1 ≤ volume p := by
  have outer := length_encPair (enc₁ := U) (enc₂ := D) p
  have cap : (U p.1).length = p.1 := by simp [U,encUnary_apply]
  dsimp [volume,X] at *
  omega

private theorem volume_clauses (p : Nat × Data) : (L p.2.2.2).length ≤ volume p := by
  simp only [volume,X,D,M,length_encPair]
  omega

private theorem bound_bits (p : Nat × Data) (s : State) (inv : Bounded p.1 p.2 s) :
    (S s).length ≤ stateBits (volume p) := by
  let n := volume p
  have allNamesLen : (allNames p.2).length ≤ n :=
    (length_le_length_encList N (allNames p.2)).trans (by simp [n,volume])
  have symbol (v : Nat) (h : v ∈ allNames p.2) : (N v).length ≤ n :=
    (SizedListEncoding.length_elem_le (encA := N) (encL := V) _ _ h).trans (by simp [n,volume])
  have pastLen := (inv.1.length_le_of_subset inv.2.1).trans allNamesLen
  have pastBits : (V s.1.1).length ≤ n*(2*n+1) :=
    (length_encList_le N _ (fun v h => symbol v (inv.2.1 h))).trans (Nat.mul_le_mul_right _ pastLen)
  have futureBits := (length_encList_sublist P inv.2.2.1).trans (volume_clauses p)
  have storeBits : (O s.2).length ≤ 1+n*(2*graphBits n+1) := by
    cases hit : s.2 with
    | none => simp only [O,encOption_none,List.length_nil]; omega
    | some gs =>
      obtain ⟨small,each⟩ := inv.2.2.2 gs hit
      have graph (g : Edges) (used : g ∈ gs) : (G g).length ≤ graphBits n := by
        obtain ⟨all,count⟩ := each g used
        have len := count.trans (Nat.pow_le_pow_left allNamesLen 2)
        have edge (e : Link) (he : e ∈ g) : (E e).length ≤ 3*n+1 := by
          obtain ⟨a,b⟩ := all e he
          have first := symbol e.1 a
          have second := symbol e.2 b
          simp only [E,length_encPair]
          omega
        exact (length_encList_le E _ edge).trans (Nat.mul_le_mul_right _ len)
      have count : gs.length ≤ n := small.trans (volume_cap p)
      have out : (F gs).length ≤ n*(2*graphBits n+1) :=
        (length_encList_le G gs graph).trans (Nat.mul_le_mul_right _ count)
      simp only [O,encOption_some,List.length_cons]
      omega
  simp only [S,length_encPair,stateBits]
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2
    (Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 pastBits) 1) futureBits)) 1) storeBits

private theorem rate : PolyBounded (fun p : Nat × Data => (X p).length) (fun p => stateBits (volume p)) := by
  let n : PolyBounded (fun p : Nat × Data => (X p).length) volume :=
    PolyBounded.self.add (allNames_poly.comp (snd U D)).polyBounded_length
  let linear := ((PolyBounded.const 2).mul n).add (PolyBounded.const 1)
  let graph := (n.mul n).mul (((PolyBounded.const 2).mul
    (((PolyBounded.const 3).mul n).add (PolyBounded.const 1))).add (PolyBounded.const 1))
  let store := (PolyBounded.const 1).add (n.mul (((PolyBounded.const 2).mul graph).add (PolyBounded.const 1)))
  let frame := (((PolyBounded.const 2).mul (n.mul linear)).add (PolyBounded.const 1)).add n
  let board := ((PolyBounded.const 2).mul frame).add (PolyBounded.const 1)
  simpa only [stateBits,graphBits,pow_two] using board.add store

section
attribute [local irreducible] initial tick run solve snapshot prepare
theorem run_poly : ComputableInPolyTime (fun p : Nat × Data => run p.1 p.2) X S := by
  have count : ComputableInPolyTime (fun p : Nat × Data => p.2.2.2.length) X U :=
    (length_list P).comp (snd U D).snd'.snd'
  have machine := (iterateWith_spec (step := fun (p : Nat × Data) => tick p.1 p.2.1)
    (id' (encIn := X)) count initial_poly tick_poly (fun (p : Nat × Data) _ (s : State) =>
    Bounded p.1 p.2 s)
    (fun p => initial_bounded p.1 p.2) (fun _ _ _ _ h => tick_bounded h) rate
    (fun p _ s _ h => bound_bits p s h)).1
  exact machine.of_enc_eq (fun p => by unfold run; rfl)

theorem solve_poly :
    ComputableInPolyTime (fun p : Nat × Query => solve p.1 p.2) (encPair U Q) (encOption B) := by
  have source : ComputableInPolyTime snapshot Q D :=
    ((snd encForm E).prod prepare_poly).of_enc_eq (fun _ => by unfold snapshot; rfl)
  have run := run_poly.comp ((fst U Q).prod (source.comp (snd U Q)))
  have states := (snd (encPair V L) O).comp run
  have body : ComputableInPolyTime (fun p : (Nat × Query) × List Edges => some (!p.2.isEmpty))
      (encPair (encPair U Q) F) (encOption B) :=
    (optionSome B).comp ((bool_not.comp (listIsEmpty' G)).comp (snd (encPair U Q) F))
  refine (optionElimWithInput (body := fun (_ : Nat × Query) (gs : List Edges) => some (!gs.isEmpty))
    states (const none) body).of_enc_eq ?_
  intro p
  cases hit : (Frontier.run p.1 (snapshot p.2)).2 <;> simp [solve,hit,Function.comp_apply]
end

theorem P_eq_NP_of_frontier_budget (budget : Query → Nat)
    (poly : ComputableInPolyTime budget Q U) (complete : ∀ q, ∃ answer, solve (budget q) q = some answer)
    {α : Type} (encoding : α ↪ List Bool) : Cslib.Complexity.P encoding = NP encoding := by
  let decision (q : Query) := (solve (budget q) q).getD false
  have partialRun := solve_poly.comp (poly.prod id')
  have native : ComputableInPolyTime decision Q B := optionGetDWithInput partialRun (const false)
  apply P_eq_NP_of_pinned_solver decision native _ encoding
  intro q
  obtain ⟨answer,hit⟩ := complete q
  exact Iff.trans (by simp [decision,hit]) (solve_sound hit)

def reduceStore (shrink : List Edges → List Edges) (cap : Nat) (s : State) : State :=
  (s.1,s.2.bind fun gs => limit cap (shrink gs))

/-- The ordinary layer may generate two candidates per retained state before reduction. -/
def reducedTick (shrink : List Edges → List Edges) (cap : Nat) (pins : Ports.Ends) (s : State) : State :=
  reduceStore shrink cap (tick (2*cap) pins s)

def reducedRun (shrink : List Edges → List Edges) (cap : Nat) (d : Data) : State :=
  (reducedTick shrink cap d.1)^[d.2.2.length] (initial cap d)

def reducedSolve (shrink : List Edges → List Edges) (cap : Nat) (q : Query) : Option Bool :=
  (reducedRun shrink cap (snapshot q)).2.map fun states => !states.isEmpty

theorem reducedTick_frame (shrink : List Edges → List Edges) (cap : Nat) (pins : Ports.Ends) (s : State) :
    (reducedTick shrink cap pins s).1 = (tick cap pins s).1 := by
  obtain ⟨⟨past,cs⟩,data⟩ := s
  cases cs <;> rfl

private theorem reduceStore_bounded {shrink : List Edges → List Edges}
    (noNew : ∀ gs, shrink gs ⊆ gs) {cap k : Nat} {d : Data} {s : State} (old : Bounded k d s) :
    Bounded cap d (reduceStore shrink cap s) := by
  refine ⟨old.1,old.2.1,old.2.2.1,?_⟩
  intro ys hit
  cases before : s.2 with
  | none => simp [reduceStore,before] at hit
  | some gs =>
    have capped : limit cap (shrink gs) = some ys := by simpa [reduceStore,before] using hit
    obtain ⟨same,small⟩ := limit_some capped
    exact ⟨same ▸ small,fun g hg => (old.2.2.2 gs before).2 g (noNew gs (same.symm ▸ hg))⟩

private theorem reducedTick_bounded {shrink : List Edges → List Edges}
    (noNew : ∀ gs, shrink gs ⊆ gs) {cap : Nat} {d : Data} {s : State} (old : Bounded cap d s) :
    Bounded cap d (reducedTick shrink cap d.1 s) := by
  have larger : Bounded (2*cap) d s := by
    refine ⟨old.1,old.2.1,old.2.2.1,?_⟩
    intro gs hit
    obtain ⟨small,all⟩ := old.2.2.2 gs hit
    exact ⟨small.trans (by omega),all⟩
  exact reduceStore_bounded noNew (tick_bounded larger)

section
attribute [local irreducible] initial tick reduceStore reducedTick reducedRun reducedSolve snapshot prepare limit

private theorem reduceStore_poly (shrink : List Edges → List Edges) (efficient : ComputableInPolyTime shrink F F) :
    ComputableInPolyTime (fun p : Nat × State => reduceStore shrink p.1 p.2) (encPair U S) S := by
  let ctx := encPair U S
  let st := snd U S
  have step : ComputableInPolyTime (fun p : (Nat × State) × List Edges => limit p.1.1 (shrink p.2))
      (encPair ctx F) O :=
    limit_poly.comp ((fst ctx F).fst'.prod (efficient.comp (snd ctx F)))
  let choose := optionElimWithInput (body := fun (p : Nat × State) gs => limit p.1 (shrink gs))
    st.snd' (const none) step
  refine (st.fst'.prod choose).of_enc_eq ?_
  rintro ⟨cap,frame,store⟩
  cases store <;> unfold reduceStore <;> rfl

private theorem reducedTick_poly (shrink : List Edges → List Edges)
    (efficient : ComputableInPolyTime shrink F F) :
    ComputableInPolyTime (fun p : (Nat × Data) × State => reducedTick shrink p.1.1 p.1.2.1 p.2)
      (encPair X S) S := by
  let src := fst X S
  let k := src.fst'
  have twice : ComputableInPolyTime (fun p : (Nat × Data) × State => 2*p.1.1) (encPair X S) U :=
    (unary_add' k k).of_enc_eq (fun _ => by rw [Nat.two_mul])
  have ordinary := tick_poly.comp ((twice.prod src.snd').prod (snd X S))
  exact ((reduceStore_poly shrink efficient).comp (k.prod ordinary)).of_enc_eq
    (fun _ => by unfold reducedTick; rfl)

theorem reducedRun_poly (shrink : List Edges → List Edges) (efficient : ComputableInPolyTime shrink F F)
    (noNew : ∀ gs, shrink gs ⊆ gs) :
    ComputableInPolyTime (fun p : Nat × Data => reducedRun shrink p.1 p.2) X S := by
  have count : ComputableInPolyTime (fun p : Nat × Data => p.2.2.2.length) X U :=
    (length_list P).comp (snd U D).snd'.snd'
  have machine := (iterateWith_spec (step := fun (p : Nat × Data) => reducedTick shrink p.1 p.2.1)
    (id' (encIn := X)) count initial_poly (reducedTick_poly shrink efficient)
    (fun (p : Nat × Data) _ (s : State) => Bounded p.1 p.2 s)
    (fun p => initial_bounded p.1 p.2) (fun _ _ _ _ h => reducedTick_bounded noNew h) rate
    (fun p _ s _ h => bound_bits p s h)).1
  exact machine.of_enc_eq (fun p => by unfold reducedRun; rfl)

theorem reducedSolve_poly (shrink : List Edges → List Edges) (efficient : ComputableInPolyTime shrink F F)
    (noNew : ∀ gs, shrink gs ⊆ gs) :
    ComputableInPolyTime (fun p : Nat × Query => reducedSolve shrink p.1 p.2) (encPair U Q) (encOption B) := by
  have source : ComputableInPolyTime snapshot Q D :=
    ((snd encForm E).prod prepare_poly).of_enc_eq (fun _ => by unfold snapshot; rfl)
  have run := (reducedRun_poly shrink efficient noNew).comp ((fst U Q).prod (source.comp (snd U Q)))
  have states := (snd (encPair V L) O).comp run
  have body : ComputableInPolyTime (fun p : (Nat × Query) × List Edges => some (!p.2.isEmpty))
      (encPair (encPair U Q) F) (encOption B) :=
    (optionSome B).comp ((bool_not.comp (listIsEmpty' G)).comp (snd (encPair U Q) F))
  refine (optionElimWithInput (body := fun (_ : Nat × Query) (gs : List Edges) => some (!gs.isEmpty))
    states (const none) body).of_enc_eq ?_
  intro p
  cases hit : (reducedRun shrink p.1 (snapshot p.2)).2 <;> simp [reducedSolve,hit,Function.comp_apply]

end

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier
