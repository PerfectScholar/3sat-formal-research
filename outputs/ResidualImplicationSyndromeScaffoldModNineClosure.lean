import ResidualImplicationSyndromeScaffoldModNineProjection

/-! Close the projected affine system under Boolean constants and fixed
differences. Each live change fixes at least one previously unpinned label. -/
namespace CanonicalResidual.ImplicationSyndrome.SharedFrame.LeafMessages.History.Scaffold.Periods.Counting.Nine.Projection.Closure

open Cslib.Logic.PL
open ModNineDense (F)
open Differences (Entry)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch

set_option maxHeartbeats 1900000
set_option maxRecDepth 15500

abbrev Problem := List Nat × ModThreeDense.Input
abbrev Work := Option (Bool × Clause Nat)

def Scoped (labels : List Nat) (pins : Clause Nat) : Prop := ∀ l ∈ pins,l.1 ∈ labels

def Good (p : Problem) : Prop :=
  p.2.width = p.1.length ∧ ModThreeDense.Width p.2.width p.2.rows

def Model (p : Problem) (a : Nat → Bool) : Prop :=
  ModThreeDense.Holds p.2.rows (p.1.map (fromBool ∘ a))

def pinRow (labels : List Nat) (l : Literal Nat) : ModThreeDense.Row :=
  ⟨(Differences.basis labels.length (labels.idxOf l.1)).coeffs,fromBool l.2⟩

def restrict (p : Problem) (known : Clause Nat) : ModThreeDense.Input :=
  ⟨p.2.width,p.2.rows ++ known.map (pinRow p.1)⟩

private theorem pinRow_width (labels : List Nat) (l : Literal Nat) :
    (pinRow labels l).coeffs.length = labels.length := Differences.basis_width _ _

theorem restrict_width {p : Problem} (good : Good p) (known : Clause Nat) :
    ModThreeDense.Width (restrict p known).width (restrict p known).rows := by
  intro r hr
  rcases List.mem_append.mp hr with original | pin
  · exact good.2 r original
  · obtain ⟨l,_,rfl⟩ := List.mem_map.mp pin
    exact (pinRow_width p.1 l).trans good.1.symm

private theorem pinRow_exact {labels : List Nat} {l : Literal Nat} (used : l.1 ∈ labels) (a : Nat → Bool) :
    ModThreeDense.dot (pinRow labels l).coeffs (labels.map (fromBool ∘ a)) = (pinRow labels l).rhs ↔
      a l.1 = l.2 := by
  have pos := List.idxOf_lt_length_of_mem used
  have fit : labels.idxOf l.1 < (labels.map (fromBool ∘ a)).length := by simpa using pos
  have hit := Differences.basis_value (labels.map (fromBool ∘ a)) (labels.idxOf l.1) fit
  have value :
      ModThreeDense.dot (pinRow labels l).coeffs (labels.map (fromBool ∘ a)) = fromBool (a l.1) := by
    simpa [ModThreeDense.value,pinRow,Differences.basis,List.getElem_map,List.getElem_idxOf pos] using hit
  rw [value]
  change fromBool (a l.1) = fromBool l.2 ↔ a l.1 = l.2
  cases a l.1 <;> cases l.2 <;> decide +kernel

theorem restrict_exact {p : Problem} {known : Clause Nat} (support : Scoped p.1 known) {a : Nat → Bool} :
    ModThreeDense.Holds (restrict p known).rows (p.1.map (fromBool ∘ a)) ↔
      Model p a ∧ LeafMessages.Pins known a := by
  unfold Model ModThreeDense.Holds restrict LeafMessages.Pins
  simp only [List.forall_mem_append,List.forall_mem_map]
  exact and_congr_right fun _ => forall_congr' fun l => imp_congr_right fun used => pinRow_exact (support l used) a

def isConstant (e : Entry) : Bool := e.2.coeffs.all (· == 0)
def badConstant (e : Entry) : Bool := isConstant e && e.2.rhs == 1

def constantPin (e : Entry) : Clause Nat :=
  if isConstant e && e.2.rhs != 1 then [(e.1,e.2.rhs == 2)] else []

def readFacts (bs : List Entry) : Option (Clause Nat) :=
  if bs.any badConstant then none else some ((bs.flatMap constantPin ++ Differences.units bs).dedup)

def scan (p : Problem) (known : Clause Nat) : Option (Clause Nat) :=
  (ModThreeDense.Signatures.prepare (restrict p known)).bind fun ps =>
    readFacts (Differences.entries p.1 ps)

private theorem zero_dot (xs a : List F) (zero : ∀ z ∈ xs,z = 0) :
    ModThreeDense.dot xs a = 0 := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih =>
    cases a with
    | nil => rfl
    | cons b bs => simp [ModThreeDense.dot,zero x (by simp),ih _ fun z hz => zero z (by simp [hz])]

private theorem const_eq {e : Entry} {v : Bool} {w : List F}
    (constant : isConstant e = true) (read : ModThreeDense.value e.2 w = fromBool v) :
    fromBool v = -e.2.rhs := by
  have zero (z : F) (hz : z ∈ e.2.coeffs) : z = 0 :=
    beq_iff_eq.mp (List.all_eq_true.mp constant z hz)
  simpa [ModThreeDense.value,zero_dot _ _ zero] using read.symm

private theorem badImpossible : ∀ v : Bool,fromBool v ≠ -(1 : F) := by decide +kernel
private theorem bit_read : ∀ (v : Bool) (r : F),fromBool v = -r → v = (r == 2) := by decide +kernel

theorem scan_sound {p : Problem} (good : Good p) {known : Clause Nat} (scope : Scoped p.1 known)
    {a : Nat → Bool} (model : Model p a) (keep : LeafMessages.Pins known a) :
    ∃ found,scan p known = some found ∧ LeafMessages.Pins found a := by
  let q := restrict p known
  let ps := ModThreeDense.Signatures.trace q.width q.rows
  let bs := Differences.entries p.1 ps
  have holds : ModThreeDense.Holds q.rows (p.1.map (fromBool ∘ a)) := (restrict_exact scope).mpr ⟨model,keep⟩
  have width := restrict_width good known
  have len : q.width = p.1.length := good.1
  have yes : ModThreeDense.decide q = true := (ModThreeDense.decide_exact _).mpr
    ⟨width,_,(List.length_map _).trans len.symm,holds⟩
  have read (e : Entry) (he : e ∈ bs) :
      ModThreeDense.value e.2 (p.1.map (fromBool ∘ a)) = fromBool (a e.1) :=
    Projection.entry_value len width a holds he
  have safe : bs.any badConstant = false := by
    apply Bool.eq_false_iff.mpr
    intro bad
    obtain ⟨e,he,test⟩ := List.any_eq_true.mp bad
    have ⟨constant,rhs⟩ : isConstant e = true ∧ e.2.rhs = 1 := by simpa [badConstant] using test
    exact badImpossible (a e.1) (rhs ▸ const_eq constant (read e he))
  refine ⟨(bs.flatMap constantPin ++ Differences.units bs).dedup,?_,?_⟩
  · change ((ModThreeDense.Signatures.prepare q).bind
      (fun ps => readFacts (Differences.entries p.1 ps))) = _
    have prepared : ModThreeDense.Signatures.prepare q = some ps := by
      rw [ModThreeDense.Signatures.prepare_exact q width,ite_eq_left yes]
    rw [prepared]
    change readFacts bs = _
    simp [readFacts,safe]
  · intro l used
    rcases List.mem_append.mp (List.mem_dedup.mp used) with const | pair
    · obtain ⟨e,he,observed⟩ := List.mem_flatMap.mp const
      unfold constantPin at observed
      split at observed
      · rename_i test
        obtain rfl : l = (e.1,e.2.rhs == 2) := List.mem_singleton.mp observed
        exact bit_read _ _ (const_eq (Bool.and_eq_true_iff.mp test).1 (read e he))
      · simp at observed
    · exact Projection.signature_units_sound len width a holds l pair

private theorem entry_inside {cs : List Nat} {ps : ModThreeDense.Signatures.Trace}
    {e : Entry} (used : e ∈ Differences.entries cs ps) : e.1 ∈ cs := by
  obtain ⟨⟨v,i⟩,hi,rfl⟩ := List.mem_map.mp used
  exact List.mem_iff_getElem?.mpr ⟨i,List.mk_mem_zipIdx_iff_getElem?.mp hi⟩

private theorem clause_inside (cs : List Nat) (ps : ModThreeDense.Signatures.Trace)
    {found : Clause Nat} (h : readFacts (Differences.entries cs ps) = some found) :
    found.Nodup ∧ Scoped cs found := by
  unfold readFacts at h
  split at h
  · simp at h
  · cases h
    refine ⟨List.nodup_dedup _,?_⟩
    intro l used
    rcases List.mem_append.mp (List.mem_dedup.mp used) with const | pair
    · obtain ⟨e,he,seen⟩ := List.mem_flatMap.mp const
      unfold constantPin at seen
      split at seen
      · obtain rfl := List.mem_singleton.mp seen
        exact entry_inside he
      · simp at seen
    · obtain ⟨x,hx,middle⟩ := List.mem_flatMap.mp (List.mem_dedup.mp pair)
      obtain ⟨y,hy,seen⟩ := List.mem_flatMap.mp middle
      by_cases test : (x.2.coeffs == y.2.coeffs && Differences.offset x y != 0) = true
      · simp [Differences.report,test] at seen
        rcases seen with rfl | rfl
        · exact entry_inside hx
        · exact entry_inside hy
      · simp [Differences.report,test] at seen

theorem scan_well {p : Problem} {known found : Clause Nat} (hit : scan p known = some found) :
    found.Nodup ∧ Scoped p.1 found := by
  unfold scan at hit
  cases ready : ModThreeDense.Signatures.prepare (restrict p known) with
  | none => simp [ready] at hit
  | some ps => exact clause_inside p.1 ps (by simpa [ready] using hit)

def fresh (known found : Clause Nat) : Clause Nat := found.filter fun l => !known.contains l

def advance (known : Clause Nat) : Option (Clause Nat) → Work
  | none => none
  | some found =>
    let added := fresh known found
    let next := known ++ added
    if Differences.clash next then none
    else if added.isEmpty then some (false,known) else some (true,next)

def step (p : Problem) : Work → Work
  | some (true,known) => advance known (scan p known)
  | w => w

def Valid (p : Problem) : Work → Prop
  | none => True
  | some (_,pins) => pins.Nodup ∧ Scoped p.1 pins ∧ Differences.clash pins = false

def Preserves (w : Work) (a : Nat → Bool) : Prop :=
  ∃ active pins,w = some (active,pins) ∧ LeafMessages.Pins pins a

private theorem unconflicted (pins : Clause Nat) (safe : Differences.clash pins = false)
    {x y : Literal Nat} (hx : x ∈ pins) (hy : y ∈ pins) (same : x.1 = y.1) : x = y := by
  rcases x with ⟨v,a⟩
  rcases y with ⟨u,b⟩
  change v = u at same
  subst u
  by_cases eq : a = b
  · simp [eq]
  · have opposite : Std.Sat.Literal.negate ((v,a) : Literal Nat) = (v,b) := by
      cases a <;> cases b <;> simp_all [Std.Sat.Literal.negate]
    have yes : Differences.clash pins = true := List.any_eq_true.mpr
      ⟨(v,a),hx,List.contains_iff_mem.mpr (opposite.symm ▸ hy)⟩
    rw [safe] at yes
    contradiction

theorem length_bound {p : Problem} {active : Bool} {pins : Clause Nat} (h : Valid p (some (active,pins))) :
    pins.length ≤ p.1.length := by
  obtain ⟨nd,scope,safe⟩ := h
  let vars := pins.map Prod.fst
  have once : vars.Nodup := nd.map_on fun _ hx _ hy same => unconflicted pins safe hx hy same
  have contained : vars.toFinset ⊆ p.1.toFinset := by
    intro v hv
    obtain ⟨l,used,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    exact List.mem_toFinset.mpr (scope l used)
  calc
    pins.length = vars.toFinset.card := by rw [List.toFinset_card_of_nodup once,List.length_map]
    _ ≤ p.1.toFinset.card := Finset.card_le_card contained
    _ ≤ p.1.length := List.toFinset_card_le _

private theorem joined_well {p : Problem} {known found : Clause Nat} (nd : known.Nodup)
    (scope : Scoped p.1 known) (read : scan p known = some found) :
    (known ++ fresh known found).Nodup ∧ Scoped p.1 (known ++ fresh known found) := by
  obtain ⟨newNd,newScope⟩ := scan_well read
  constructor
  · apply List.nodup_append.mpr
    refine ⟨nd,newNd.filter _,fun a ha b hb => ?_⟩
    have away : b ∉ known := by simpa [fresh] using (List.mem_filter.mp hb).2
    rintro rfl
    exact away ha
  · intro l used
    exact (List.mem_append.mp used).elim (scope l) (fun h => newScope l (List.mem_filter.mp h).1)

theorem step_valid (p : Problem) {w : Work} (valid : Valid p w) : Valid p (step p w) := by
  rcases w with _ | ⟨active,pins⟩
  · trivial
  · cases active
    · exact valid
    · obtain ⟨nd,scope,safe⟩ := valid
      change Valid p (advance pins (scan p pins))
      cases look : scan p pins with
      | none => trivial
      | some found =>
        dsimp only [advance]
        split
        · trivial
        · rename_i noClash
          split
          · exact ⟨nd,scope,safe⟩
          · obtain ⟨joined,inside⟩ := joined_well nd scope look
            exact ⟨joined,inside,Bool.eq_false_iff.mpr noClash⟩

theorem step_preserves {p : Problem} (good : Good p) {w : Work} (valid : Valid p w)
    {a : Nat → Bool} (model : Model p a) (before : Preserves w a) : Preserves (step p w) a := by
  obtain ⟨active,pins,rfl,pinned⟩ := before
  cases active
  · exact ⟨false,pins,rfl,pinned⟩
  · obtain ⟨found,seen,holds⟩ := scan_sound good valid.2.1 model pinned
    have joined : LeafMessages.Pins (pins ++ fresh pins found) a := by
      intro l hit
      exact (List.mem_append.mp hit).elim (pinned l) (fun h => holds l (List.mem_filter.mp h).1)
    have dead : Differences.clash (pins ++ fresh pins found) = false :=
      Bool.eq_false_iff.mpr fun test => Differences.clash_sound test a joined
    have current :
        step p (some (true,pins)) =
          (if (fresh pins found).isEmpty then some (false,pins) else some (true,pins ++ fresh pins found)) := by
      simp [step,advance,seen,dead]
    by_cases nothing : (fresh pins found).isEmpty = true
    · exact ⟨false,pins,by simp [current,nothing],pinned⟩
    · exact ⟨true,pins ++ fresh pins found,by simp [current,nothing],joined⟩

def potential (p : Problem) : Work → Nat
  | some (true,pins) => p.1.length+1-pins.length
  | _ => 0

private theorem potential_zero {p : Problem} {w : Work} (valid : Valid p w) (zero : potential p w = 0) :
    step p w = w := by
  rcases w with _ | ⟨active,pins⟩
  · rfl
  · cases active
    · rfl
    · have le := length_bound valid
      change p.1.length + 1 - pins.length = 0 at zero
      omega

private theorem potential_step (p : Problem) {w : Work} (valid : Valid p w) :
    potential p (step p w) ≤ potential p w - 1 := by
  rcases w with _ | ⟨active,pins⟩
  · rfl
  · cases active
    · rfl
    · change potential p (advance pins (scan p pins)) ≤ p.1.length+1-pins.length-1
      cases look : scan p pins with
      | none => exact Nat.zero_le _
      | some found =>
        dsimp only [advance]
        split
        · exact Nat.zero_le _
        · split
          · exact Nat.zero_le _
          · rename_i more
            have nonempty : 0 < (fresh pins found).length := by
              cases h : fresh pins found with
              | nil => simp [h] at more
              | cons l ls => simp
            change p.1.length+1-(pins ++ fresh pins found).length ≤ _
            rw [List.length_append]
            omega

private theorem iterate_valid (p : Problem) (n : Nat) {w : Work} (valid : Valid p w) :
    Valid p ((step p)^[n] w) := by
  induction n generalizing w with
  | zero => exact valid
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    exact ih (step_valid p valid)

private theorem iterate_potential (p : Problem) (n : Nat) {w : Work} (valid : Valid p w) :
    potential p ((step p)^[n] w) ≤ potential p w - n := by
  induction n generalizing w with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    have after := ih (step_valid p valid)
    have decrease := potential_step p valid
    omega

private theorem iterate_preserves {p : Problem} (good : Good p) (n : Nat) {w : Work}
    (valid : Valid p w) {a : Nat → Bool} (model : Model p a) (before : Preserves w a) :
    Preserves ((step p)^[n] w) a := by
  induction n generalizing w with
  | zero => exact before
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    exact ih (step_valid p valid) (step_preserves good valid model before)

def close (p : Problem) : Work := (step p)^[p.1.length+1] (some (true,[]))

private theorem initial_valid (p : Problem) : Valid p (some (true,[])) :=
  ⟨by simp,by simp [Scoped],rfl⟩

theorem close_valid (p : Problem) : Valid p (close p) := iterate_valid p _ (initial_valid p)

theorem close_terminal (p : Problem) : potential p (close p) = 0 := by
  have bound := iterate_potential p (p.1.length+1) (initial_valid p)
  change potential p (close p) ≤ p.1.length+1-0-(p.1.length+1) at bound
  omega

theorem close_fixed (p : Problem) : step p (close p) = close p :=
  potential_zero (close_valid p) (close_terminal p)

theorem close_sound {p : Problem} (good : Good p) {a : Nat → Bool} (model : Model p a) :
    Preserves (close p) a :=
  iterate_preserves good _ (initial_valid p) model ⟨true,[],rfl,by simp [LeafMessages.Pins]⟩

private def Settled (p : Problem) : Work → Prop
  | some (false,known) => ∃ found,scan p known = some found ∧ found ⊆ known
  | _ => True

private theorem settled_step (p : Problem) {w : Work} (before : Settled p w) :
    Settled p (step p w) := by
  rcases w with _ | ⟨active,known⟩
  · trivial
  · cases active
    · exact before
    · change Settled p (advance known (scan p known))
      cases look : scan p known with
      | none => trivial
      | some found =>
        dsimp only [advance]
        split
        · trivial
        · split
          · rename_i empty
            refine ⟨found,look,?_⟩
            intro l used
            by_contra away
            have inFresh : l ∈ fresh known found :=
              List.mem_filter.mpr ⟨used,by simp [away]⟩
            simp [List.isEmpty_iff.mp empty] at inFresh
          · trivial

private theorem settled_iterate (p : Problem) (n : Nat) {w : Work} (before : Settled p w) :
    Settled p ((step p)^[n] w) := by
  induction n generalizing w with
  | zero => exact before
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    exact ih (settled_step p before)

theorem close_saturated {p : Problem} {status : Bool} {known : Clause Nat}
    (hit : close p = some (status,known)) :
    status = false ∧ ∃ found,scan p known = some found ∧ found ⊆ known := by
  have terminal := close_terminal p
  have valid := close_valid p
  rw [hit] at terminal valid
  cases status
  · have result : Settled p (close p) := settled_iterate p _ (by trivial)
    rw [hit] at result
    exact ⟨rfl,result⟩
  · have size := length_bound valid
    change p.1.length + 1 - known.length = 0 at terminal
    omega

def prepare (f : CNF Nat) : Option Problem :=
  let ts := recover f
  (ModNineDense.Projection.project (compile9 ts)).map fun q => (columns ts,q)

def learn (f : CNF Nat) : Option (Clause Nat) :=
  (prepare f).bind fun p => (close p).map Prod.snd

theorem learn_sound {f : CNF Nat} {a : Nat → Bool} (model : f.eval a = true) :
    ∃ pins,learn f = some pins ∧ LeafMessages.Pins pins a := by
  obtain ⟨q,projected,holds⟩ := Projection.boolean_projects model
  let p : Problem := (columns (recover f),q)
  have good : Good p := ModNineDense.Projection.project_width (compileWidth (recover f)) projected
  obtain ⟨active,pins,done,valid⟩ := close_sound good holds
  refine ⟨pins,?_,valid⟩
  have ready : prepare f = some p := by simp [prepare,projected,p]
  simp [learn,ready,done]

theorem augment_exact {f : CNF Nat} {pins : Clause Nat} (known : learn f = some pins) :
    (f ++ ProjectedPins.units pins).Satisfiable ↔ f.Satisfiable := by
  apply exists_congr
  intro a
  rw [CNF.eval_append,Bool.and_eq_true,ProjectedPins.units_exact]
  refine ⟨And.left,fun model => ⟨model,?_⟩⟩
  obtain ⟨actual,learned,held⟩ := learn_sound model
  have eq := (Option.some.inj (known.symm.trans learned))
  exact eq.symm ▸ held

def finish (k cap : Nat) (f : CNF Nat) (pins : Clause Nat) : Option Bool :=
  if pins.isEmpty then Projection.decideCNF k cap f
  else (Projection.decideCNF k cap (f ++ ProjectedPins.units pins)).orElse fun _ =>
    Projection.decideCNF k cap f

def decideCNF (k cap : Nat) (f : CNF Nat) : Option Bool := (learn f).elim (some false) (finish k cap f)

theorem decideCNF_exact {k cap : Nat} {f : CNF Nat} {b : Bool}
    (answer : decideCNF k cap f = some b) : b = true ↔ f.Satisfiable := by
  cases seen : learn f with
  | none =>
    have eq : false = b := by simpa [decideCNF,seen] using answer
    subst b
    exact iff_of_false Bool.false_ne_true fun ⟨a,h⟩ => by
      obtain ⟨pins,hit,_⟩ := learn_sound h
      simp [seen] at hit
  | some pins =>
    by_cases empty : pins.isEmpty = true
    · exact Projection.decideCNF_exact (by simpa [decideCNF,seen,finish,empty] using answer)
    · cases next : Projection.decideCNF k cap (f ++ ProjectedPins.units pins) with
      | none => exact Projection.decideCNF_exact (by simpa [decideCNF,seen,finish,empty,next] using answer)
      | some v =>
        have eq : v = b := by simpa [decideCNF,seen,finish,empty,next] using answer
        subst b
        exact (Projection.decideCNF_exact next).trans (augment_exact seen)

theorem decideCNF_retains {k cap : Nat} {f : CNF Nat} {b : Bool} (old : Projection.decideCNF k cap f = some b) :
    decideCNF k cap f = some b := by
  cases seen : learn f with
  | none =>
    have eq : b = false := by
      apply Bool.eq_false_iff.mpr
      intro truth
      obtain ⟨a,model⟩ := (Projection.decideCNF_exact old).mp truth
      obtain ⟨pins,hit,_⟩ := learn_sound model
      simp [seen] at hit
    simp [decideCNF,seen,eq]
  | some pins =>
    by_cases empty : pins.isEmpty = true
    · simpa [decideCNF,seen,finish,empty] using old
    · cases next : Projection.decideCNF k cap (f ++ ProjectedPins.units pins) with
      | none => simpa [decideCNF,seen,finish,empty,next] using old
      | some v =>
        have eq : v = b := Bool.eq_iff_iff.mpr (((Projection.decideCNF_exact next).trans
          (augment_exact seen)).trans (Projection.decideCNF_exact old).symm)
        simp [decideCNF,seen,finish,empty,next,eq]

end CanonicalResidual.ImplicationSyndrome.SharedFrame.LeafMessages.History.Scaffold.Periods.Counting.Nine.Projection.Closure
