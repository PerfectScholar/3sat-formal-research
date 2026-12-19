import ResidualColourNeighbourhoodBoundaryNAEFanoSigns

namespace CanonicalResidual.NAE.LowOccurrence.NeutralWires.LinearWires.FanoBoundary

open Cslib.Logic.PL Cslib.Complexity
open FanoSigns (Ports Interior Signs)

set_option maxRecDepth 19000
set_option maxHeartbeats 6000000

abbrev Site := FanoContract.Site
abbrev Packet := Site × List Bool
abbrev RowKey := Nat × Nat × Nat

def ports (s : Site) : List Nat := [s.1.1,s.1.2.1,s.1.2.2]
def portName (s : Site) (p : Nat) : Nat := (ports s).getD p 0
def privateName (s : Site) (i : Nat) : Nat := (FanoContract.privateNames s).getD i 0
def keys : List RowKey := FanoSigns.edges.map (fun (p,u,v) => (p.val,u.val,v.val))

/-- Offsets follow the incidence order of the two rows through each port. -/
def flagIndex (p i : Nat) : Nat :=
  4*p + (if p == 1 then ([0,2,1,3] : List Nat).getD i 0
         else if p == 2 then ([0,2,3,1] : List Nat).getD i 0 else i)

def flagAt (bits : List Bool) (p i : Nat) : Bool := bits.getD (flagIndex p i) false
def signs (bits : List Bool) : Signs := fun p i => flagAt bits p.val i.val
def parityOffset (bits : List Bool) (p : Nat) : Bool := flagAt bits p 0 ^^ flagAt bits 0 0
def syndromePositions : List (Nat × Nat) := [(1,1),(1,2),(1,3),(2,1),(2,2),(2,3)]

def nonzero (bits : List Bool) : Bool :=
  syndromePositions.any (fun (p,i) => (flagAt bits p i ^^ parityOffset bits p) ^^ flagAt bits 0 i)

theorem syndrome_exact (bits : List Bool) : nonzero bits = FanoSigns.hasSyndrome (signs bits) := by rfl

def rowNames (s : Site) (e : RowKey) : RowKey :=
  (portName s e.1,privateName s e.2.1,privateName s e.2.2)

def row (p : Packet) (e : RowKey) : Row :=
  let (x,u,v) := rowNames p.1 e
  [(x,true),(u,!(flagAt p.2 e.1 e.2.1)),(v,!(flagAt p.2 e.1 e.2.2))]

def body (p : Packet) : Formula := keys.map (row p)

def boundary (p : Packet) : Formula :=
  if nonzero p.2 then []
  else [[(p.1.1.1,true),(p.1.1.2.1,parityOffset p.2 1)],
        [(p.1.1.1,true),(p.1.1.2.2,parityOffset p.2 2)]]

def portValues (s : Site) (a : Nat → Bool) : Ports := fun p => a (portName s p.val)
def innerValues (s : Site) (a : Nat → Bool) : Interior := fun i => a (privateName s i.val)

private theorem mix_row (a : Nat → Bool) (x u v : Nat) (su sv : Bool) :
    Mix a [(x,true),(u,!su),(v,!sv)] ↔
      ((a x != (a u ^^ su)) || (a x != (a v ^^ sv))) = true := by
  cases ax : a x <;> cases au : a u <;> cases av : a v <;> cases su <;> cases sv <;>
    simp [Mix,Clause.eval_cons,Literal.eval,ax,au,av]

theorem body_exact (p : Packet) (a : Nat → Bool) :
    (body p).evalNAE a = FanoSigns.fit (signs p.2) (portValues p.1 a) (innerValues p.1 a) := by
  apply Bool.eq_iff_iff.mpr
  simp only [models_iff,body,keys,FanoSigns.fit,List.forall_mem_map,List.all_eq_true]
  apply forall_congr'
  intro e
  apply forall_congr'
  intro _
  rcases e with ⟨i,u,v⟩
  exact mix_row a _ _ _ _ _

private theorem mix_pair (a : Nat → Bool) (x y : Nat) (shift : Bool) :
    Mix a [(x,true),(y,shift)] ↔ a x = (a y ^^ shift) := by
  cases ax : a x <;> cases ay : a y <;> cases shift <;>
    simp [Mix,Clause.eval_cons,Literal.eval,ax,ay]

theorem boundary_exact (p : Packet) (a : Nat → Bool) :
    (boundary p).evalNAE a = true ↔
      ∃ b : Interior, FanoSigns.fit (signs p.2) (portValues p.1 a) b = true := by
  rw [FanoSigns.projection,← syndrome_exact p.2]
  cases bit : nonzero p.2 with
  | true => simp [boundary,bit,CNF.evalNAE]
  | false =>
    simp only [boundary,bit,Bool.false_eq_true,↓reduceIte,false_or,models_iff,List.mem_cons,
      List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq,mix_pair]
    simp [FanoSigns.portCoordinates,FanoSigns.portShift,signs,parityOffset,portValues,portName,ports]

def scopeSafe (s : Site) : Bool :=
  ((FanoContract.privateNames s).dedup.length == 4) &&
    (ports s).all (fun x => !(FanoContract.privateNames s).contains x)

def extend (s : Site) (a : Nat → Bool) (b : Interior) (x : Nat) : Bool :=
  if x == s.2.1 then b 0 else if x == s.2.2.1 then b 1
  else if x == s.2.2.2.1 then b 2 else if x == s.2.2.2.2 then b 3 else a x

theorem extend_outside (s : Site) (a : Nat → Bool) (b : Interior) {x : Nat}
    (outside : x ∉ FanoContract.privateNames s) : extend s a b x = a x := by
  simp only [FanoContract.privateNames,List.mem_cons,List.not_mem_nil,or_false,not_or] at outside
  simp [extend,beq_iff_eq,outside.1,outside.2.1,outside.2.2.1,outside.2.2.2]

theorem ports_extend {s : Site} (safe : scopeSafe s = true) (a : Nat → Bool) (b : Interior) :
    portValues s (extend s a b) = portValues s a := by
  funext p
  have used : portName s p.val ∈ ports s := by fin_cases p <;> simp [portName,ports]
  apply extend_outside
  simpa using List.all_eq_true.mp (Bool.and_eq_true_iff.mp safe).2 _ used

theorem inner_extend {s : Site} (safe : scopeSafe s = true) (a : Nat → Bool) (b : Interior) :
    innerValues s (extend s a b) = b := by
  have size : (FanoContract.privateNames s).dedup.length = (FanoContract.privateNames s).length := by
    simpa [FanoContract.privateNames] using beq_iff_eq.mp (Bool.and_eq_true_iff.mp safe).1
  have unique : (FanoContract.privateNames s).Nodup :=
    (List.dedup_sublist _ |>.eq_of_length size) ▸ List.nodup_dedup _
  simp only [FanoContract.privateNames,List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at unique
  obtain ⟨⟨h01,h02,h03⟩,⟨h12,h13⟩,h23,_⟩ := unique
  funext i
  fin_cases i <;> simp [innerValues,extend,privateName,FanoContract.privateNames,beq_iff_eq,
    Ne.symm h01,Ne.symm h02,Ne.symm h03,Ne.symm h12,Ne.symm h13,Ne.symm h23]

def ready (f : Formula) (p : Packet) : Bool :=
  scopeSafe p.1 && (body p).all (Quotient.hasMatch f) &&
    f.all (fun r => !FanoContract.touches p.1 r || Quotient.hasMatch (body p) r)

def contract (f : Formula) (p : Packet) : Formula := boundary p ++ FanoContract.outside f p.1

private theorem split_eval {f : Formula} {p : Packet} {a : Nat → Bool} (ok : ready f p = true) :
    f.evalNAE a = true ↔ (body p).evalNAE a = true ∧ (FanoContract.outside f p.1).evalNAE a = true := by
  have ⟨checks,cover⟩ := Bool.and_eq_true_iff.mp ok
  have sources := (Bool.and_eq_true_iff.mp checks).2
  constructor
  · intro model
    exact ⟨(models_iff ..).mpr (fun r used => Quotient.matches_mix (List.all_eq_true.mp sources r used) model),
      (models_iff ..).mpr (fun r used => (models_iff ..).mp model r (List.mem_filter.mp used).1)⟩
  · rintro ⟨localModel,outer⟩
    apply (models_iff ..).mpr
    intro r used
    cases here : FanoContract.touches p.1 r with
    | false => exact (models_iff ..).mp outer _ (List.mem_filter.mpr ⟨used,by simp [here]⟩)
    | true => exact Quotient.matches_mix (by simpa [here] using List.all_eq_true.mp cover r used) localModel

private theorem internal_absent {f : Formula} {s : Site} {x : Nat} (used : x ∈ (FanoContract.outside f s).vars) :
    x ∉ FanoContract.privateNames s := by
  obtain ⟨r,listed,b,lit⟩ := CNF.mem_vars.mp used
  intro bad
  have present : FanoContract.touches s r = true := List.any_eq_true.mpr
    ⟨(x,b),lit,List.contains_iff_mem.mpr bad⟩
  have removed := (List.mem_filter.mp listed).2
  simp [present] at removed

private theorem append_nae (f g : Formula) (a : Nat → Bool) :
    (f ++ g).evalNAE a = (f.evalNAE a && g.evalNAE a) := by
  simp only [CNF.evalNAE,CNF.eval_append]
  ac_rfl

theorem contract_projects {f : Formula} {p : Packet} (ok : ready f p = true) (a : Nat → Bool) :
    (contract f p).evalNAE a = true ↔
      ∃ b : Nat → Bool, (∀ x ∉ FanoContract.privateNames p.1, b x = a x) ∧ f.evalNAE b = true := by
  have safe := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1
  simp only [contract,append_nae,Bool.and_eq_true,boundary_exact]
  constructor
  · rintro ⟨⟨localModel,fit⟩,outer⟩
    refine ⟨extend p.1 a localModel,fun _ outside => extend_outside _ _ _ outside,(split_eval ok).mpr ⟨?_,?_⟩⟩
    · rw [body_exact,ports_extend safe,inner_extend safe]
      exact fit
    · exact (CNF.evalNAE_congr (fun _ used => extend_outside _ _ _ (internal_absent used))).trans outer
  · rintro ⟨b,agrees,original⟩
    have ⟨model,outer⟩ := (split_eval ok).mp original
    have onPorts : portValues p.1 b = portValues p.1 a := by
      funext i
      have used : portName p.1 i.val ∈ ports p.1 := by fin_cases i <;> simp [portName,ports]
      have safe' := List.all_eq_true.mp (Bool.and_eq_true_iff.mp safe).2 _ used
      exact agrees _ (by simpa using safe')
    rw [body_exact,onPorts] at model
    exact ⟨⟨innerValues p.1 b,model⟩,
      (CNF.evalNAE_congr (fun x used => (agrees x (internal_absent used)).symm)).trans outer⟩

theorem contract_sat {f : Formula} {p : Packet} (ok : ready f p = true) :
    (contract f p).NAESatisfiable ↔ f.NAESatisfiable := by
  constructor
  · rintro ⟨a,model⟩
    obtain ⟨b,_,out⟩ := (contract_projects ok a).mp model
    exact ⟨b,out⟩
  · rintro ⟨a,model⟩
    exact ⟨a,(contract_projects ok a).mpr ⟨a,fun _ _ => rfl,model⟩⟩

#print axioms syndrome_exact
#print axioms body_exact
#print axioms boundary_exact
#print axioms contract_projects
#print axioms contract_sat

end CanonicalResidual.NAE.LowOccurrence.NeutralWires.LinearWires.FanoBoundary
