import ResidualColourNeighbourhoodBoundaryNAEFourBoundaryAffineJointMixedObstruction

namespace CanonicalResidual.NAE.LowOccurrence.NeutralWires.FourBoundary.Affine.Joint.Mixed.Aux

open Cslib.Logic.PL Cslib.Complexity

set_option maxRecDepth 22000
set_option maxHeartbeats 12500000

inductive Partner where
  | second | third | fourth
deriving DecidableEq

/-- Distinct relative phases of the same parity agree on exactly one coordinate. -/
def partner (pivot rejected : Phase) : Partner :=
  if pivot.1 == rejected.1 then .second
  else if pivot.2.1 == rejected.2.1 then .third else .fourth

def front (p : Pins) (u : Nat) (i : Partner) (b : Phase) : Row :=
  match i with
  | .second => [(p.1,false),(p.2.1,b.1),(u,false)]
  | .third => [(p.1,false),(p.2.2.1,b.2.1),(u,false)]
  | .fourth => [(p.1,false),(p.2.2.2,b.2.2),(u,false)]

def back (p : Pins) (u : Nat) (i : Partner) (b : Phase) : Row :=
  match i with
  | .second => [(p.2.2.1,b.2.1),(p.2.2.2,b.2.2),(u,true)]
  | .third => [(p.2.1,b.1),(p.2.2.2,b.2.2),(u,true)]
  | .fourth => [(p.2.1,b.1),(p.2.2.1,b.2.1),(u,true)]

def firstOK (i : Partner) (b x : Phase) (aux : Bool) : Bool :=
  match i with
  | .second => (b.1 ^^ x.1) || aux
  | .third => (b.2.1 ^^ x.2.1) || aux
  | .fourth => (b.2.2 ^^ x.2.2) || aux

def permitsPair (a b aux : Bool) : Bool := (a ^^ b) || (a == aux)

def backOK (i : Partner) (b x : Phase) (aux : Bool) : Bool :=
  match i with
  | .second => permitsPair (b.2.1 ^^ x.2.1) (b.2.2 ^^ x.2.2) aux
  | .third => permitsPair (b.1 ^^ x.1) (b.2.2 ^^ x.2.2) aux
  | .fourth => permitsPair (b.1 ^^ x.1) (b.2.1 ^^ x.2.1) aux

theorem front_exact (p : Pins) (u : Nat) (i : Partner) (b : Phase) (a : Nat → Bool) :
    Mix a (front p u i b) ↔ firstOK i b (phase p a) (a u ^^ a p.1) = true := by
  obtain ⟨x,y,z⟩ := b
  cases i <;> cases x <;> cases y <;> cases z <;>
    cases ha : a p.1 <;> cases hb : a p.2.1 <;> cases hc : a p.2.2.1 <;> cases hd : a p.2.2.2 <;>
    cases hu : a u <;> simp [Mix,front,firstOK,phase,Literal.eval,Clause.eval_cons,ha,hb,hc,hd,hu]

theorem back_exact (p : Pins) (u : Nat) (i : Partner) (b : Phase) (a : Nat → Bool) :
    Mix a (back p u i b) ↔ backOK i b (phase p a) (a u ^^ a p.1) = true := by
  obtain ⟨x,y,z⟩ := b
  cases i <;> cases x <;> cases y <;> cases z <;>
    cases ha : a p.1 <;> cases hb : a p.2.1 <;> cases hc : a p.2.2.1 <;> cases hd : a p.2.2.2 <;>
    cases hu : a u <;> simp [Mix,back,backOK,permitsPair,phase,Literal.eval,Clause.eval_cons,ha,hb,hc,hd,hu]

def compatible (pivot b : Phase) : Bool := (evenPhase b == evenPhase pivot) && (b != pivot)

/-- With a permitted boundary phase, a back row that forces zero is compatible with
both rows of every rejected phase. The matching-coordinate choice makes the shared
signs agree between back rows and disagree across opposite rows. -/
private def pairCheck (pivot b c x : Phase) : Bool :=
  if compatible pivot b && compatible pivot c && (x != b) &&
      !(backOK (partner pivot b) b x true) then
    firstOK (partner pivot c) c x false && backOK (partner pivot c) c x false
  else true

private theorem allPairChecks :
    phases.all (fun p => phases.all (fun b => phases.all (fun c => phases.all (pairCheck p b c)))) = true := by
  decide +kernel

/-- Once one back row forces the private bit to zero, all other rows allow it on a permitted phase. -/
theorem zero_conflict_free {pivot b c x : Phase}
    (hb : compatible pivot b = true) (hc : compatible pivot c = true)
    (outside : x ≠ b) (forceZero : backOK (partner pivot b) b x true = false) :
    firstOK (partner pivot c) c x false = true ∧ backOK (partner pivot c) c x false = true := by
  have scan := List.all_eq_true.mp
    (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp allPairChecks _ (mem_phases pivot))
      _ (mem_phases b)) _ (mem_phases c)) _ (mem_phases x)
  simpa [pairCheck,hb,hc,outside,forceZero] using scan

theorem forbidden_pair (i : Partner) (b : Phase) (aux : Bool) :
    ¬ (firstOK i b b aux = true ∧ backOK i b b aux = true) := by
  cases i <;> cases aux <;> simp [firstOK,backOK,permitsPair]

theorem true_first (i : Partner) (b x : Phase) : firstOK i b x true = true := by
  cases i <;> simp [firstOK]

def emit (p : Pins) (u : Nat) (pivot : Phase) (rejects : List Phase) : Formula :=
  (rejects.map fun b => front p u (partner pivot b) b) ++
  (rejects.map fun b => back p u (partner pivot b) b)

theorem emit_holds (p : Pins) (u : Nat) (pivot : Phase) (rejects : List Phase) (a : Nat → Bool) :
    (emit p u pivot rejects).evalNAE a = true ↔
      (∀ b ∈ rejects, firstOK (partner pivot b) b (phase p a) (a u ^^ a p.1) = true) ∧
      (∀ b ∈ rejects, backOK (partner pivot b) b (phase p a) (a u ^^ a p.1) = true) := by
  simp only [models_iff,emit,List.forall_mem_append,List.forall_mem_map,front_exact,back_exact]

def fill (a : Nat → Bool) (u : Nat) (bit : Bool) (x : Nat) : Bool :=
  if x = u then bit else a x

theorem phase_fill {p : Pins} {u : Nat} (off : u ∉ pinNames p) (a : Nat → Bool) (bit : Bool) :
    phase p (fill a u bit) = phase p a := by
  have each (x : Nat) (pin : x ∈ pinNames p) : x ≠ u := fun same => off (same ▸ pin)
  simp [phase,fill,each p.1 (by simp [pinNames]),each p.2.1 (by simp [pinNames]),
    each p.2.2.1 (by simp [pinNames]),each p.2.2.2 (by simp [pinNames])]

theorem aux_relative {p : Pins} {u : Nat} (off : u ∉ pinNames p) (a : Nat → Bool) (bit : Bool) :
    (fill a u (bit ^^ a p.1) u ^^ fill a u (bit ^^ a p.1) p.1) = bit := by
  have ne : p.1 ≠ u := fun same => off (same ▸ (show p.1 ∈ pinNames p by simp [pinNames]))
  cases h : a p.1 <;> cases bit <;> simp [fill,ne,h]

theorem emit_exact {p : Pins} {u : Nat} (off : u ∉ pinNames p) {pivot : Phase} {rejects : List Phase}
    (same : ∀ b ∈ rejects, compatible pivot b = true) (a : Nat → Bool) :
    (∃ bit, (emit p u pivot rejects).evalNAE (fill a u bit) = true) ↔ phase p a ∉ rejects := by
  constructor
  · rintro ⟨bit,good⟩ rejected
    obtain ⟨first,second⟩ := (emit_holds ..).mp good
    rw [phase_fill off] at first second
    exact forbidden_pair _ _ _ ⟨first _ rejected,second _ rejected⟩
  · intro allowed
    by_cases positive : ∀ b ∈ rejects, backOK (partner pivot b) b (phase p a) true = true
    · refine ⟨true ^^ a p.1,(emit_holds ..).mpr ?_⟩
      rw [phase_fill off,aux_relative off]
      exact ⟨fun b _ => true_first _ b _,positive⟩
    · push Not at positive
      obtain ⟨b,hb,force⟩ := positive
      have out : phase p a ≠ b := fun eq => allowed (eq ▸ hb)
      have ready (c : Phase) (hc : c ∈ rejects) :=
        zero_conflict_free (same b hb) (same c hc) out (Bool.eq_false_of_not_eq_true force)
      refine ⟨false ^^ a p.1,(emit_holds ..).mpr ?_⟩
      rw [phase_fill off,aux_relative off]
      exact ⟨fun c hc => (ready c hc).1,fun c hc => (ready c hc).2⟩

theorem emit_support {p : Pins} {u : Nat} {pivot : Phase} {rejects : List Phase} {r : Row}
    (used : r ∈ emit p u pivot rejects) : r.length = 3 ∧ r.map Prod.fst ⊆ u :: pinNames p := by
  rcases List.mem_append.mp used with first | second
  · obtain ⟨b,_,rfl⟩ := List.mem_map.mp first
    cases partner pivot b <;> simp [front,pinNames,List.cons_subset]
  · obtain ⟨b,_,rfl⟩ := List.mem_map.mp second
    cases partner pivot b <;> simp [back,pinNames,List.cons_subset]

def pivotFor (rel : List Phase) : Option Phase :=
  (missing rel).head?.bind (fun first => phases.find? (fun q => rel.contains q && (evenPhase q == evenPhase first)))

theorem same_missing_parity {rel : List Phase} (one : evenMissing rel = [] ∨ oddMissing rel = [])
    {b c : Phase} (hb : b ∈ missing rel) (hc : c ∈ missing rel) :
    evenPhase b = evenPhase c := by
  rcases one with ev | od
  · have odd {x : Phase} (hx : x ∈ missing rel) : evenPhase x = false := by
      cases eq : evenPhase x
      · rfl
      · have hit : x ∈ evenMissing rel := List.mem_filter.mpr ⟨hx,eq⟩
        simp [ev] at hit
    exact (odd hb).trans (odd hc).symm
  · have even {x : Phase} (hx : x ∈ missing rel) : evenPhase x = true := by
      cases eq : evenPhase x
      · have hit : x ∈ oddMissing rel := List.mem_filter.mpr ⟨hx,by simp [eq]⟩
        simp [od] at hit
      · rfl
    exact (even hb).trans (even hc).symm

theorem refused_missing {p : Pins} {rel : List Phase} (fail : Mixed.encode p rel = none) :
    decode rel = none ∧ (evenMissing rel = [] ∨ oddMissing rel = []) ∧ missing rel ≠ [] := by
  have decoded : decode rel = none := by
    cases h : decode rel with
    | none => rfl
    | some rows => simp [Mixed.encode,h] at fail
  have one : evenMissing rel = [] ∨ oddMissing rel = [] := by
    by_contra! neither
    obtain ⟨s,hit⟩ := Mixed.encode_complete_of_two_parities p rel neither.1 neither.2
    simp [fail] at hit
  refine ⟨decoded,one,fun empty => ?_⟩
  have all (b : Phase) : b ∈ rel := by
    by_contra rejected
    have hit : b ∈ missing rel := mem_missing.mpr rejected
    simp [empty] at hit
  obtain ⟨rows,hit⟩ := decode_complete rel [] (fun b => by simpa [permitsAll] using all b)
  simp [decoded] at hit

theorem pivot_available {p : Pins} {rel : List Phase} (fail : Mixed.encode p rel = none) :
    ∃ q, pivotFor rel = some q := by
  obtain ⟨decoded,one,nonempty⟩ := refused_missing fail
  cases miss : missing rel with
  | nil => exact (nonempty miss).elim
  | cons first rest =>
    let good := fun q => rel.contains q && (evenPhase q == evenPhase first)
    cases hit : phases.find? good with
    | some q =>
      refine ⟨q,?_⟩
      rw [pivotFor,miss]
      exact hit
    | none =>
      have firstSeen : first ∈ missing rel := by simp [miss]
      have keep (q : Phase) : q ∈ rel ↔ evenPhase q ≠ evenPhase first := by
        constructor
        · intro yes parity
          have bad := List.find?_eq_none.mp hit q (mem_phases q)
          simp [good,yes,parity] at bad
        · intro diff
          by_contra absent
          exact diff (same_missing_parity one (mem_missing.mpr absent) firstSeen)
      have affine (q : Phase) :
          permitsAll [((true,true,true),evenPhase first)] q = true ↔ q ∈ rel := by
        rw [keep q]
        cases hx : evenPhase q <;> cases hy : evenPhase first <;>
          simp_all [permitsAll,accepts,scalar,evenPhase]
      obtain ⟨rows,found⟩ := decode_complete rel _ affine
      simp [decoded] at found

theorem pivot_valid {p : Pins} {rel : List Phase} (fail : Mixed.encode p rel = none)
    {q : Phase} (chosen : pivotFor rel = some q) :
    ∀ b ∈ missing rel, compatible q b = true := by
  intro b out
  cases miss : missing rel with
  | nil => simp [miss] at out
  | cons first rest =>
    have picks : phases.find? (fun q => rel.contains q && (evenPhase q == evenPhase first)) = some q := by
      simpa [pivotFor,miss] using chosen
    have props : (rel.contains q && (evenPhase q == evenPhase first)) = true := List.find?_some (p := fun x : Phase => rel.contains x && (evenPhase x == evenPhase first)) picks
    have checked : q ∈ rel ∧ evenPhase q = evenPhase first := by simpa using props
    obtain ⟨qmem,parity⟩ := checked
    have bparity := same_missing_parity (refused_missing fail).2.1 out (show first ∈ missing rel by simp [miss])
    have different : b ≠ q := fun eq => (mem_missing.mp out) (eq ▸ qmem)
    simp [compatible,parity,bparity,different]

theorem compatible_length {pivot : Phase} {rel : List Phase}
    (all : ∀ b ∈ missing rel, compatible pivot b = true) : (missing rel).length ≤ 3 := by
  have distinct : (missing rel).Nodup := List.Nodup.filter _ (by decide : phases.Nodup)
  have sub : missing rel ⊆ phases.filter (compatible pivot) :=
    fun b used => List.mem_filter.mpr ⟨mem_phases b,all b used⟩
  have exactSize : (phases.filter (compatible pivot)).length = 3 := by
    obtain ⟨x,y,z⟩ := pivot
    cases x <;> cases y <;> cases z <;> decide +kernel
  exact (distinct.length_le_of_subset sub).trans_eq exactSize

def encode (p : Pins) (u : Nat) (rel : List Phase) : Option Board :=
  (Mixed.encode p rel).orElse (fun _ => (pivotFor rel).map (fun q => ([],emit p u q (missing rel))))

theorem encode_complete (p : Pins) (u : Nat) (rel : List Phase) : ∃ code, encode p u rel = some code := by
  cases old : Mixed.encode p rel with
  | some code => exact ⟨code,by simp [encode,old]⟩
  | none =>
    obtain ⟨q,pivot⟩ := pivot_available old
    exact ⟨([],emit p u q (missing rel)),by simp [encode,old,pivot]⟩

theorem encode_exact {p : Pins} {u : Nat} (off : u ∉ pinNames p) {rel : List Phase} {code : Board}
    (built : encode p u rel = some code) (a : Nat → Bool) :
    (∃ bit, Holds code (fill a u bit)) ↔ phase p a ∈ rel := by
  cases old : Mixed.encode p rel with
  | some original =>
    have eq : original = code := by simpa [encode,old] using built
    subst code
    simp [Mixed.encode_exact old,phase_fill off]
  | none =>
    obtain ⟨q,pivot⟩ := pivot_available old
    have eq : ([],emit p u q (missing rel)) = code := by simpa [encode,old,pivot] using built
    subst code
    simpa [Holds,AffineSystem.Holds,mem_missing] using
      (emit_exact off (pivot_valid old pivot) a)

theorem fallback_count {p : Pins} {u : Nat} {rel : List Phase}
    (fail : Mixed.encode p rel = none) {code : Board} (built : encode p u rel = some code) :
    code.1 = [] ∧ code.2.length = 2*(missing rel).length ∧ code.2.length ≤ 6 := by
  obtain ⟨q,pivot⟩ := pivot_available fail
  have eq : ([],emit p u q (missing rel)) = code := by simpa [encode,fail,pivot] using built
  subst code
  have count := compatible_length (pivot_valid fail pivot)
  simp [emit]
  omega

theorem encode_size {p : Pins} {u : Nat} {rel : List Phase} {code : Board}
    (built : encode p u rel = some code) :
    code.1.length ≤ 16 ∧ code.2.length ≤ 7 ∧
      (∀ e ∈ code.1, e.vars.length ≤ 4 ∧ e.vars ⊆ pinNames p) ∧
      ∀ r ∈ code.2, r.length = 3 ∧ r.map Prod.fst ⊆ u :: pinNames p := by
  cases old : Mixed.encode p rel with
  | some original =>
    have eq : original = code := by simpa [encode,old] using built
    subst code
    obtain ⟨ec,rc,eqs,raw⟩ := Mixed.encode_size old
    exact ⟨ec,rc,eqs,fun r used => ⟨(raw r used).1,fun _ hx => List.mem_cons_of_mem _ ((raw r used).2 hx)⟩⟩
  | none =>
    obtain ⟨q,pivot⟩ := pivot_available old
    have eq : ([],emit p u q (missing rel)) = code := by simpa [encode,old,pivot] using built
    subst code
    have count := compatible_length (pivot_valid old pivot)
    exact ⟨by simp,by simp [emit]; omega,by simp,fun _ used => emit_support used⟩

#print axioms zero_conflict_free
#print axioms emit_exact
#print axioms pivot_available
#print axioms compatible_length
#print axioms encode_complete
#print axioms encode_exact
#print axioms fallback_count
#print axioms encode_size

end CanonicalResidual.NAE.LowOccurrence.NeutralWires.FourBoundary.Affine.Joint.Mixed.Aux
