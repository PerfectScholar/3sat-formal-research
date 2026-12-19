import ResidualHornPairEvidence

/-! Contract the signed connected components of the certified equations in one pass. -/
namespace CanonicalResidual.HornPair

open Cslib.Logic.PL
open ParityReach (Edge Mark Reach)
open SignedPropagationSubstitution (signedValue)

def relative (es : List Edge) (v : Nat) : List Mark :=
  ParityReach.anchored (es,[(v,false)])

def covered (marks : List Mark) (w : Nat) : Bool :=
  marks.contains (w,false) || marks.contains (w,true)

def pick (marks : List Mark) (names : List Nat) : Option Nat := names.find? (covered marks)

def assignmentAt (f : CNF Nat) (es : List Edge) (v : Nat) : Nat × Bool :=
  let marks := relative es v
  let u := (pick marks f.distinctVars).getD v
  (u,marks.contains (u,true))

abbrev representative (f : CNF Nat) (es : List Edge) (v : Nat) : Nat := (assignmentAt f es v).1

def quotientWith (f : CNF Nat) (es : List Edge) : CNF Nat :=
  SignedPropagationSubstitution.rewrite (assignmentAt f es) f

def quotient (f : CNF Nat) : CNF Nat := quotientWith f (evidence f)

theorem relative_iff {es : List Edge} {v w : Nat} {b : Bool} :
    (w,b) ∈ relative es v ↔ Reach es [(v,false)] (w,b) :=
  ParityReach.closure_exact (p := (es,[(v,false)])) (fun a ha => ParityReach.anchor_live ha a.2) _

private theorem covered_iff {ls : List Mark} {w : Nat} :
    covered ls w = true ↔ ∃ b : Bool, (w,b) ∈ ls := by
  simp [covered,Bool.or_eq_true]

private theorem reached_iff {es : List Edge} {u v : Nat} :
    covered (relative es u) v = true ↔ ∃ b : Bool, Reach es [(u,false)] (v,b) :=
  covered_iff.trans (exists_congr (fun _ => relative_iff))

private theorem shift_source {es : List Edge} {src dst : List Mark} {a : Mark}
    (path : Reach es src a) (start : ∀ x ∈ src, ∃ b, Reach es dst (x.1,b)) :
    ∃ b, Reach es dst (a.1,b) := by
  induction path with
  | start here => exact start _ here
  | step earlier edge ih =>
    obtain ⟨b,used⟩ := ih
    exact ⟨_,Reach.step used (ParityReach.shiftStep edge b)⟩

private theorem edge_same_reached {es : List Edge} {u v w : Nat} {b : Bool}
    (hit : (u,v,b) ∈ es) :
    covered (relative es u) w = covered (relative es v) w := by
  rw [Bool.eq_iff_iff,reached_iff,reached_iff]
  have fromU : Reach es [(u,false)] (v,b) := by
    apply Reach.step (a := (u,false)) (Reach.start (by simp))
    simpa only [Bool.false_xor] using ParityReach.edge_step hit false
  have fromV : Reach es [(v,false)] (u,b) := by
    apply Reach.step (a := (v,false)) (Reach.start (by simp))
    have e := ParityReach.adjacent_symm (ParityReach.edge_step hit b)
    have same : (b ^^ b) = false := by cases b <;> rfl
    simpa only [same] using e
  constructor
  · rintro ⟨k,path⟩
    exact shift_source path (by intro x h; obtain rfl := List.mem_singleton.mp h; exact ⟨b,fromV⟩)
  · rintro ⟨k,path⟩
    exact shift_source path (by intro x h; obtain rfl := List.mem_singleton.mp h; exact ⟨b,fromU⟩)

theorem same_representative {f : CNF Nat} {es : List Edge} {u v : Nat} {b : Bool}
    (edge : (u,v,b) ∈ es) (uLive : u ∈ f.vars) :
    representative f es u = representative f es v := by
  have same : covered (relative es u) = covered (relative es v) :=
    funext (fun _ => edge_same_reached edge)
  have seen : covered (relative es u) u = true := reached_iff.mpr ⟨false,Reach.start (by simp)⟩
  cases chosen : pick (relative es u) f.distinctVars with
  | none =>
    exact ((List.find?_eq_none.mp chosen) _ (CNF.mem_distinctVars.mpr uLive) seen).elim
  | some w =>
    have swapped : pick (relative es u) f.distinctVars = pick (relative es v) f.distinctVars :=
      congrArg (fun p => f.distinctVars.find? p) same
    have also := swapped.symm.trans chosen
    change (pick (relative es u) f.distinctVars).getD u = (pick (relative es v) f.distinctVars).getD v
    rw [chosen,also]
    rfl

theorem reachable_representativeWith {f : CNF Nat} {es : List Edge} {v : Nat} {target : Mark}
    (live : ∀ e ∈ es, e.1 ∈ f.vars) (path : Reach es [(v,false)] target) :
    representative f es v = representative f es target.1 := by
  induction path with
  | start here =>
    obtain rfl := List.mem_singleton.mp here
    rfl
  | step prior edge ih =>
    rcases (ParityReach.adjacent_iff ..).mp edge with forward | backward
    · exact ih.trans (same_representative forward (live _ forward))
    · exact ih.trans (same_representative backward (live _ backward)).symm

theorem reachable_representative {f : CNF Nat} {v : Nat} {target : Mark}
    (path : Reach (evidence f) [(v,false)] target) :
    representative f (evidence f) v = representative f (evidence f) target.1 :=
  reachable_representativeWith (fun _ used => (evidence_live used).1) path

private theorem chosen_mark {f : CNF Nat} {es : List Edge} {v : Nat} (live : v ∈ f.vars) :
    assignmentAt f es v ∈ relative es v := by
  let ms := relative es v
  have self : covered ms v = true := reached_iff.mpr ⟨false,Reach.start (by simp)⟩
  cases got : pick ms f.distinctVars with
  | none => exact ((List.find?_eq_none.mp got) _ (CNF.mem_distinctVars.mpr live) self).elim
  | some u =>
    have known : covered ms u = true := List.find?_some (p := covered ms) got
    change ((pick ms f.distinctVars).getD v, ms.contains ((pick ms f.distinctVars).getD v,true)) ∈ ms
    rw [got]
    change (u,ms.contains (u,true)) ∈ ms
    cases yes : ms.contains (u,true) with
    | false =>
      have test : (ms.contains (u,false) || ms.contains (u,true)) = true := known
      rw [yes] at test
      have before : ms.contains (u,false) = true := by simpa only [Bool.or_false] using test
      exact List.contains_iff_mem.mp before
    | true => exact List.contains_iff_mem.mp yes

private theorem transfer_value {es : List Edge} {v u : Nat} {k : Bool} {a : Nat → Bool}
    (equations : ∀ e ∈ es, (a e.1 ^^ a e.2.1) = e.2.2)
    (path : Reach es [(v,false)] (u,k)) : signedValue (a u) k = a v := by
  cases atRoot : a v
  · have other : a u = k :=
      ParityReach.reach_forces (p := (es,[])) equations (by simpa using atRoot) path
    rw [other]
    cases k <;> rfl
  · let n (w : Nat) := !a w
    have flips : ∀ e ∈ es, (n e.1 ^^ n e.2.1) = e.2.2 :=
      fun e he => (ParityReach.xor_flip ..).trans (equations e he)
    have root : n v = false := by simp [n,atRoot]
    have other : (!a u) = k :=
      ParityReach.reach_forces (p := (es,[])) flips (by simpa using root) path
    rw [← other]
    generalize a u = bit
    cases bit <;> rfl

theorem quotientWith_lift (f : CNF Nat) (es : List Edge) (a : Nat → Bool) :
    (quotientWith f es).eval a = f.eval (SignedPropagationSubstitution.restore (assignmentAt f es) a) :=
  SignedPropagationSubstitution.rewrite_eval _ _ _

theorem quotient_lift {f : CNF Nat} (a : Nat → Bool) :
    (quotient f).eval a = f.eval (SignedPropagationSubstitution.restore (assignmentAt f (evidence f)) a) :=
  quotientWith_lift f (evidence f) a

theorem assignmentAt_forced {f : CNF Nat} {es : List Edge} {a : Nat → Bool} {v : Nat}
    (live : v ∈ f.vars) (sound : ∀ e ∈ es, (a e.1 ^^ a e.2.1) = e.2.2) :
    SignedPropagationSubstitution.restore (assignmentAt f es) a v = a v := by
  have used := chosen_mark (es := es) live
  cases hit : assignmentAt f es v with
  | mk u k =>
    rw [hit] at used
    have path := relative_iff.mp used
    simpa only [SignedPropagationSubstitution.restore,hit] using transfer_value sound path

theorem quotientWith_model {f : CNF Nat} {es : List Edge} {a : Nat → Bool} (model : f.eval a = true)
    (sound : ∀ e ∈ es, (a e.1 ^^ a e.2.1) = e.2.2) : (quotientWith f es).eval a = true := by
  rw [quotientWith_lift]
  apply Eq.trans _ model
  apply CNF.eval_congr
  exact fun _ live => assignmentAt_forced live sound

theorem quotient_model {f : CNF Nat} {a : Nat → Bool} (model : f.eval a = true) :
    (quotient f).eval a = true := quotientWith_model model (evidence_models model)

theorem quotientWith_sat {f : CNF Nat} {es : List Edge}
    (sound : ∀ a : Nat → Bool, f.eval a = true → ∀ e ∈ es, (a e.1 ^^ a e.2.1) = e.2.2) :
    (quotientWith f es).Satisfiable ↔ f.Satisfiable := by
  constructor
  · rintro ⟨a,hit⟩
    exact ⟨_,(quotientWith_lift f es a).symm.trans hit⟩
  · rintro ⟨a,model⟩
    exact ⟨a,quotientWith_model model (sound a model)⟩

theorem quotient_sat (f : CNF Nat) : (quotient f).Satisfiable ↔ f.Satisfiable :=
  quotientWith_sat (fun _ => evidence_models)

theorem quotientWith_width (f : CNF Nat) (es : List Edge) (w : Nat) (h : ∀ r ∈ f, r.length ≤ w) :
    ∀ r ∈ quotientWith f es, r.length ≤ w := SignedPropagationSubstitution.rewrite_width _ f w h

theorem quotient_width (f : CNF Nat) (w : Nat) (h : ∀ r ∈ f, r.length ≤ w) :
    ∀ r ∈ quotient f, r.length ≤ w := quotientWith_width f _ w h

theorem quotientWith_vars (f : CNF Nat) (es : List Edge) :
    (quotientWith f es).vars.toFinset ⊆ f.vars.toFinset.image (representative f es) := by
  intro v h
  obtain ⟨r,hr,b,lit⟩ := CNF.mem_vars.mp (List.mem_toFinset.mp h)
  obtain ⟨old,oldUsed,rfl⟩ := List.mem_map.mp (List.mem_filter.mp hr).1
  obtain ⟨l,hl,label⟩ := List.mem_map.mp lit
  have live : l.1 ∈ f.vars := CNF.mem_vars.mpr ⟨old,oldUsed,l.2,hl⟩
  exact Finset.mem_image.mpr ⟨l.1,List.mem_toFinset.mpr live,congrArg Prod.fst label⟩

theorem quotient_vars (f : CNF Nat) :
    (quotient f).vars.toFinset ⊆ f.vars.toFinset.image (representative f (evidence f)) :=
  quotientWith_vars f _

theorem quotientWith_names (f : CNF Nat) (es : List Edge) : (quotientWith f es).vars ⊆ f.vars := by
  intro w seen
  obtain ⟨v,hv,rep⟩ := Finset.mem_image.mp (quotientWith_vars f es (List.mem_toFinset.mpr seen))
  have old : v ∈ f.vars := List.mem_toFinset.mp hv
  change (pick (relative es v) f.distinctVars).getD v = w at rep
  cases found : pick (relative es v) f.distinctVars with
  | none =>
    have same : v = w := by simpa only [found,Option.getD_none] using rep
    exact same ▸ old
  | some u =>
    have fromF : u ∈ f.vars :=
      CNF.mem_distinctVars.mp (List.mem_of_find?_eq_some found)
    have same : u = w := by simpa only [found,Option.getD_some] using rep
    exact same ▸ fromF

theorem quotient_names_within (f : CNF Nat) : (quotient f).vars ⊆ f.vars :=
  quotientWith_names f _

theorem quotientWith_strict {f : CNF Nat} {es : List Edge} {u v : Nat} {b : Bool}
    (found : (u,v,b) ∈ es) (ul : u ∈ f.vars) (vl : v ∈ f.vars) (uv : u ≠ v) :
    (quotientWith f es).numVars < f.numVars := by
  have equal := same_representative found ul
  have strict : (f.vars.toFinset.image (representative f es)).card < f.vars.toFinset.card :=
    Nat.lt_of_le_of_ne Finset.card_image_le (fun card =>
      uv ((Finset.card_image_iff.mp card)
        (List.mem_toFinset.mpr ul) (List.mem_toFinset.mpr vl) equal))
  exact (Finset.card_le_card (quotientWith_vars f es)).trans_lt strict

theorem quotient_strict {f : CNF Nat} {e : Edge} (found : e ∈ evidence f) :
    (quotient f).numVars < f.numVars := by
  obtain ⟨u,v,b⟩ := e
  obtain ⟨ul,vl,uv⟩ := evidence_live found
  exact quotientWith_strict found ul vl (Nat.ne_of_lt uv)

end CanonicalResidual.HornPair

#print axioms CanonicalResidual.HornPair.quotient_sat
#print axioms CanonicalResidual.HornPair.quotient_strict
#print axioms CanonicalResidual.HornPair.reachable_representative
#print axioms CanonicalResidual.HornPair.quotientWith_sat
#print axioms CanonicalResidual.HornPair.quotientWith_strict
