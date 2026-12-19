
import ResidualCyclicWindowRelativeBinaryArmTwoEdgePathsNative

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Boundary

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin
open AffineAbsorption (State)
open AffineClauseVolume (Satisfiable)
open AffineRelativeBasis (holds_append)

set_option maxHeartbeats 3600000
set_option maxRecDepth 15000

def header (s : State) : Nat := (s.2.length-2)/3

def readOutside (n : Nat) (g : Rows) : Rows :=
  AffineRows.project g (targetNames (size n))

def fixedRows (n : Nat) : Rows := quiet n ++ topology n

def check (n : Nat) (g outer : Rows) : Bool :=
  let fixed := fixedRows n
  Implication.implies (g,fixed) && Implication.implies (outer ++ fixed,g)

def ports (n : Nat) (outer : Rows) : State := (outer ++ quiet n,separationForm n)

def recover (s : State) : Option State :=
  let n := header s
  if s.2 = board (size n) then
    let outer := readOutside n s.1
    if check n s.1 outer then some (ports n outer) else none
  else none

theorem header_eq {s : State} {n : Nat} (ordinary : s.2 = board (size n)) : header s = n := by
  simp [header, ordinary, board, size]

theorem readOutside_exterior (n : Nat) (g : Rows) : Exterior n (readOutside n g) :=
  fun e he _ hv hit => AffineRows.project_omits g (targetNames (size n)) hit e he hv

theorem check_exact (n : Nat) (g : Rows) :
    check n g (readOutside n g) = true ↔
      ∀ a, g.Holds a ↔ ((assemble n (readOutside n g)).1).Holds a := by
  simp only [check, Bool.and_eq_true, Implication.implies_exact]
  constructor
  · rintro ⟨forward,back⟩ a
    refine ⟨fun h => ?_, back a⟩
    have outer : (readOutside n g).Holds a :=
      (AffineRows.project_exact g (targetNames (size n)) a).mpr ⟨a,fun _ _ => rfl,h⟩
    exact (holds_append ..).mpr ⟨outer,forward a h⟩
  · intro equiv
    exact ⟨fun a h => ((holds_append ..).mp ((equiv a).mp h)).2,
      fun a => (equiv a).mpr⟩

theorem check_complete {n : Nat} {g outer : Rows} (ext : Exterior n outer)
    (same : ∀ a, g.Holds a ↔ (assemble n outer).1.Holds a) :
    check n g (readOutside n g) = true := by
  apply (check_exact n g).mpr
  intro a
  constructor
  · intro model
    have out : (readOutside n g).Holds a :=
      (AffineRows.project_exact g (targetNames (size n)) a).mpr ⟨a,fun _ _ => rfl,model⟩
    exact (holds_append ..).mpr ⟨out, ((holds_append ..).mp ((same a).mp model)).2⟩
  · intro compiled
    obtain ⟨out,fixed⟩ := (holds_append ..).mp compiled
    obtain ⟨b,off,model⟩ := (AffineRows.project_exact g (targetNames (size n)) a).mp out
    have outerB : outer.Holds b := ((holds_append ..).mp ((same b).mp model)).1
    exact (same a).mpr ((holds_append ..).mpr ⟨(exterior_holds ext off).mp outerB,fixed⟩)

theorem recover_complete {s : State} {n : Nat} {outer : Rows} (ext : Exterior n outer)
    (ordinary : s.2 = board (size n)) (same : ∀ a, s.1.Holds a ↔ (assemble n outer).1.Holds a) :
    recover s = some (ports n (readOutside n s.1)) := by
  have checkOK := check_complete ext same
  simp [recover,header_eq ordinary,ordinary,checkOK]

theorem recover_spec {s p : State} (hit : recover s = some p) :
    ∃ n, s.2 = board (size n) ∧ p = ports n (readOutside n s.1) ∧
      ∀ a, s.1.Holds a ↔ (assemble n (readOutside n s.1)).1.Holds a := by
  dsimp only [recover] at hit
  split at hit
  · rename_i ordinary
    split at hit
    · rename_i yes
      exact ⟨header s, ordinary, (Option.some.inj hit).symm, (check_exact ..).mp yes⟩
    · simp at hit
  · simp at hit

theorem recover_projection {s p : State} (hit : recover s = some p) (a : Nat → Bool) :
    p.1.Holds a ∧ p.2.eval a = true ↔
      ∃ b, Cofactor.AgreesOutside (targetNames (size (header s))) b a ∧ s.1.Holds b ∧ s.2.eval b = true := by
  obtain ⟨n, ordinary, rfl, same⟩ := recover_spec hit
  rw [header_eq ordinary]
  simp only [ports, separationForm_exact, ordinary]
  exact (projection (readOutside_exterior n s.1) a).trans
    (exists_congr fun b => Iff.rfl.and ((same b).symm.and Iff.rfl))

theorem recover_sat {s p : State} (hit : recover s = some p) : Satisfiable p ↔ Satisfiable s := by
  constructor
  · rintro ⟨a,h,c⟩
    obtain ⟨b,_,fixed,ordinary⟩ := (recover_projection hit a).mp ⟨h,c⟩
    exact ⟨b,fixed,ordinary⟩
  · rintro ⟨a,h,c⟩
    obtain ⟨fixed,ordinary⟩ := (recover_projection hit a).mpr ⟨a,fun _ _ => rfl,h,c⟩
    exact ⟨a,fixed,ordinary⟩

theorem separation_width (n : Nat) : ∀ r ∈ separationForm n, r.length ≤ 2 := by
  intro r hr
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
  exact le_rfl

theorem recover_width {s p : State} (hit : recover s = some p) : ∀ r ∈ p.2, r.length ≤ 2 := by
  obtain ⟨n,_,rfl,_⟩ := recover_spec hit
  exact separation_width n

def frame (p : State) (known : Rows) : State := (p.1,p.2 ++ AffineWidthTwo.asCNF known)

def finish (cap : Nat) (p : State) : Option Bool :=
  let known := AffineWidthTwo.consequences p.1
  let q := frame p known
  if Implication.implies (known,p.1) then some (TwoSAT.solve q.2)
  else AffineRelativeBasis.solveGiven cap q (AffineFrameConsequences.hull q.2)

theorem frame_models (p : State) (a : Nat → Bool) :
    (frame p (AffineWidthTwo.consequences p.1)).1.Holds a ∧
      (frame p (AffineWidthTwo.consequences p.1)).2.eval a = true ↔
    p.1.Holds a ∧ p.2.eval a = true := by
  simp only [frame, CNF.eval_append, Bool.and_eq_true,
    AffineWidthTwo.asCNF_exact (AffineWidthTwo.consequences_narrow p.1)]
  exact ⟨fun h => ⟨h.1,h.2.1⟩, fun h => ⟨h.1,h.2,AffineWidthTwo.consequences_sound h.1⟩⟩

theorem frame_width {p : State} (two : ∀ r ∈ p.2, r.length ≤ 2) (known : Rows) :
    ∀ r ∈ (frame p known).2, r.length ≤ 2 :=
  fun r hr => (List.mem_append.mp hr).elim (two r) (AffineWidthTwo.asCNF_width known r)

theorem finish_exact {cap : Nat} {p : State} {b : Bool} (two : ∀ r ∈ p.2, r.length ≤ 2)
    (hit : finish cap p = some b) : b = true ↔ Satisfiable p := by
  let known := AffineWidthTwo.consequences p.1
  let q := frame p known
  have width := frame_width two known
  have models : Satisfiable q ↔ Satisfiable p := exists_congr (frame_models p)
  by_cases enough : Implication.implies (known,p.1) = true
  · have ans : TwoSAT.solve q.2 = b := by
      simpa only [finish, known, q, enough, ite_true, Option.some.injEq] using hit
    rw [← ans, TwoSAT.solve_eq_true_iff_mem, mem_TwoSAT, and_iff_right width]
    exact (exists_congr fun a => by
      change q.2.eval a = true ↔ q.1.Holds a ∧ q.2.eval a = true
      constructor
      · intro yes
        have out := (Bool.and_eq_true_iff.mp (by simpa only [q,frame,CNF.eval_append] using yes)).2
        have holds := (AffineWidthTwo.asCNF_exact (AffineWidthTwo.consequences_narrow p.1) a).mp out
        exact ⟨(Implication.implies_exact ..).mp enough a holds,yes⟩
      · exact And.right).trans models
  · have ans : AffineRelativeBasis.solveGiven cap q (AffineFrameConsequences.hull q.2) = some b := by
      change (if Implication.implies (known,p.1) then some (TwoSAT.solve q.2)
        else AffineRelativeBasis.solveGiven cap q (AffineFrameConsequences.hull q.2)) = some b at hit
      simpa only [ite_eq_right enough] using hit
    exact (AffineRelativeBasis.solveGiven_exact (fun _ => AffineFrameConsequences.hull_holds width) ans).trans models

theorem finish_domain (cap : Nat) (p : State) (two : ∀ r ∈ p.2, r.length ≤ 2) :
    (finish cap p).isSome = true ↔
      let known := AffineWidthTwo.consequences p.1
      let q := frame p known
      Implication.implies (known,p.1) = true ∨
        ¬ XORSAT.Satisfiable (q.1 ++ AffineFrameConsequences.hull q.2) ∨
          ∃ chosen, chosen.length ≤ cap ∧ AffineRelativeBasis.Presents (AffineFrameConsequences.hull q.2) q.1 chosen := by
  let known := AffineWidthTwo.consequences p.1
  let q := frame p known
  change (if Implication.implies (known,p.1) then some (TwoSAT.solve q.2)
    else AffineRelativeBasis.solveGiven cap q (AffineFrameConsequences.hull q.2)).isSome = true ↔ _
  change _ ↔ Implication.implies (known,p.1) = true ∨
    ¬ XORSAT.Satisfiable (q.1 ++ AffineFrameConsequences.hull q.2) ∨
      ∃ chosen, chosen.length ≤ cap ∧ AffineRelativeBasis.Presents (AffineFrameConsequences.hull q.2) q.1 chosen
  by_cases yes : Implication.implies (known,p.1) = true
  · simp [yes]
  · rw [ite_eq_right yes, or_iff_right yes]
    exact AffineRelativeBasis.solveGiven_domain (frame_width two known)

theorem finish_narrow (cap : Nat) {p : State} (small : ∃ g, AffineWidthTwo.Narrow g ∧
    AffineWidthTwo.Equivalent p.1 g) : (finish cap p).isSome = true := by
  have found := (AffineWidthTwo.replace_complete p.1).mpr small
  have good : Implication.implies (AffineWidthTwo.consequences p.1,p.1) = true := by
    have sameCheck : AffineWidthTwo.replace p.1 =
        if Implication.implies (AffineWidthTwo.consequences p.1,p.1) then
          some (AffineWidthTwo.consequences p.1) else none := rfl
    simpa [sameCheck] using found
  simp [finish,good]

def attempt (cap : Nat) (s : State) : Option Bool :=
  (recover s).bind fun p => finish cap (AffineRelativeBasis.project p)


private theorem quiet_transport {n : Nat} {a b : Nat → Bool}
    (off : Cofactor.AgreesOutside (targetNames (size n)) b a) :
    (quiet n).Holds b ↔ (quiet n).Holds a := by
  have h0 := off 0 (off_low (by unfold size; omega : 0 < size n))
  have h1 := off 1 (off_low (by unfold size; omega : 1 < size n))
  have hm (i : Nat) (hi : i < n) := off (middle i) (off_low (guard_lt hi).2.2)
  rw [quiet_exact, quiet_exact, h0, h1]
  exact and_congr_right fun _ => and_congr_right fun _ =>
    forall_congr' fun i => imp_congr_right fun hi => by rw [hm i hi]

theorem readOutside_models {n : Nat} {g outer : Rows} (ext : Exterior n outer)
    (same : ∀ a, g.Holds a ↔ (assemble n outer).1.Holds a) (a : Nat → Bool) :
    (readOutside n g).Holds a ↔ (outer ++ quiet n : Rows).Holds a := by
  rw [readOutside, AffineRows.project_exact, holds_append]
  constructor
  · rintro ⟨b,off,valid⟩
    obtain ⟨outerB,fixed⟩ := (holds_append ..).mp ((same b).mp valid)
    have quietB : (quiet n).Holds b := ((holds_append ..).mp fixed).1
    exact ⟨(exterior_holds ext off).mp outerB,(quiet_transport off).mp quietB⟩
  · rintro ⟨valid,silent⟩
    let b := rebuild n a
    have off := rebuild_off n a
    refine ⟨b,off,(same b).mpr ?_⟩
    exact (holds_append ..).mpr ⟨(exterior_holds ext off).mpr valid,
      (holds_append ..).mpr ⟨(quiet_transport off).mpr silent,rebuild_topology n a⟩⟩

private theorem quiet_narrow (n : Nat) : AffineWidthTwo.Narrow (quiet n) := by
  intro e he
  simp only [quiet,List.mem_cons,List.mem_map] at he
  rcases he with rfl | rfl | ⟨i,_,rfl⟩ <;> simp [pin]

private theorem project_closed {g : Rows} (hs : List Nat) (closed : BoundaryStates.MajorityClosed g.Holds) :
    BoundaryStates.MajorityClosed (AffineRows.project g hs).Holds := by
  intro a b c ha hb hc
  obtain ⟨x,hx,ma⟩ := (AffineRows.project_exact g hs a).mp ha
  obtain ⟨y,hy,mb⟩ := (AffineRows.project_exact g hs b).mp hb
  obtain ⟨z,hz,mc⟩ := (AffineRows.project_exact g hs c).mp hc
  refine (AffineRows.project_exact g hs _).mpr ⟨_,?_,closed x y z ma mb mc⟩
  intro v hv
  dsimp only
  rw [hx v hv,hy v hv,hz v hv]

theorem attempt_narrow_presentation (cap : Nat) {s : State} {n : Nat} {outer : Rows}
    (ext : Exterior n outer) (ordinary : s.2 = board (size n))
    (same : ∀ a, s.1.Holds a ↔ (assemble n outer).1.Holds a)
    (width : AffineWidthTwo.Narrow outer) : (attempt cap s).isSome = true := by
  let p := ports n (readOutside n s.1)
  have hit : recover s = some p := recover_complete ext ordinary same
  have equiv (a : Nat → Bool) : p.1.Holds a ↔ (outer ++ quiet n : Rows).Holds a := by
    change (readOutside n s.1 ++ quiet n : Rows).Holds a ↔ _
    rw [holds_append, readOutside_models ext same, holds_append]
    exact ⟨And.left,fun h => ⟨h,h.2⟩⟩
  have thin : AffineWidthTwo.Narrow (outer ++ quiet n : Rows) :=
    fun e he => (List.mem_append.mp he).elim (width e) (quiet_narrow n e)
  have closed : BoundaryStates.MajorityClosed p.1.Holds := by
    intro a b c ha hb hc
    exact (equiv _).mpr (AffineWidthTwo.majorityClosed_narrow thin a b c
      ((equiv _).mp ha) ((equiv _).mp hb) ((equiv _).mp hc))
  let q := AffineRelativeBasis.project p
  have after : BoundaryStates.MajorityClosed q.1.Holds :=
    project_closed _ closed
  have narrow := finish_narrow cap ⟨AffineWidthTwo.consequences q.1,
    AffineWidthTwo.consequences_narrow q.1,AffineWidthTwo.reconstruct_of_majority after⟩
  simpa [attempt,hit,p,q] using narrow

theorem attempt_exact {cap : Nat} {s : State} {b : Bool} (hit : attempt cap s = some b) :
    b = true ↔ Satisfiable s := by
  cases h : recover s with
  | none => simp [attempt,h] at hit
  | some p =>
    have ans : finish cap (AffineRelativeBasis.project p) = some b := by simpa [attempt,h] using hit
    exact (finish_exact (p := AffineRelativeBasis.project p) (recover_width (p := p) h) ans).trans
      ((AffineRelativeBasis.project_sat p).trans (recover_sat h))

def solveMixed (cap : Nat) (s : State) : Option Bool :=
  (attempt cap s).orElse fun _ => UniformPath.PathCut.solveMixed cap s

theorem solveMixed_exact {cap : Nat} {s : State} {b : Bool} (hit : solveMixed cap s = some b) :
    b = true ↔ Satisfiable s := by
  cases h : attempt cap s with
  | none => exact UniformPath.PathCut.solveMixed_exact (by simpa [solveMixed,h] using hit)
  | some c =>
    have eq : c = b := by simpa [solveMixed,h] using hit
    exact attempt_exact (eq ▸ h)

theorem solveMixed_retains {cap : Nat} {s : State} {b : Bool}
    (old : UniformPath.PathCut.solveMixed cap s = some b) : solveMixed cap s = some b := by
  cases h : attempt cap s with
  | none => simpa [solveMixed,h] using old
  | some c =>
    have eq := Bool.eq_iff_iff.mpr ((attempt_exact h).trans (UniformPath.PathCut.solveMixed_exact old).symm)
    simpa only [solveMixed,h,Option.orElse_some] using congrArg some eq

#print axioms check_complete
#print axioms recover_complete
#print axioms recover_projection
#print axioms readOutside_models
#print axioms finish_exact
#print axioms finish_domain
#print axioms finish_narrow
#print axioms attempt_narrow_presentation
#print axioms attempt_exact
#print axioms solveMixed_exact
#print axioms solveMixed_retains

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Boundary
