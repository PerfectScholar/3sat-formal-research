import ResidualFanoOverlapScopedBinaryNative
import ResidualNAESelectorMotif
import ResidualCommonPivotNative

namespace CanonicalResidual.NAE.FanoIndex.Overlap.Components.Phase.EqualPair

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.ProjectionWidth
open CanonicalResidual.ProjectionWidth.RelativeBorder
open CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality
open OppositePair (Split splits pairRows same_pair_exact)
open Projection (packet equations)
open Feedback (Base good_frame)
open LiteralSelector.NAEMotif (nae nae_eval holds neg)

set_option maxHeartbeats 1750000

abbrev Oracle := GuardImplicationTable.Oracle
abbrev Pick := (Oracle × Option Nat) × Located
abbrev Selection := Oracle × List Located

def equal (q : Oracle × (Nat × Nat)) : Bool :=
  GuardImplicationTable.precedes q.1 (q.2.1,false) (q.2.2,false) &&
    GuardImplicationTable.precedes q.1 (q.2.1,true) (q.2.2,true)

def touches (q : Nat × (Nat × Split)) : Bool :=
  (q.1 == q.2.1) || (q.1 == q.2.2.2.2.1) || (q.1 == q.2.2.2.2.2)

def permitted (q : Pick × Split) : Bool :=
  equal (q.1.1.1,q.2.1,q.2.2.1) &&
    (q.1.1.2).elim true (fun k => touches (k,q.1.2.2,q.2))

def choose (q : Pick) : Option Split := (splits q.2.1).find? fun t => permitted (q,t)

def pivotNames (ps : List Located) : List Nat := ps.head?.elim [] ScopedBinary.scope

def accepts (q : Selection × Nat) : Bool :=
  q.1.2.all fun p => (choose ((q.1.1,some q.2),p)).isSome

def preferred (q : Selection) : Option Nat := (pivotNames q.2).find? (fun k => accepts (q,k))

def remainder (q : Nat × Split) : CNF Nat :=
  nae (q.1,true) (q.2.2.2.1,true) (q.2.2.2.2,true)

def factored (q : Nat × Split) : CNF Nat :=
  pairRows (q.1,q.2.1) ++ remainder q

def fragment (q : Pick) : CNF Nat :=
  (choose q).elim (packet q.2.1) (fun t => factored (q.2.2,t))

def fragments (q : (Oracle × Option Nat) × List Located) : CNF Nat :=
  q.2.flatMap (fun p => fragment (q.1,p))

def context (q : Base) : Selection :=
  (GuardImplicationTable.build (HornHull.binaryPart (frame q)),q.2)

def compile (q : Base) : CNF Nat :=
  let base := frame q
  let setup : Selection := (GuardImplicationTable.build (HornHull.binaryPart base),q.2)
  base ++ fragments ((setup.1,preferred setup),setup.2)

def prepare (f : CNF Nat) : CNF Nat :=
  let sites := catalog f
  compile (exterior (f,sites),locate sites)

def decidePrepared (f : CNF Nat) : Option Bool :=
  match CommonPivot.tryCommon f with
  | some b => some b
  | none => ScopedBinary.solve f

def solve (f : CNF Nat) : Option Bool := decidePrepared (prepare f)

theorem equal_exact {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 2) (u v : Nat) :
    equal (GuardImplicationTable.build f,u,v) = true ↔
      ∀ a, f.eval a = true → a u = a v := by
  simp only [equal,Bool.and_eq_true,GuardImplicationTable.precedes_exact width,
    GuardAnchorOrder.Precedes,Literal.eval_eq_true_iff]
  constructor
  · rintro ⟨lo,hi⟩ a model
    cases bit : a u
    · exact (lo a model bit).symm
    · exact (hi a model bit).symm
  · intro law
    exact ⟨fun a model lo => (law a model).symm.trans lo,fun a model hi => (law a model).symm.trans hi⟩

theorem touches_exact (v g : Nat) (t : Split) :
    touches (v,g,t) = true ↔ v = g ∨ v = t.2.2.1 ∨ v = t.2.2.2 := by
  simp only [touches,Bool.or_eq_true,beq_iff_eq,or_assoc]

theorem choose_spec {q : Pick} {t : Split} (h : choose q = some t) :
    t ∈ splits q.2.1 ∧ equal (q.1.1,t.1,t.2.1) = true ∧
      ((q.1.2).elim true (fun k => touches (k,q.2.2,t))) = true := by
  have found : (splits q.2.1).find? (fun s => permitted (q,s)) = some t := h
  have yes := List.find?_some (p := fun s => permitted (q,s)) found
  have checked : equal (q.1.1,t.1,t.2.1) = true ∧
      ((q.1.2).elim true (fun k => touches (k,q.2.2,t))) = true := Bool.and_eq_true_iff.mp yes
  exact ⟨List.mem_of_find?_eq_some found,checked.1,checked.2⟩

theorem choose_covered {q : Pick} {t : Split} (candidate : t ∈ splits q.2.1)
    (eq : equal (q.1.1,t.1,t.2.1) = true) (ok : (q.1.2).elim true (fun k => touches (k,q.2.2,t)) = true) :
    (choose q).isSome = true := by
  cases h : choose q with
  | none =>
    have missing := List.find?_eq_none.mp (show (splits q.2.1).find? (fun s => permitted (q,s)) = none from h)
    exact (missing t candidate (Bool.and_eq_true_iff.mpr ⟨eq,ok⟩)).elim
  | some s => rfl

theorem preferred_spec {q : Selection} {v : Nat} (h : preferred q = some v) :
    (∀ p ∈ q.2,(choose ((q.1,some v),p)).isSome = true) := by
  have chosen : (pivotNames q.2).find? (fun k => accepts (q,k)) = some v := h
  have yes : accepts (q,v) = true := List.find?_some (p := fun k => accepts (q,k)) chosen
  exact List.all_eq_true.mp (show q.2.all _ = true from yes)

theorem preferred_complete {q : Selection} {v : Nat} (candidate : v ∈ pivotNames q.2)
    (covered : ∀ p ∈ q.2,(choose ((q.1,some v),p)).isSome = true) :
    (preferred q).isSome = true := by
  cases h : preferred q with
  | none =>
    have missing := List.find?_eq_none.mp (show (pivotNames q.2).find? (fun k => accepts (q,k)) = none from h)
    exact (missing v candidate (List.all_eq_true.mpr covered)).elim
  | some k => rfl

theorem remainder_exact (g : Nat) (t : Split) (a : Nat → Bool) :
    (remainder (g,t)).eval a = true ↔ a t.2.2.1 ≠ a g ∨ a t.2.2.2 ≠ a g := by
  rw [remainder,nae_eval]
  have pos (v : Nat) : Literal.eval a (v,true) = a v := by simp [Literal.eval]
  rw [pos,pos,pos]
  cases gv : a g <;> cases lv : a t.2.2.1 <;> cases rv : a t.2.2.2 <;> decide

theorem factored_exact {s : Site} {t : Split} (shape : t ∈ splits s)
    {a : Nat → Bool} {g : Nat} (same : a g = a (anchor s)) (ports : (equations s).eval a = true)
    (aliases : a t.1 = a t.2.1) : (factored (g,t)).eval a = true ↔ (packet s).eval a = true := by
  rw [factored,CNF.eval_append,Bool.and_eq_true,OppositePair.pairRows_exact,remainder_exact,
    same_pair_exact shape same ports aliases]

theorem fragment_exact {q : Base} {p : Located} (seen : p ∈ q.2) {a : Nat → Bool}
    (base : (frame q).eval a = true) (k : Option Nat) :
    (fragment (((context q).1,k),p)).eval a = true ↔ (packet p.1).eval a = true := by
  let query : Pick := (((context q).1,k),p)
  change (fragment query).eval a = true ↔ _
  unfold fragment
  cases found : choose query with
  | none => rfl
  | some t =>
    obtain ⟨shape,proved,_⟩ := choose_spec found
    have binaryFrame : (HornHull.binaryPart (frame q)).eval a = true :=
      (CNF.eval_eq_true_iff ..).mpr (fun r used => (CNF.eval_eq_true_iff ..).mp base r (List.mem_filter.mp used).1)
    have tied := (equal_exact (Obstruction.binary_width (frame q)) t.1 t.2.1).mp proved a binaryFrame
    obtain ⟨agree,ports⟩ := frame_has_tie base seen
    exact factored_exact shape agree ports tied

theorem compile_exact (outer : CNF Nat) (sites : List Site) (a : Nat → Bool) :
    (compile (outer,locate sites)).eval a = true ↔ outer.eval a = true ∧ ∀ s ∈ sites,(packet s).eval a = true := by
  let q : Base := (outer,locate sites)
  change (frame q ++ fragments (((context q).1,preferred (context q)),q.2)).eval a = true ↔ _
  rw [CNF.eval_append,Bool.and_eq_true]
  constructor
  · rintro ⟨base,frags⟩
    have visible : (outer ++ (locate sites).flatMap tie).eval a = true := base
    rw [CNF.eval_append,Bool.and_eq_true] at visible
    refine ⟨visible.1,?_⟩
    intro s used
    let p : Located := (s,Batch.representative (network sites) (anchor s))
    have located : p ∈ q.2 := located_iff.mpr ⟨used,rfl⟩
    exact (fragment_exact located base _).mp ((CNF.eval_flatMap_eq_true_iff ..).mp frags p located)
  · rintro ⟨visible,models⟩
    have ok := good_frame visible models
    refine ⟨ok,(CNF.eval_flatMap_eq_true_iff ..).mpr ?_⟩
    intro p used
    exact (fragment_exact used ok _).mpr (models _ (located_iff.mp used).1)

theorem prepare_eval (f : CNF Nat) (a : Nat → Bool) : (prepare f).eval a = f.eval a := by
  apply Bool.eq_iff_iff.mpr
  exact (compile_exact _ _ _).trans ((Overlap.split_exact (fun _ => catalog_checked) a).symm)

theorem prepare_sat (f : CNF Nat) : (prepare f).Satisfiable ↔ f.Satisfiable :=
  exists_congr (fun a => by rw [prepare_eval])

theorem decidePrepared_exact {f : CNF Nat} {b : Bool} (hit : decidePrepared f = some b) :
    b = true ↔ f.Satisfiable := by
  cases outcome : CommonPivot.tryCommon f with
  | none => exact ScopedBinary.solve_exact (by simpa [decidePrepared,outcome] using hit)
  | some r =>
    have eq : r = b := by simpa [decidePrepared,outcome] using hit
    subst r
    have exact' := (CommonPivot.tryPivot_sound (q := LocalBinary.start f) outcome).2
    exact exact'.trans (exists_congr (fun a => Bool.eq_iff_iff.mp (LocalBinary.start_eval f a)))

theorem solve_exact {f : CNF Nat} {b : Bool} (hit : solve f = some b) : b = true ↔ f.Satisfiable :=
  (decidePrepared_exact hit).trans (prepare_sat f)

end CanonicalResidual.NAE.FanoIndex.Overlap.Components.Phase.EqualPair
