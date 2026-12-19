import ResidualAffineRelativeBasisNative
import ResidualAffineSharedEliminationSparse
import ResidualClosedComponentWords
import ResidualAffineDisjointCover

/-! Parameterize only the coordinates observed by the clauses, over a common affine board. -/
namespace CanonicalResidual.PhaseJoin.AffineObservationRank

open Cslib.Logic.PL Cslib.Complexity
open AffineRows (Eqn Equations)
open AffineRelativeBasis (select holds_append)
open AffineClauseLearning (pin pin_exact)
open AffineClauseVolume (Query Satisfiable)
open ClosedComponentSqueeze (assignments assignments_of_fits assignments_count)
open ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge (mem_bitWords)
open SameScopeTrim (value)

set_option maxHeartbeats 1650000
set_option maxRecDepth 9800

def homogeneous (F : Equations) : Equations := F.map fun e => ⟨e.vars,false⟩

def units (names : List Nat) (b : Bool) : Equations := names.map fun v => pin (v,b)

def basis (q : Query) : Equations := select (homogeneous q.1) (units q.2.distinctVars false)

def coordinates (q : Query) : List Nat := (basis q).map fun e => e.vars.headD 0

def Determines (q : Query) (ns : List Nat) : Prop :=
  ∀ a b : Nat → Bool, q.1.Holds a → q.1.Holds b →
    (∀ v ∈ ns, a v = b v) → ∀ v ∈ q.2.distinctVars, a v = b v

private theorem units_exact (ns : List Nat) (b : Bool) (a : Nat → Bool) :
    (units ns b).Holds a ↔ ∀ v ∈ ns, a v = b := by
  simp [units,AffineSystem.Holds,pin_exact]

private theorem coordinates_sublist (q : Query) : (coordinates q).Sublist q.2.distinctVars.reverse := by
  have sub := (AffineRelativeBasis.select_sublist (homogeneous q.1) (units q.2.distinctVars false)).map
    (fun e : Eqn => e.vars.headD 0)
  simpa [coordinates,basis,units,List.map_reverse,List.map_map,Function.comp_def,pin] using sub

theorem coordinates_nodup (q : Query) : (coordinates q).Nodup :=
  (coordinates_sublist q).nodup (by simpa using CNF.nodup_distinctVars q.2)

private theorem units_coordinates (q : Query) : units (coordinates q) false = basis q := by
  unfold units coordinates
  rw [List.map_map]
  conv_rhs => rw [← List.map_id (basis q)]
  apply List.map_congr_left
  intro e he
  have occurs : e ∈ units q.2.distinctVars false := by
    exact List.mem_reverse.mp ((AffineRelativeBasis.select_sublist ..).subset he)
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp occurs
  rfl

private theorem add_difference {F : Equations} {a b : Nat → Bool}
    (ha : F.Holds a) (hb : F.Holds b) : (homogeneous F).Holds (fun v => a v + b v) := by
  intro e used
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp used
  have first := ha r hr
  have second := hb r hr
  unfold AffineEquation.Holds at first second ⊢
  change (r.vars.map (fun v => a v + b v)).sum = false
  rw [List.sum_map_add,first,second]
  cases r.rhs <;> rfl

private theorem add_homogeneous {F : Equations} {a d : Nat → Bool}
    (ha : F.Holds a) (hd : (homogeneous F).Holds d) : F.Holds (fun v => a v + d v) := by
  intro e he
  have off := hd ⟨e.vars,false⟩ (List.mem_map_of_mem he)
  change (e.vars.map d).sum = false at off
  change (e.vars.map (fun v => a v + d v)).sum = e.rhs
  rw [List.sum_map_add,ha e he,off]
  exact add_zero _

theorem coordinates_determine (q : Query) : Determines q (coordinates q) := by
  intro a b ha hb same
  let d : Nat → Bool := fun v => a v + b v
  have rigid : (homogeneous q.1).Holds d := add_difference ha hb
  have span : (basis q).Holds d := by
    rw [← units_coordinates,units_exact]
    intro v hv
    change a v + b v = false
    rw [same v hv]
    cases b v <;> rfl
  have observes := (AffineRelativeBasis.select_exact (homogeneous q.1)
    (units q.2.distinctVars false) d rigid).mp span
  intro v hv
  have zero := (units_exact _ _ _).mp observes v hv
  change a v + b v = false at zero
  have sameBit (x y : Bool) : x + y = false → x = y := by cases x <;> cases y <;> decide
  exact sameBit _ _ zero

/-- Among subsets of the observed names, the selected count is minimal on a live board. -/
theorem coordinates_minimal {q : Query} (live : XORSAT.Satisfiable q.1)
    {ns : List Nat} (visible : ns ⊆ q.2.distinctVars) (enough : Determines q ns) :
    (coordinates q).length ≤ ns.length := by
  obtain ⟨a,ha⟩ := live
  have zeroModel : XORSAT.Satisfiable (units q.2.distinctVars false ++ homogeneous q.1) := by
    refine ⟨fun _ => false,(holds_append ..).mpr ⟨(units_exact ..).mpr (fun _ _ => rfl),?_⟩⟩
    intro e used
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp used
    change (r.vars.map fun _ => (false : Bool)).sum = false
    induction r.vars with
    | nil => rfl
    | cons v vs ih =>
      rw [List.map_cons,List.sum_cons,ih]
      rfl
  have exactness : AffineRelativeBasis.Presents (homogeneous q.1) (units q.2.distinctVars false)
      (units ns false) := by
    intro d hd
    rw [units_exact,units_exact]
    constructor
    · intro zero v hv
      have transported := add_homogeneous ha hd
      have agree (w : Nat) (hw : w ∈ ns) : a w = a w + d w := by
        rw [zero w hw]
        exact (add_zero (a w)).symm
      have value := enough a (fun w => a w + d w) ha transported agree v hv
      have off (x y : Bool) : x = x + y → y = false := by cases x <;> cases y <;> decide
      exact off _ _ value
    · exact fun all v hv => all v (visible hv)
  have result := AffineRelativeBasis.select_minimal _ _ _ zeroModel exactness
  simpa only [coordinates,basis,units,List.length_map] using result

def phasePins (ns : List Nat) (word : List Bool) : Equations := (ns.zip word).map pin

theorem phasePins_exact {ns : List Nat} {word : List Bool} (size : word.length = ns.length)
    (a : Nat → Bool) : (phasePins ns word).Holds a ↔ ns.map a = word := by
  induction ns generalizing word with
  | nil =>
    obtain rfl := List.length_eq_zero_iff.mp size
    simp [phasePins,AffineSystem.Holds]
  | cons v ns ih =>
    cases word with
    | nil => simp at size
    | cons b rest =>
      simp only [List.length_cons,Nat.add_right_cancel_iff] at size
      change AffineSystem.Holds (pin (v,b) :: phasePins ns rest) a ↔ a v :: ns.map a = b :: rest
      rw [AffineClauseVolume.cons_holds,ih size,List.cons.injEq]

def phaseBoard (q : Query) (ns : List Nat) (word : List Bool) : Equations :=
  phasePins ns word ++ q.1

def phaseReport (q : Query) (ns : List Nat) (word : List Bool) : Bool × List Bool :=
  AffineSharedElimination.run (phaseBoard q ns word,units q.2.distinctVars true)

def phaseAccepts (q : Query) (ns : List Nat) (word : List Bool) : Bool :=
  let reply := phaseReport q ns word
  reply.1 && q.2.eval (value q.2.distinctVars reply.2)

theorem phase_decode {q : Query} {ns : List Nat} {word : List Bool} (enough : Determines q ns)
    (size : word.length = ns.length) {a : Nat → Bool} (ha : (phaseBoard q ns word).Holds a)
    {v : Nat} (seen : v ∈ q.2.distinctVars) :
    value q.2.distinctVars (phaseReport q ns word).2 v = a v := by
  apply Bool.eq_iff_iff.mpr
  have same (b : Nat → Bool) (hb : (phaseBoard q ns word).Holds b) : b v = a v := by
    obtain ⟨apins,oldA⟩ := (holds_append ..).mp ha
    obtain ⟨bpins,oldB⟩ := (holds_append ..).mp hb
    apply enough b a oldB oldA _ v seen
    intro x hx
    have eq : ns.map b = ns.map a :=
      ((phasePins_exact size b).mp bpins).trans ((phasePins_exact size a).mp apins).symm
    obtain ⟨i,pos⟩ := List.mem_iff_getElem?.mp hx
    have read := congrArg (fun l : List Bool => l[i]?) eq
    simpa only [List.getElem?_map,pos,Option.map_some,Option.some.injEq] using read
  have readout : (phaseReport q ns word).2[q.2.distinctVars.idxOf v]? = some true ↔ a v = true := by
    rw [phaseReport,AffineSharedElimination.run_replies]
    simp only [units,List.getElem?_map,List.getElem?_idxOf seen,Option.map_some,Option.some.injEq]
    constructor
    · rintro ⟨e,rfl,forces⟩
      exact (Literal.eval_eq_true_iff ..).mp ((pin_exact ..).mp (forces a ha))
    · intro yes
      refine ⟨pin (v,true),rfl,fun b hb => ?_⟩
      exact (pin_exact ..).mpr ((Literal.eval_eq_true_iff ..).mpr ((same b hb).trans yes))
  unfold value
  cases h : (phaseReport q ns word).2[q.2.distinctVars.idxOf v]? <;> simpa [h] using readout

theorem phase_exact {q : Query} {ns : List Nat} {word : List Bool} (enough : Determines q ns)
    (size : word.length = ns.length) :
    phaseAccepts q ns word = true ↔ ∃ a : Nat → Bool, (phaseBoard q ns word).Holds a ∧ q.2.eval a = true := by
  have live : (phaseReport q ns word).1 = true ↔ XORSAT.Satisfiable (phaseBoard q ns word) :=
    AffineSharedElimination.run_live _
  have compare {a : Nat → Bool} (ha : (phaseBoard q ns word).Holds a) :
      q.2.eval (value q.2.distinctVars (phaseReport q ns word).2) = q.2.eval a :=
    CNF.eval_congr fun _ hv => phase_decode enough size ha (CNF.mem_distinctVars.mpr hv)
  change ((phaseReport q ns word).1 && q.2.eval (value q.2.distinctVars (phaseReport q ns word).2)) = true ↔ _
  rw [Bool.and_eq_true,live]
  exact ⟨fun ⟨⟨a,ha⟩,yes⟩ => ⟨a,ha,(compare ha).symm.trans yes⟩,
    fun ⟨a,ha,yes⟩ => ⟨⟨a,ha⟩,(compare ha).trans yes⟩⟩

def onCoordinates (cap : Nat) (q : Query) (ns : List Nat) : Option Bool :=
  if ns.length ≤ cap then some ((assignments cap ns).any (phaseAccepts q ns)) else none

def solve (cap : Nat) (q : Query) : Option Bool := onCoordinates cap q (coordinates q)

theorem solve_available {cap : Nat} {q : Query} :
    (solve cap q).isSome = true ↔ (coordinates q).length ≤ cap := by
  simp [solve,onCoordinates]

theorem passes_count {cap : Nat} {q : Query} (fit : (coordinates q).length ≤ cap) :
    (assignments cap (coordinates q)).length = 2^(coordinates q).length :=
  assignments_count fit

theorem solve_exact {cap : Nat} {q : Query} {b : Bool} (hit : solve cap q = some b) :
    b = true ↔ Satisfiable q := by
  let ns := coordinates q
  have fit : ns.length ≤ cap := solve_available.mp (by rw [hit]; rfl)
  have enum : assignments cap ns = ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.bitWords ns.length :=
    assignments_of_fits fit
  have eq : (assignments cap ns).any (phaseAccepts q ns) = b := by simpa [solve,onCoordinates,ns,fit] using hit
  rw [← eq,List.any_eq_true]
  constructor
  · rintro ⟨word,listed,yes⟩
    have size := (mem_bitWords ns.length word).mp (enum ▸ listed)
    obtain ⟨a,ha,ok⟩ := (phase_exact (coordinates_determine q) size).mp yes
    exact ⟨a,((holds_append ..).mp ha).2,ok⟩
  · rintro ⟨a,ha,ok⟩
    let word := ns.map a
    have size : word.length = ns.length := List.length_map _
    refine ⟨word,enum.symm ▸ (mem_bitWords ns.length word).mpr size,(phase_exact (coordinates_determine q) size).mpr ?_⟩
    exact ⟨a,(holds_append ..).mpr ⟨(phasePins_exact size a).mpr rfl,ha⟩,ok⟩

end CanonicalResidual.PhaseJoin.AffineObservationRank
