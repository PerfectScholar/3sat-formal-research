import ResidualAffinePhaseTransferNative

/-! Exact directed scope certificates are affine constraints together with
binary clauses on the mask. At a marked scope the pivot displacement is fixed,
so a rejected local word has at most two remaining coordinates to forbid. -/
namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Equations)
open AffineClauseLearning (pin)
open AffineClauseVolume (Satisfiable)
open BinaryTorsoPath.TwoCut.ScopedFlips (Word Scope words words_complete bit shift permits normals)

local notation "readScope" => BinaryTorsoPath.TwoCut.ScopedFlips.restrict
abbrev ScopeTable := Scope × BinaryTorsoPath.TwoCut.ScopedFlips.Table

def HasMask (p : Probe) : Prop :=
  BinaryTorsoPath.TwoCut.ScopedFlips.Width (Orbit.pad p.1.2) ∧ ∃ d : Assignment,
    d p.2.1 = true ∧ (Orbit.kernel p.1.1).Holds d ∧
    ∀ s ∈ BinaryTorsoPath.TwoCut.ScopedFlips.scopeList (Orbit.pad p.1.2),
      allowed (condition (Orbit.pad p.1.2) p.2 s) (readScope s d) = true

theorem detects_implies_mask {p : Probe} (yes : detects p = true) : HasMask p := by
  obtain ⟨shape,d,gate,board,localRules⟩ := (detects_exact p).mp yes
  exact ⟨shape,d,gate,board,fun s hs => (localRules s hs).2⟩

theorem shift_involutive (w d : Word) : shift (shift w d) d = w := by
  obtain ⟨a,b,c⟩ := w
  obtain ⟨x,y,z⟩ := d
  simp [shift]

theorem allowed_unmarked (t : BinaryTorsoPath.TwoCut.ScopedFlips.Table) (b : Bool) (d : Word) :
    allowed (t,(false,false,false),b) d = permits t d := by
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro all
    apply (BinaryTorsoPath.TwoCut.ScopedFlips.permits_iff _ _).mpr
    intro w
    have move (u : Word) (ok : bit t u = false) : bit t (shift u d) = false :=
      allowed_transport all (by simp [agrees]) ok
    have back (ok : bit t (shift w d) = false) : bit t w = false := by
      simpa only [shift_involutive] using move _ ok
    cases h : bit t w with
    | false => exact (move w h).symm
    | true =>
      cases j : bit t (shift w d) with
      | false => exact (Bool.noConfusion (h.symm.trans (back j)))
      | true => rfl
  · intro stable
    have all := (BinaryTorsoPath.TwoCut.ScopedFlips.permits_iff _ _).mp stable
    apply Bool.and_eq_true_iff.mpr
    refine ⟨by simp [agrees],List.all_eq_true.mpr ?_⟩
    intro w _
    simp [agrees,← all w]

def marked (m : Word) : Bool := m.1 || m.2.1 || m.2.2

theorem unmarked_zero {m : Word} (h : marked m = false) : m = (false,false,false) := by
  obtain ⟨a,b,c⟩ := m
  cases a <;> cases b <;> cases c <;> simp_all [marked]

def freeRow (s : Scope) (m w : Word) : Row :=
  (if m.1 then [] else [(s.1,!w.1)]) ++
    (if m.2.1 then [] else [(s.2.1,!w.2.1)]) ++
    (if m.2.2 then [] else [(s.2.2,!w.2.2)])

theorem freeRow_width (s : Scope) {m w : Word} (active : marked m = true) :
    (freeRow s m w).length ≤ 2 := by
  obtain ⟨a,b,c⟩ := m
  cases a <;> cases b <;> cases c <;> simp_all [marked,freeRow]

theorem freeRow_false (s : Scope) {m w : Word} {d : Assignment}
    (mask : agrees m (readScope s d) true = true) (present : agrees m w true = true) :
    (freeRow s m w).eval d = false ↔ readScope s d = w := by
  obtain ⟨x,y,z⟩ := s
  obtain ⟨a,b,c⟩ := m
  obtain ⟨i,j,k⟩ := w
  cases a <;> cases b <;> cases c <;>
    simp [agrees,BinaryTorsoPath.TwoCut.ScopedFlips.restrict,freeRow,Clause.eval_cons,Clause.eval_nil]
      at mask present ⊢ <;> grind

def rejected (t : Local) : List Word :=
  words.filter fun w => agrees t.2.1 w true && !allowed t w

theorem binary_exact (s : Scope) (t : Local) {d : Assignment}
    (mask : agrees t.2.1 (readScope s d) true = true) :
    CNF.eval d ((rejected t).map (freeRow s t.2.1)) = true ↔
      allowed t (readScope s d) = true := by
  rw [CNF.eval_eq_true_iff]
  constructor
  · intro holds
    by_contra bad
    have unavailable : allowed t (readScope s d) = false := Bool.eq_false_iff.mpr bad
    have written : readScope s d ∈ rejected t := List.mem_filter.mpr
      ⟨words_complete _,Bool.and_eq_true_iff.mpr ⟨mask,by simp [unavailable]⟩⟩
    have clause := holds _ (List.mem_map_of_mem written)
    have fails := (freeRow_false s mask mask).mpr rfl
    exact Bool.false_ne_true (fails.symm.trans clause)
  · intro good c hc
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hc
    obtain ⟨aligned,excluded⟩ := Bool.and_eq_true_iff.mp (List.mem_filter.mp hw).2
    cases fails : (freeRow s t.2.1 w).eval d with
    | true => rfl
    | false =>
      have same := (freeRow_false s mask aligned).mp fails
      rw [← same,good] at excluded
      contradiction

def localSystem (p : ScopeTable) (c : Nat × Bool) : Query :=
  let m := slots p.1 c.1
  if marked m then ([],(rejected (p.2,m,c.2)).map (freeRow p.1 m))
  else ((normals p.2).map (BinaryTorsoPath.TwoCut.ScopedFlips.equation p.1),[])

theorem localSystem_exact (p : ScopeTable) (c : Nat × Bool) {d : Assignment} (gate : d c.1 = true) :
    ((localSystem p c).1.Holds d ∧ (localSystem p c).2.eval d = true) ↔
    allowed (p.2,slots p.1 c.1,c.2) (readScope p.1 d) = true := by
  cases present : marked (slots p.1 c.1) with
  | true =>
    simp only [localSystem,present,ite_true,AffineSystem.Holds,List.not_mem_nil,false_implies,implies_true,true_and]
    exact binary_exact p.1 (p.2,slots p.1 c.1,c.2) (agrees_read p.1 c.1 d gate)
  | false =>
    simp only [localSystem,present,Bool.false_eq_true,ite_false,CNF.eval_nil,and_true]
    rw [unmarked_zero present,allowed_unmarked,BinaryTorsoPath.TwoCut.ScopedFlips.local_annihilator]
    simp only [AffineSystem.Holds,List.forall_mem_map,BinaryTorsoPath.TwoCut.ScopedFlips.equation_exact]

theorem localSystem_width (p : ScopeTable) (c : Nat × Bool) :
    ∀ r ∈ (localSystem p c).2, r.length ≤ 2 := by
  cases present : marked (slots p.1 c.1) with
  | false => simp [localSystem,present]
  | true =>
    intro r used
    simp only [localSystem,present,ite_true] at used
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp used
    exact freeRow_width _ present

def maskQuery (ts : Catalog) (F : Equations) (c : Nat × Bool) : Query :=
  (pin (c.1,true) :: (Orbit.kernel F ++ ts.flatMap fun p => (localSystem p c).1),
    ts.flatMap fun p => (localSystem p c).2)

theorem maskQuery_exact (ts : Catalog) (F : Equations) (c : Nat × Bool) (d : Assignment) :
    ((maskQuery ts F c).1.Holds d ∧ (maskQuery ts F c).2.eval d = true) ↔
    d c.1 = true ∧ (Orbit.kernel F).Holds d ∧
      ∀ p ∈ ts, allowed (p.2,slots p.1 c.1,c.2) (readScope p.1 d) = true := by
  simp only [maskQuery,AffineClauseVolume.cons_holds,AffineTriangularPivots.append_holds]
  have board : AffineSystem.Holds (ts.flatMap fun p => (localSystem p c).1) d ↔
      ∀ p ∈ ts, (localSystem p c).1.Holds d := by
    simp only [AffineSystem.Holds,List.forall_mem_flatMap]
  have formula : CNF.eval d (ts.flatMap fun p => (localSystem p c).2) = true ↔
      ∀ p ∈ ts, (localSystem p c).2.eval d = true := by
    simp only [CNF.eval_eq_true_iff,List.forall_mem_flatMap]
  rw [board,formula]
  constructor
  · rintro ⟨⟨gate,base,locals⟩,clauses⟩
    exact ⟨gate,base,fun p hp => (localSystem_exact p c gate).mp ⟨locals p hp,clauses p hp⟩⟩
  · rintro ⟨gate,base,each⟩
    exact ⟨⟨gate,base,fun p hp => ((localSystem_exact p c gate).mpr (each p hp)).1⟩,
      fun p hp => ((localSystem_exact p c gate).mpr (each p hp)).2⟩

def compileMixed (p : Probe) : Query :=
  let f := Orbit.pad p.1.2
  if BinaryTorsoPath.TwoCut.ScopedFlips.width f then maskQuery (catalog f) p.1.1 p.2 else ([],[[]])

theorem compileMixed_exact (p : Probe) : Satisfiable (compileMixed p) ↔ HasMask p := by
  cases width : BinaryTorsoPath.TwoCut.ScopedFlips.width (Orbit.pad p.1.2) with
  | false =>
    simp only [compileMixed,width,Bool.false_eq_true,ite_false,HasMask,
      ← BinaryTorsoPath.TwoCut.ScopedFlips.width_exact, false_and, iff_false]
    rintro ⟨a,_,off⟩
    exact Bool.false_ne_true off
  | true =>
    simp only [compileMixed,width,ite_true,HasMask,← BinaryTorsoPath.TwoCut.ScopedFlips.width_exact,true_and]
    unfold Satisfiable
    simp only [maskQuery_exact,catalog,List.forall_mem_map,condition]

theorem compileMixed_binary (p : Probe) : ∀ r ∈ (compileMixed p).2, r.length ≤ 2 := by
  cases width : BinaryTorsoPath.TwoCut.ScopedFlips.width (Orbit.pad p.1.2) with
  | false => simp [compileMixed,width]
  | true =>
    intro r used
    simp only [compileMixed,width,ite_true,maskQuery] at used
    obtain ⟨t,_,ht⟩ := List.mem_flatMap.mp used
    exact localSystem_width t p.2 r ht

theorem hasMask_prune {q : Query} {v : Nat} {b : Bool} (yes : HasMask (q,(v,b))) :
    Satisfiable (pinState q v (!b)) ↔ Satisfiable q := by
  constructor
  · rintro ⟨d,board,clauses⟩
    exact ⟨d,((pinState_holds ..).mp board).2,clauses⟩
  · rintro ⟨a,board,clauses⟩
    obtain ⟨width,d,flip,linear,localRules⟩ := yes
    by_cases source : a v = b
    · exact ⟨FlipNormalization.xor a d,transport_mask width flip linear localRules board clauses source⟩
    · have keep : a v = !b := by cases e : a v <;> cases b <;> simp_all
      exact ⟨a,(pinState_holds ..).mpr ⟨keep,board⟩,clauses⟩

def tryMask (p : Probe) : Option Bool := AffineClauseVolume.BoundedOverlap.solve (compileMixed p)

theorem tryMask_exact {p : Probe} {b : Bool} (hit : tryMask p = some b) : b = true ↔ HasMask p :=
  (AffineClauseVolume.BoundedOverlap.solve_exact hit).trans (compileMixed_exact p)

def prune (p : Probe) : Query :=
  if tryMask p == some true then pinState p.1 p.2.1 (!p.2.2) else p.1

theorem prune_sat (p : Probe) : Satisfiable (prune p) ↔ Satisfiable p.1 := by
  cases p with
  | mk q c =>
    obtain ⟨v,b⟩ := c
    unfold prune
    split
    · rename_i test
      exact hasMask_prune ((tryMask_exact (beq_iff_eq.mp test)).mp rfl)
    · rfl

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact
