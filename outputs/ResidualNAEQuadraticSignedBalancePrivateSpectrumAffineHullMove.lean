import ResidualNAEQuadraticSignedBalancePrivateSpectrumAffineHullCapacity
import ResidualNAEQuadraticSignedBalancePrivateSpectrumCombinedControls

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Move

open Cslib.Logic.PL Cslib.Complexity
open Direction (TallyRow TallyState)
open Period (Mask)
open CanonicalResidual.PhaseJoin.AffineRows (Equations)
open CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome
open Periods (linear)
set_option maxHeartbeats 2400000

def Complete (r : TallyRow) : Prop :=
  ∀ v∈TallyProject.names r.1,∃ a : Nat→Bool,Direction.Holds a r ∧ Direction.Holds (Period.flipModel [v] a) r

private theorem unit_read (xs : Mask) (nd : xs.Nodup) (v : Nat) : linear xs [v].contains=xs.contains v := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    change [v].contains x+linear xs [v].contains=(x::xs).contains v
    rw [ih tail]
    by_cases same : x=v
    · subst x
      have no : xs.contains v=false := by simpa using fresh
      have one : [v].contains v=true := List.contains_iff_mem.mpr List.mem_cons_self
      have yes : (v::xs).contains v=true := List.contains_iff_mem.mpr List.mem_cons_self
      rw [one,no,yes]
      rfl
    · have off : [v].contains x=false := by simp [same]
      have eq : (x::xs).contains v=xs.contains v := by
        apply Bool.eq_iff_iff.mpr
        rw [List.contains_iff_mem,List.contains_iff_mem,List.mem_cons]
        exact ⟨fun h=>h.resolve_left (Ne.symm same),Or.inr⟩
      rw [off,eq]
      cases xs.contains v <;> rfl

theorem flip_read (f : Mask) (nd : f.Nodup) (v : Nat) (vm : v∈f) (a : Nat→Bool) :
    linear f (Period.flipModel [v] a)= !(linear f a) := by
  have eq : Period.flipModel [v] a=Quotient.shift a [v].contains := by
    funext x
    rw [Period.flipModel,Quotient.shift,Bool.add_eq_xor]
  rw [eq,Quotient.linear_shift,unit_read f nd v,List.contains_iff_mem.mpr vm]
  cases linear f a <;> rfl

theorem constant_visible_empty (cap : Nat) (r : TallyRow) (valid : TallyProject.Valid cap r)
    (moves : Complete r) (anchor m : Mask) (constant : Constant r anchor m) :
    visible r m=[] := by
  have no (v : Nat) (vm : v∈visible r m) : False := by
    obtain ⟨a,ha,hb⟩ := moves v (List.mem_filter.mp vm).1
    have all := (constant_exact r anchor m).mp constant
    have aa := all a ha
    have bb := all (Period.flipModel [v] a) hb
    have nd : (visible r m).Nodup := valid.1.filter _
    rw [flip_read (visible r m) nd v vm a] at bb
    cases bit : linear (visible r m) a <;> simp_all
  cases h : visible r m with
  | nil => rfl
  | cons v vs => exact False.elim (no v (h ▸ List.mem_cons_self))

theorem raw_all (cap : Nat) (r : TallyRow) (valid : TallyProject.Valid cap r) (moves : Complete r)
    (anchor : Mask) (a : Nat→Bool) : (raw cap r anchor).Holds a := by
  apply (raw_exact cap r anchor valid a).mpr
  intro m hm
  rw [constant_visible_empty cap r valid moves anchor m hm]
  rfl

theorem hull_empty (cap : Nat) (r : TallyRow) (valid : TallyProject.Valid cap r) (moves : Complete r)
    (anchor : Mask) : hull cap r anchor=[] := by
  have minimal := GuardBasis.compact_rowMinimal (raw cap r anchor) (raw_zero cap r anchor)
  have eq (a : Nat→Bool) : AffineSystem.Holds ([] : Equations) a↔(GuardBasis.compact (raw cap r anchor)).Holds a :=
    iff_of_true (fun _ em=>False.elim (List.not_mem_nil em)) ((GuardBasis.compact_exact _ a).mpr (raw_all cap r valid moves anchor a))
  have count := minimal [] eq
  rw [←hull_compact] at count
  exact List.length_eq_zero_iff.mp (Nat.le_zero.mp count)

def names (r q : TallyRow) : Mask := (TallyProject.names r.1++TallyProject.names q.1).dedup

theorem pack_names (cap : Nat) (r q : TallyRow) : TallyProject.names (Pair.pack cap r q).1=names r q := by
  simp [Pair.pack,Pair.vector,Pair.flatten,TallyProject.names,JointReach.align,JointReach.columns,names,List.map_map,Function.comp_def]

def meets (r q : TallyRow) (m : Mask) : Bool :=
  r.2.contains (Gram.read m.contains r.1) && q.2.contains (Gram.read m.contains q.1)

theorem meets_exact (r q : TallyRow) (m : Mask) : meets r q m=true↔Direction.Holds m.contains r ∧ Direction.Holds m.contains q := by
  simp only [meets,Bool.and_eq_true,List.contains_iff_mem,Direction.Holds]

def checkMove (r q : TallyRow) (v : Nat) (p : Nat×Nat) : Bool :=
  let m := [p.1,p.2]
  meets r q m && meets r q (Period.xorMask [v] m)

def check (r q : TallyRow) : Bool :=
  let ns := names r q
  let pairs := CliqueBalance.pairs ns
  ns.all fun v=>pairs.any (checkMove r q v)

theorem xor_flip (v : Nat) (m : Mask) : (Period.xorMask [v] m).contains=Period.flipModel [v] m.contains := by
  funext x
  rw [Period.xorMask_contains,Period.flipModel]
  cases [v].contains x <;> cases m.contains x <;> rfl

theorem check_complete (cap : Nat) (r q : TallyRow) (rv : TallyProject.Valid cap r) (qv : TallyProject.Valid cap q)
    (yes : check r q=true) : Complete (Pair.pack cap r q) := by
  intro v vm
  rw [pack_names] at vm
  obtain ⟨p,pm,hit⟩ := List.any_eq_true.mp (List.all_eq_true.mp yes v vm)
  obtain ⟨first,second⟩ := Bool.and_eq_true_iff.mp hit
  let m : Mask := [p.1,p.2]
  have one := (meets_exact r q m).mp first
  have two := (meets_exact r q (Period.xorMask [v] m)).mp second
  rw [xor_flip] at two
  exact ⟨m.contains,(Pair.pack_exact cap r q rv qv _).mpr one,(Pair.pack_exact cap r q rv qv _).mpr two⟩

theorem check_no_constraints (cap : Nat) (r q : TallyRow) (rv : TallyProject.Valid cap r) (qv : TallyProject.Valid cap q)
    (nonempty : names r q≠[]) (yes : check r q=true) : Pair.constraints cap r q=[] := by
  let packed := Pair.pack cap r q
  have valid := Pair.pack_valid cap r q rv qv
  have complete := check_complete cap r q rv qv yes
  have live : ∃ a,Direction.Holds a packed := by
    cases h : names r q with
    | nil => exact False.elim (nonempty h)
    | cons v rest =>
      have vm : v∈TallyProject.names packed.1 := by
        change v∈TallyProject.names (Pair.pack cap r q).1
        rw [pack_names,h]
        exact List.mem_cons_self
      obtain ⟨a,ha,hb⟩ := complete v vm
      exact ⟨a,ha⟩
  cases h : initial (Pair.budget cap) packed with
  | none => exact False.elim (((initial_none _ _ valid).mp h) live)
  | some anchor =>
    have empty := hull_empty (Pair.budget cap) packed valid complete anchor
    unfold Pair.constraints
    change (match initial (Pair.budget cap) packed with
      | none=>[⟨[],true⟩]
      | some anchor=>signed (hull (Pair.budget cap) packed anchor) anchor)=[]
    rw [h]
    change signed (hull (Pair.budget cap) packed anchor) anchor=[]
    rw [empty]
    rfl

#print axioms flip_read
#print axioms constant_visible_empty
#print axioms hull_empty
#print axioms check_complete
#print axioms check_no_constraints

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Move
