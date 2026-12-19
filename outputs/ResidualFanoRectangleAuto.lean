import ResidualFanoRectangleNative

namespace CanonicalResidual.NAE.FanoIndex.Overlap.Components.Rectangle.Auto

open Cslib.Logic.PL
open CanonicalResidual.ProjectionWidth

set_option maxHeartbeats 2150000
set_option maxRecDepth 7000

abbrev Indexed := CNF Nat × Index

def frame (first other : Entry) : Core :=
  ((first.1.1,first.1.2,other.1.1),other.1.2)

def anchored (q : Index × Entry) : List Core :=
  (q.1.filter fun e => e.2 == q.2.2).map (frame q.2)

def candidates (idx : Index) : List Core :=
  (idx.flatMap fun e => anchored (idx,e)).dedup

def readIndex (f : CNF Nat) : Index := index (GlobalCut.recover f)

def bankAt (q : Indexed × Core) : Bank := (q.2,findPorts (q.1.2,q.2))

def attempt (q : Indexed × Core) : Option Bool :=
  let found := bankAt q
  if active found.2 then CommonPivot.tryCommon (applyBank (q.1.1,found)) else none

def select (q : Indexed) : Option Core :=
  (candidates q.2).find? fun k => (attempt (q,k)).isSome

def scan (q : Indexed) : Option Bool :=
  (select q).elim none (fun k => attempt (q,k))

def run (f : CNF Nat) : Option Bool :=
  match CommonPivot.tryCommon f with
  | some b => some b
  | none => scan (f,readIndex f)

theorem candidates_iff {idx : Index} {k : Core} :
    k ∈ candidates idx ↔ ∃ p, ((firstEdges k).1,p) ∈ idx ∧ ((firstEdges k).2,p) ∈ idx := by
  constructor
  · intro known
    obtain ⟨first,hFirst,inner⟩ := List.mem_flatMap.mp (List.mem_dedup.mp known)
    obtain ⟨other,chosen,rfl⟩ := List.mem_map.mp inner
    obtain ⟨hOther,same⟩ := List.mem_filter.mp chosen
    obtain ⟨⟨a,b⟩,p⟩ := first
    obtain ⟨⟨c,d⟩,q⟩ := other
    have bind : q = p := beq_iff_eq.mp same
    subst q
    exact ⟨p,hFirst,hOther⟩
  · rintro ⟨p,hFirst,hOther⟩
    obtain ⟨⟨a,b,c⟩,d⟩ := k
    exact List.mem_dedup.mpr (List.mem_flatMap.mpr
      ⟨((a,b),p),hFirst,List.mem_map.mpr ⟨((c,d),p),List.mem_filter.mpr ⟨hOther,by simp⟩,rfl⟩⟩)

theorem active_candidate {f : CNF Nat} {k : Core} (good : active (rawBank (f,k)).2 = true) :
    k ∈ candidates (readIndex f) := by
  have nonempty := ((active_iff _).mp good).1
  change columnPorts (readIndex f,firstEdges k) ≠ [] at nonempty
  cases h : columnPorts (readIndex f,firstEdges k) with
  | nil => exact (nonempty h).elim
  | cons p rest =>
    have found : p ∈ columnPorts (readIndex f,firstEdges k) := h.symm ▸ List.mem_cons_self
    obtain ⟨first,other⟩ := columnPorts_iff.mp found
    exact candidates_iff.mpr ⟨p,first,other⟩

theorem candidates_size (idx : Index) : (candidates idx).length ≤ idx.length ^ 2 := by
  have inner (e : Entry) : (anchored (idx,e)).length ≤ idx.length := by
    simpa only [anchored,List.length_map] using (List.length_filter_le
      (p := fun t : Entry => t.2 == e.2) (l := idx))
  have outer (work : Index) :
      (work.flatMap fun e => anchored (idx,e)).length ≤ work.length*idx.length := by
    induction work with
    | nil => simp
    | cons e rest ih =>
      simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.add_mul,Nat.one_mul]
      exact (Nat.add_le_add (inner e) ih).trans (Nat.add_comm _ _).le
  exact (List.dedup_sublist _).length_le.trans (by simpa [candidates,pow_two] using outer idx)

theorem raw_candidates_size (f : CNF Nat) : (candidates (readIndex f)).length ≤ 36*f.length^2 := by
  have rows : (GlobalCut.recover f).length ≤ f.length := by
    unfold GlobalCut.recover
    rw [List.length_map]
    exact List.length_filter_le ..
  have tags : (readIndex f).length ≤ 6*f.length := by
    unfold readIndex
    rw [index_count (GlobalCut.recover_width f)]
    exact Nat.mul_le_mul_left _ rows
  refine (candidates_size _).trans ?_
  rw [show 36*f.length^2 = (6*f.length)^2 by ring]
  exact Nat.pow_le_pow_left tags 2

theorem attempt_eq {f : CNF Nat} {k : Core} (good : active (rawBank (f,k)).2 = true) :
    attempt ((f,readIndex f),k) = Rectangle.solve (f,k) := by
  change (if active (rawBank (f,k)).2 then CommonPivot.tryCommon (applyBank (f,rawBank (f,k))) else none) = _
  rw [ite_eq_left good]
  rfl

theorem attempt_exact {f : CNF Nat} {k : Core} {b : Bool}
    (hit : attempt ((f,readIndex f),k) = some b) : b = true ↔ f.Satisfiable := by
  by_cases h : active (rawBank (f,k)).2 = true
  · rw [attempt_eq h] at hit
    exact Rectangle.solve_exact hit
  · have nope : attempt ((f,readIndex f),k) = none := by
      change (if active (rawBank (f,k)).2 then _ else _) = _
      rw [ite_eq_right h]
    rw [nope] at hit
    cases hit

theorem scan_defined_iff (q : Indexed) :
    (scan q).isSome = true ↔ ∃ k ∈ candidates q.2,(attempt (q,k)).isSome = true := by
  cases found : select q with
  | none =>
    have unavailable (k : Core) (used : k ∈ candidates q.2) :
        ¬ (attempt (q,k)).isSome = true := List.find?_eq_none.mp found k used
    simp only [scan,found,Option.elim_none,Option.isSome_none,Bool.false_eq_true,false_iff,
      not_exists]
    intro k h
    exact unavailable k h.1 h.2
  | some k =>
    have accepted : (attempt (q,k)).isSome = true :=
      List.find?_some (p := fun k => (attempt (q,k)).isSome) found
    rw [scan,found,Option.elim_some,accepted]
    exact ⟨fun _ => ⟨k,List.mem_of_find?_eq_some found,accepted⟩,fun _ => rfl⟩

private theorem scan_exact {f : CNF Nat} {b : Bool}
    (hit : scan (f,readIndex f) = some b) : b = true ↔ f.Satisfiable := by
  unfold scan at hit
  cases picked : select (f,readIndex f) with
  | none => simp [picked] at hit
  | some k => exact attempt_exact (by simpa only [picked,Option.elim_some] using hit)

private theorem direct_exact {f : CNF Nat} {b : Bool} (hit : CommonPivot.tryCommon f = some b) :
    b = true ↔ f.Satisfiable :=
  (CommonPivot.tryPivot_sound hit).2.trans
    (exists_congr (fun a => Bool.eq_iff_iff.mp (LocalBinary.start_eval f a)))

theorem run_exact {f : CNF Nat} {b : Bool} (hit : run f = some b) : b = true ↔ f.Satisfiable := by
  cases raw : CommonPivot.tryCommon f with
  | none => exact scan_exact (by simpa only [run,raw] using hit)
  | some c =>
    have agrees : some c = some b := by simpa only [run,raw] using hit
    exact direct_exact (raw.trans agrees)

theorem run_retains_direct {f : CNF Nat} {b : Bool} (hit : CommonPivot.tryCommon f = some b) :
    run f = some b := by simp only [run,hit]

theorem run_preserves_core {f : CNF Nat} {k : Core} {b : Bool}
    (activeCore : active (rawBank (f,k)).2 = true) (hit : Rectangle.solve (f,k) = some b) :
    run f = some b := by
  have existsResult : (run f).isSome = true := by
    have pass : (attempt ((f,readIndex f),k)).isSome = true := by
      simp only [attempt_eq activeCore,hit,Option.isSome_some]
    have accepts := (scan_defined_iff (f,readIndex f)).mpr ⟨k,active_candidate activeCore,pass⟩
    cases raw : CommonPivot.tryCommon f <;> simp [run,raw,accepts]
  cases answer : run f with
  | none => simp [answer] at existsResult
  | some other =>
    have equal := Bool.eq_iff_iff.mpr ((run_exact answer).trans (Rectangle.solve_exact hit).symm)
    exact congrArg some equal

theorem run_decides_binary_leftover {f : CNF Nat} {k : Core}
    (good : active (rawBank (f,k)).2 = true)
    (width : LocalBinary.Binary (leftover (f,region (rawBank (f,k))))) :
    ∃ b, run f = some b ∧ (b = true ↔ f.Satisfiable) := by
  obtain ⟨b,h,sound⟩ := decides_when_binary_leftover good width
  exact ⟨b,run_preserves_core good h,sound⟩

theorem run_family_decided {base : CNF Nat} (binary : LocalBinary.Binary base) (k : Core)
    {ports : Ports} (nonempty : active ports = true) :
    ∃ b, run (source base k ports) = some b ∧ (b = true ↔ (source base k ports).Satisfiable) :=
  run_decides_binary_leftover (buffered_active binary nonempty) (family_leftover_binary binary k ports)

end CanonicalResidual.NAE.FanoIndex.Overlap.Components.Rectangle.Auto
