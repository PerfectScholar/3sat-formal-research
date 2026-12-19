import ResidualColourNeighbourhoodBoundaryNAEOneBoundaryNative

namespace CanonicalResidual.NAE.LowOccurrence.NeutralWires.OneBoundary

open Cslib.Logic.PL
open TwoTerminal (Names localRows mem_local)
open CanonicalResidual.BinaryTorsoPath.Articulation
  (Query query regions active_iff region_closed)
open CanonicalResidual.TwoTerminal.SignedIncidence.Components
  (atSeed discover_mem seed_hit seed_catalogued)
open CanonicalResidual.NAE.LowOccurrence.NeutralWires.FanoAttachments (Adjacent adjacent_relabel_iff)
open PhaseJoin.Cofactor

set_option maxRecDepth 19800
set_option maxHeartbeats 5800000

def attachmentName (name : Nat → Nat) (x i : Nat) : Nat := name (JointFixed.atSite x i)

def attachmentPrivate (name : Nat → Nat) (x : Nat) : Names :=
  (List.range 8).map (fun i => attachmentName name x (i+1))

def attachmentQuery (f : Formula) (name : Nat → Nat) (x : Nat) : Query :=
  ((JointFixed.padded f).relabel name,attachmentName name x 0)

theorem attachment_private_mem {name : Nat → Nat} {x v : Nat} :
    v ∈ attachmentPrivate name x ↔ ∃ i : Fin 9, i.val ≠ 0 ∧ v = attachmentName name x i.val := by
  constructor
  · intro h
    obtain ⟨i,small,rfl⟩ := List.mem_map.mp h
    have bound := List.mem_range.mp small
    exact ⟨⟨i+1,by omega⟩,by simp,rfl⟩
  · rintro ⟨i,nonzero,rfl⟩
    have small : i.val-1 < 8 := by have := i.isLt; omega
    have next : i.val-1+1 = i.val := by omega
    exact List.mem_map.mpr ⟨i.val-1,List.mem_range.mpr small,by rw [next]⟩

private theorem pattern_live : ∀ i : Fin 9, i.val ∈ JointFixed.pattern.vars := by decide +kernel

private theorem pattern_paths : ∀ i : Fin 9, i.val ≠ 0 →
    i = 1 ∨ Adjacent JointFixed.pattern 1 i.val ∨
      ∃ j : Fin 9, j.val ≠ 0 ∧ Adjacent JointFixed.pattern 1 j.val ∧
        Adjacent JointFixed.pattern j.val i.val := by
  intro i off
  fin_cases i
  · exact (off rfl).elim
  · exact .inl rfl
  · refine .inr (.inr ⟨4,by decide,?_,?_⟩) <;> (unfold Adjacent JointFixed.pattern; decide +kernel)
  · refine .inr (.inr ⟨4,by decide,?_,?_⟩) <;> (unfold Adjacent JointFixed.pattern; decide +kernel)
  all_goals
    refine .inr (.inl ?_)
    unfold Adjacent JointFixed.pattern
    decide +kernel

private theorem patch_in_source {f : Formula} {x : Nat} (root : x ∈ f.distinctVars) :
    JointFixed.patch x ⊆ JointFixed.padded f :=
  fun _ used => List.mem_append_right _ (List.mem_flatMap.mpr ⟨x,root,used⟩)

private theorem attachment_live {f : Formula} {name : Nat → Nat} {x : Nat}
    (root : x ∈ f.distinctVars) (i : Fin 9) :
    attachmentName name x i.val ∈ (attachmentQuery f name x).1.distinctVars := by
  apply CNF.mem_distinctVars.mpr
  rw [attachmentQuery,JointFixed.variable_relabel]
  apply List.mem_map_of_mem
  obtain ⟨r,found,b,lit⟩ := CNF.mem_vars.mp (pattern_live i)
  exact CNF.mem_vars.mpr ⟨r.relabel (JointFixed.atSite x),patch_in_source root (List.mem_map_of_mem found),b,
    List.mem_map_of_mem lit⟩

private theorem attachment_active {f : Formula} {name : Nat → Nat} {x : Nat}
    (injective : Function.Injective name) (root : x ∈ f.distinctVars) {i : Fin 9} (off : i.val ≠ 0) :
    attachmentName name x i.val ∈ Blocks.active (query (attachmentQuery f name x)) :=
  (active_iff ..).mpr ⟨attachment_live root i,fun eq => off (JointFixed.indices_left x (injective eq))⟩

private theorem incident_in_patch {f : Formula} {name : Nat → Nat} {x : Nat}
    (injective : Function.Injective name) (root : x ∈ f.distinctVars) {r : Row}
    (hit : r ∈ localRows (attachmentQuery f name x).1 (attachmentPrivate name x)) :
    r ∈ (JointFixed.patch x).relabel name := by
  obtain ⟨used,l,hl,atPrivate⟩ := mem_local.mp hit
  obtain ⟨i,off,atName⟩ := attachment_private_mem.mp atPrivate
  obtain ⟨before,original,rfl⟩ := List.mem_map.mp used
  obtain ⟨raw,seen,rfl⟩ := List.mem_map.mp hl
  have eq : raw.1 = JointFixed.atSite x i.val := injective atName
  have inHit : before ∈ hitRows (JointFixed.padded f) (JointFixed.atSite x i.val) :=
    mem_hitRows.mpr ⟨original,List.contains_iff_mem.mpr (eq ▸ List.mem_map_of_mem (f := Prod.fst) seen)⟩
  rw [JointFixed.private_hit root off] at inHit
  exact List.mem_map_of_mem (mem_hitRows.mp inHit).1

private theorem attachment_scope_closed {f : Formula} {name : Nat → Nat} {x : Nat}
    (injective : Function.Injective name) (root : x ∈ f.distinctVars) :
    Blocks.Closed (query (attachmentQuery f name x)) (attachmentPrivate name x) := by
  intro r used l listed permitted
  obtain ⟨before,inPatch,rfl⟩ := List.mem_map.mp (incident_in_patch injective root used)
  obtain ⟨raw,seen,rfl⟩ := List.mem_map.mp listed
  obtain ⟨i,small,eq⟩ := JointFixed.patch_owns_name inPatch (List.mem_map_of_mem (f := Prod.fst) seen)
  have away : i ≠ 0 := by
    intro zero
    rw [zero] at eq
    change name raw.1 ∈ ((attachmentQuery f name x).1.distinctVars.filter
      (fun v => v != attachmentName name x 0)) at permitted
    have different := (List.mem_filter.mp permitted).2
    simp [attachmentName,eq] at different
  exact attachment_private_mem.mpr ⟨⟨i,small⟩,away,congrArg name eq⟩

private theorem closed_reach {q : Trim.Query} {s : Names} (closed : Blocks.Closed q s)
    {v : Nat} (seed : v ∈ s) (k : Nat) : Blocks.reach k q v ⊆ s := by
  induction k with
  | zero => exact fun _ used => (List.mem_singleton.mp used).symm ▸ seed
  | succ k ih =>
    intro x used
    rw [Blocks.reach_succ] at used
    rcases (Blocks.mem_grow.mp used).2 with before | near
    · exact ih before
    · obtain ⟨r,stays,b,lit⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp near)
      obtain ⟨listed,t,inR,reach⟩ := mem_local.mp stays
      exact closed r (mem_local.mpr ⟨listed,t,inR,ih reach⟩) (x,b) lit
        (Blocks.mem_active.mp (Blocks.mem_grow.mp used).1).2

private theorem adjacency_lift {f : Formula} {name : Nat → Nat} {x i j : Nat}
    (injective : Function.Injective name) (old : x ∈ f.distinctVars)
    (linked : Adjacent JointFixed.pattern i j) :
    Adjacent (attachmentQuery f name x).1 (attachmentName name x i) (attachmentName name x j) := by
  obtain ⟨r,listed,atI,atJ⟩ :=
    (adjacent_relabel_iff _ (JointFixed.indices_left x) i j).mpr linked
  exact (adjacent_relabel_iff _ injective _ _).mpr ⟨r,patch_in_source old listed,atI,atJ⟩

theorem renamed_attachment_region {f : Formula} {name : Nat → Nat} {x : Nat}
    (injective : Function.Injective name) (root : x ∈ f.distinctVars) :
    ∃ s ∈ selected (attachmentQuery f name x),
      (∀ v, v ∈ s ↔ v ∈ attachmentPrivate name x) ∧ armAccepts ((attachmentQuery f name x).1,s) = true := by
  let q := attachmentQuery f name x
  let seed := attachmentName name x 1
  let s := atSeed (query q) seed
  have active : seed ∈ Blocks.active (query q) := attachment_active injective root (i := 1) (by decide)
  have listed : s ∈ regions q := discover_mem.mpr (seed_catalogued active)
  have seedScope : seed ∈ attachmentPrivate name x :=
    attachment_private_mem.mpr ⟨1,by decide,rfl⟩
  have within : s ⊆ attachmentPrivate name x := fun _ seen =>
    closed_reach (attachment_scope_closed injective root) seedScope _ ((Blocks.offer_mem active).mp seen)
  have step {i j : Fin 9} (inside : attachmentName name x i.val ∈ s) (notRoot : j.val ≠ 0)
      (adj : Adjacent JointFixed.pattern i.val j.val) : attachmentName name x j.val ∈ s := by
    obtain ⟨r,used,a,b⟩ := adjacency_lift injective root adj
    obtain ⟨l,atL,lName⟩ := List.mem_map.mp a
    obtain ⟨k,atK,kName⟩ := List.mem_map.mp b
    have side : r ∈ localRows q.1 s := mem_local.mpr ⟨used,l,atL,lName.symm ▸ inside⟩
    have apart : attachmentName name x j.val ≠ q.2 :=
      fun eq => notRoot (JointFixed.indices_left x (injective eq))
    exact kName ▸ region_closed listed side atK (fun eq => apart (kName.symm.trans eq))
  have covers : attachmentPrivate name x ⊆ s := by
    intro v outside
    obtain ⟨i,notZero,rfl⟩ := attachment_private_mem.mp outside
    have start : seed ∈ s := seed_hit active
    rcases pattern_paths i notZero with rfl | direct | ⟨j,jOff,first,second⟩
    · exact start
    · exact step (i := 1) start notZero direct
    · exact step (step (i := 1) start jOff first) notZero second
  have nodup : s.Nodup := Blocks.block_unique (seed_catalogued active)
  have size : s.length ≤ 8 := by simpa [attachmentPrivate] using nodup.length_le_of_subset within
  have fit : fits s = true := decide_eq_true size
  have known : s ∈ selected q := List.mem_filter.mpr ⟨listed,fit⟩
  have patchSat : ((JointFixed.patch x).relabel name).NAESatisfiable := by
    apply (CNF.naeSatisfiable_relabel injective _).mpr
    apply (CNF.naeSatisfiable_relabel (JointFixed.indices_left x) _).mpr
    exact ⟨fun i => decide (4 ≤ i),by decide +kernel⟩
  obtain ⟨a,model⟩ := patchSat
  have branch : (localRows q.1 s).NAESatisfiable := by
    refine ⟨a,(models_iff ..).mpr ?_⟩
    intro r used
    obtain ⟨source,l,lit,inside⟩ := mem_local.mp used
    exact (models_iff ..).mp model r (incident_in_patch injective root (mem_local.mpr ⟨source,l,lit,within inside⟩))
  exact ⟨s,known,fun _ => ⟨fun h => within h,fun h => covers h⟩,(arm_accepts_exact listed fit).mpr branch⟩

theorem renamed_padded_peels {f : Formula} {name : Nat → Nat} {x : Nat}
    (injective : Function.Injective name) (root : x ∈ f.distinctVars) :
    peel ((JointFixed.padded f).relabel name) ≠ none := by
  intro none
  have live := attachment_live (name := name) root 0
  obtain ⟨s,used,_,_⟩ := renamed_attachment_region injective root
  have no : selected (attachmentQuery f name x) = [] := (peel_none _).mp none _ live
  rw [no] at used
  exact List.not_mem_nil used

#print axioms attachment_private_mem
#print axioms renamed_attachment_region
#print axioms renamed_padded_peels

end CanonicalResidual.NAE.LowOccurrence.NeutralWires.OneBoundary
