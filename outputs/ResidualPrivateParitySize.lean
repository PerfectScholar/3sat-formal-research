import ResidualPrivateParityDiscovery
import ResidualPhaseAffineProjectionNative
import ResidualAffineDenialFusionNative

namespace CanonicalResidual.PhaseJoin.PrivateParity

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM
open AffineRows (Eqn encEqn encSystem)
open AffineDenialFusion (Query encQuery)

private abbrev encLit := BatchBinary.encLit
private abbrev encRow := BatchBinary.encRow

private theorem append_bits {A : Type} (enc : A ↪ List Bool) (a b : List A) :
    (encList enc (a ++ b)).length = (encList enc a).length + (encList enc b).length := by
  simp only [length_encList,List.map_append,List.sum_append]

private def literalBits (p : Clause Nat) : Nat := (encRow p).length

private theorem literalBits_append (a b : Clause Nat) : literalBits (a ++ b) = literalBits a + literalBits b :=
  append_bits encLit a b

private theorem cnf_bits (f : CNF Nat) : (encCNF f).length = 2*literalBits f.flatten + f.length := by
  induction f with
  | nil => rfl
  | cons c cs ih =>
    change (encList encRow (c::cs)).length = 2*literalBits (c::cs : CNF Nat).flatten + (c::cs : CNF Nat).length
    rw [encList_cons,List.length_append,length_frame]
    change 2*literalBits c + 1 + (encCNF cs).length = _
    rw [ih,List.flatten_cons,literalBits_append,List.length_cons]
    omega

private theorem partition_bits (ns : List Nat) (f : CNF Nat) :
    literalBits (exterior (ns,f)).flatten + literalBits ((guards (ns,f)).flatMap Prod.snd) ≤ literalBits f.flatten := by
  induction f with
  | nil => exact Nat.le_refl _
  | cons c cs ih =>
    rcases eq : outside (ns,c) with _ | _
    · have ext : exterior (ns,c::cs) = exterior (ns,cs) := by simp [exterior,eq]
      have gs : guards (ns,c::cs) = entry (ns,c) :: guards (ns,cs) := by simp [guards,eq]
      have kept : literalBits (entry (ns,c)).2 ≤ literalBits c :=
        length_encList_sublist encLit (List.filter_sublist (l := c))
      rw [ext,gs,List.flatMap_cons,List.flatten_cons,literalBits_append,literalBits_append]
      omega
    · have ext : exterior (ns,c::cs) = c :: exterior (ns,cs) := by simp [exterior,eq]
      have gs : guards (ns,c::cs) = guards (ns,cs) := by simp [guards,eq]
      rw [ext,gs,List.flatten_cons,List.flatten_cons,literalBits_append,literalBits_append]
      omega

private theorem extra_bounds (e : Eqn) (gs : Guards) : (extra e gs).length ≤ 1 ∧
    literalBits (extra e gs).flatten ≤ literalBits (gs.flatMap Prod.snd) := by
  unfold extra
  split
  · exact ⟨by decide,Nat.zero_le _⟩
  · simp only [List.length_singleton,List.flatten_singleton,le_refl,true_and]
    exact length_encList_sublist encLit (List.dedup_sublist _)

private theorem project_bits (p : Candidate) : (encCNF (projectRow p).2).length ≤ (encCNF p.1.2).length+1 := by
  let ns := p.2.vars
  let gs := guards (ns,p.1.2)
  have maxl : (exterior (ns,p.1.2)).length ≤ p.1.2.length := List.length_filter_le _ _
  have combined := partition_bits ns p.1.2
  change literalBits (exterior (ns,p.1.2)).flatten + literalBits (gs.flatMap Prod.snd) ≤ literalBits p.1.2.flatten at combined
  obtain ⟨one,keep⟩ := extra_bounds p.2 gs
  rw [cnf_bits,cnf_bits]
  change 2*literalBits (exterior (ns,p.1.2) ++ extra p.2 gs).flatten +
    (exterior (ns,p.1.2) ++ extra p.2 gs).length ≤ _
  rw [List.flatten_append,literalBits_append,List.length_append]
  omega

theorem step_bits (q : Query) : (encQuery (step q)).length ≤ (encQuery q).length+1 := by
  have affine := length_encList_sublist encEqn (step_rows q)
  have ordinary : (encCNF (step q).2).length ≤ (encCNF q.2).length+1 := by
    cases h : eligible q with
    | none => simp [step,h]
    | some e => simpa only [step,h,Option.elim_some] using project_bits (q,e)
  change (encSystem (step q).1).length ≤ (encSystem q.1).length at affine
  simp only [encQuery,length_encPair]
  omega

private theorem iterate_bits (q : Query) (i : Nat) : (encQuery (step^[i] q)).length ≤ (encQuery q).length+i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact (step_bits _).trans (by omega)

theorem iterate_bound (q : Query) (i : Nat) (within : i ≤ q.1.length) :
    (encQuery (step^[i] q)).length ≤ 2*(encQuery q).length := by
  have rows := within.trans (length_le_length_encList encEqn q.1)
  change i ≤ (encSystem q.1).length at rows
  have input : (encSystem q.1).length ≤ (encQuery q).length := by
    simp only [encQuery,length_encPair]
    omega
  exact (iterate_bits q i).trans (by omega)

end CanonicalResidual.PhaseJoin.PrivateParity

#print axioms CanonicalResidual.PhaseJoin.PrivateParity.iterate_bound
