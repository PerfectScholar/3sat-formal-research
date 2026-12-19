import ResidualSharedXORFactors
import ResidualPrivateXORProjectionNative

namespace CanonicalResidual.PhaseJoin.SharedXORFactors

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (encNames encEqn encSystem)
open AffineDenialFusion (Query encQuery)
open PrivateXORProjection (Triple Loads names hidden check factored encTriple encLoads encFactored)

abbrev encFactors := encList encLoads
abbrev encState := encPair encQuery encFactors
private abbrev encRow := BatchBinary.encRow
private abbrev encLit := BatchBinary.encLit

theorem terms_poly : ComputableInPolyTime terms encLoads encCNF := by
  let first := fst encRow (encPair encRow encRow)
  let last := snd encRow (encPair encRow encRow)
  exact cons' first (cons' last.fst' (cons' last.snd' (const ([] : CNF Nat))))

private theorem awayTerm_poly : ComputableInPolyTime (fun p : Triple × Clause Nat => p.2.all fun l => !(names p.1).contains l.1)
    (encPair encTriple encRow) encBool := by
  let e := encPair encTriple encRow
  let p := fst e encLit
  let l := snd e encLit
  have hit := PrivateXORProjection.membership_poly.comp ((PrivateXORProjection.names_poly.comp p.fst').prod l.fst')
  exact allWithInput (test := fun (p : Triple × Clause Nat) (l : Literal Nat) => !(names p.1).contains l.1)
    (snd encTriple encRow) (bool_not.comp hit)

private theorem awayFactor_poly : ComputableInPolyTime
    (fun p : Triple × Loads => (terms p.2).all fun t => t.all fun l => !(names p.1).contains l.1)
    (encPair encTriple encLoads) encBool := by
  let e := encPair encTriple encLoads
  let p := fst e encRow
  let t := snd e encRow
  exact allWithInput (test := fun (p : Triple × Loads) (t : Clause Nat) => t.all fun l => !(names p.1).contains l.1)
    (terms_poly.comp (snd encTriple encLoads)) (awayTerm_poly.comp (p.fst'.prod t))

private theorem away_poly : ComputableInPolyTime away (encPair encTriple encFactors) encBool := by
  let e := encPair encTriple encFactors
  let p := fst e encLoads
  let f := snd e encLoads
  exact allWithInput (test := fun (p : Triple × List Loads) (f : Loads) => (terms f).all fun t =>
    t.all fun l => !(names p.1).contains l.1) (snd encTriple encFactors) (awayFactor_poly.comp (p.fst'.prod f))

private theorem emits_poly : ComputableInPolyTime (fun q : Query => (factored q).2.2) encQuery encLoads :=
  ((snd encSystem (encPair encCNF encLoads)).snd').comp PrivateXORProjection.factored_poly

private theorem step_poly : ComputableInPolyTime step encState encState := by
  let q := fst encQuery encFactors
  let fs := snd encQuery encFactors
  let data := PrivateXORProjection.factored_poly.comp q
  let test := bool_and' (PrivateXORProjection.check_poly.comp q) (away_poly.comp
    ((PrivateXORProjection.hidden_poly.comp q).prod fs))
  let update := (data.fst'.prod data.snd'.fst').prod (cons' data.snd'.snd' fs)
  exact test.ite update id'

theorem framed_list_bound {A : Type} (enc : A ↪ List Bool) (xs : List A) (cap : Nat)
    (each : ∀ x ∈ xs, (enc x).length ≤ cap) : (encList enc xs).length ≤ xs.length * (2*cap+1) := by
  rw [length_encList]
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have head := each x List.mem_cons_self
    have tail := ih (fun y h => each y (List.mem_cons_of_mem _ h))
    change 2*(enc x).length+1 + (xs.map fun a => 2*(enc a).length+1).sum ≤ (xs.length+1)*(2*cap+1)
    calc
      _ ≤ (2*cap+1) + xs.length*(2*cap+1) :=
        Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 head) 1) tail
      _ = _ := by
        simpa only [Nat.add_mul,Nat.one_mul] using Nat.add_comm (2*cap+1) (xs.length*(2*cap+1))

private theorem source_size {q r : Query} (a : r.1.Sublist q.1) (b : r.2.Sublist q.2) : (encQuery r).length ≤ (encQuery q).length := by
  have leF : (encSystem r.1).length ≤ (encSystem q.1).length := length_encList_sublist encEqn a
  have leC : (encCNF r.2).length ≤ (encCNF q.2).length := length_encList_sublist encRow b
  simp only [encQuery,length_encPair]
  omega

theorem normalize_poly : ComputableInPolyTime normalize encQuery encState := by
  let count := (length_list encEqn).comp (fst encSystem encCNF)
  have budget : PolyBounded (fun q : Query => (encQuery q).length) (fun q => q.1.length) := by
    simpa only [Function.comp_apply,encUnary_apply,List.length_replicate] using count.polyBounded_length
  obtain ⟨c,d,bits⟩ := emits_poly.polyBounded_length.exists_le
  have eachSize : PolyBounded (fun q : Query => (encQuery q).length) (fun q => c * ((encQuery q).length+1)^d) :=
    PolyBounded.of_forall_le c d (fun _ => le_rfl)
  have stateSize := (((PolyBounded.const 2).mul PolyBounded.self).add (.const 1)).add
    (budget.mul (((PolyBounded.const 2).mul eachSize).add (.const 1)))
  refine iterateWith (par := id) (step := fun (_ : Query) => step) id' count (id'.prod (const ([] : List Loads)))
    (step_poly.comp (snd encQuery encState)) stateSize ?_
  intro q i hi
  let s := step^[i] (initial q)
  obtain ⟨F,C,length,source⟩ := iterate_scope q i
  have remaining : (encQuery s.1).length ≤ (encQuery q).length := source_size F C
  have each f (hf : f ∈ s.2) : (encLoads f).length ≤ c * ((encQuery q).length+1)^d := by
    obtain ⟨r,F',C',rfl⟩ := source f hf
    exact (bits r).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right (source_size F' C') 1) _))
  have stored := (framed_list_bound encLoads s.2 _ each).trans (Nat.mul_le_mul_right _ (length.trans hi))
  change (encState s).length ≤ 2*(encQuery q).length+1 + q.1.length*(2*(c*((encQuery q).length+1)^d)+1)
  rw [length_encPair]
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left _ remaining) _) stored

end CanonicalResidual.PhaseJoin.SharedXORFactors

#print axioms CanonicalResidual.PhaseJoin.SharedXORFactors.normalize_poly
