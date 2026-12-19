import ResidualAffinePhaseMaskSeedBinary
import ResidualAffineSharedEliminationUpdate
import ResidualScopeGuardImplicationTable

namespace CanonicalResidual.AffinePreparedDenialTerminal

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin
open PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors
open PhaseJoin.AffineClauseVolume (Satisfiable)
open PinSummary.ExteriorScope
open AffineSharedElimination.Update (Book prepare)

set_option maxRecDepth 22000
set_option maxHeartbeats 4000000

def catalog (b : Book) : SeedBinary.Catalog :=
  (b.1,b.1.map (SignedAffineStamps.stamp b.2.1 b.1))

theorem catalog_eq (f : XORSAT.System) : catalog (prepare f) = SeedBinary.data f := rfl

def covered (d : SeedBinary.Catalog) (f : CNF Nat) : Bool :=
  f.distinctVars.all d.1.contains

def key (d : SeedBinary.Catalog) (r : Clause Nat) : XORSAT.System :=
  (r.map (SeedBinary.read d)).dedup

def demands (d : SeedBinary.Catalog) (f : CNF Nat) : List XORSAT.System :=
  (f.map (key d)).dedup

def pieces (ds : List XORSAT.System) : List (Option (CNF Nat)) :=
  ds.map SeedBinary.encode

def packed (xs : List (Option (CNF Nat))) : CNF Nat :=
  (xs.flatMap (fun p => p.getD [])).dedup

def ready (xs : List (Option (CNF Nat))) : Bool := xs.all Option.isSome

def terminal (xs : List (Option (CNF Nat))) : Option Bool :=
  if (GuardImplicationTable.build (packed xs)).1 then some false
  else if ready xs then some true else none

def solve (b : Book) (f : CNF Nat) : Option Bool :=
  let d := catalog b
  if covered d f then terminal (pieces (demands d f)) else none

theorem demands_count (d : SeedBinary.Catalog) (f : CNF Nat) :
    (demands d f).length ≤ f.length := by
  exact (List.dedup_sublist _).length_le.trans (List.length_map _).le

theorem demands_exact {F : XORSAT.System} {seed model : Nat → Bool}
    (reads : SeedBinary.Reads F seed model) {f : CNF Nat}
    (covers : covered (SeedBinary.data F) f = true) :
    (∀ d ∈ demands (SeedBinary.data F) f, ¬ d.Holds seed) ↔ f.eval model = true := by
  have named (r : Clause Nat) (hr : r ∈ f) (l : Literal Nat) (hl : l ∈ r) :
      l.1 ∈ XORSAT.labels F := by
    have seen : l.1 ∈ f.distinctVars :=
      CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,hr,l.2,hl⟩)
    exact List.contains_iff_mem.mp (List.all_eq_true.mp covers _ seen)
  have local_ (r : Clause Nat) (hr : r ∈ f) :
      ¬ (key (SeedBinary.data F) r).Holds seed ↔ r.eval model = true := by
    have same : (key (SeedBinary.data F) r).Holds seed ↔ AffineSystem.Holds (r.map (SeedBinary.read (SeedBinary.data F))) seed := by
      simp only [key,AffineSystem.Holds,List.mem_dedup]
    rw [same,SeedBinary.denial_exact reads r (named r hr)]
    cases r.eval model <;> simp
  simp only [demands,List.mem_dedup,List.forall_mem_map,CNF.eval_eq_true_iff]
  exact forall_congr' (fun r => forall_congr' (local_ r))

theorem packed_exact (ds : List XORSAT.System) (a : Nat → Bool) :
    (packed (pieces ds)).eval a = true ↔
      ∀ d ∈ ds,∀ out,SeedBinary.encode d = some out → ¬ d.Holds a := by
  simp only [packed,pieces,CNF.eval_eq_true_iff,List.mem_dedup,List.forall_mem_flatMap,List.forall_mem_map]
  apply forall_congr'
  intro d
  apply forall_congr'
  intro _
  cases hit : SeedBinary.encode d with
  | none => simp
  | some out =>
    simp only [Option.getD_some,Option.some.injEq]
    constructor
    · intro good candidate same
      subst candidate
      exact (SeedBinary.encode_exact hit a).mp ((CNF.eval_eq_true_iff ..).mpr good)
    · intro good
      exact (CNF.eval_eq_true_iff ..).mp ((SeedBinary.encode_exact hit a).mpr (good out rfl))

theorem packed_width (ds : List XORSAT.System) : ∀ r ∈ packed (pieces ds),r.length ≤ 2 := by
  intro r used
  obtain ⟨q,hq,hr⟩ := List.mem_flatMap.mp (List.mem_dedup.mp used)
  obtain ⟨d,_,rfl⟩ := List.mem_map.mp hq
  cases hit : SeedBinary.encode d with
  | none => simp [hit] at hr
  | some out => exact SeedBinary.encode_width hit r (by simpa [hit] using hr)

theorem packed_count (ds : List XORSAT.System) : (packed (pieces ds)).length ≤ 4 * ds.length := by
  have bound (xs : List XORSAT.System) : ((pieces xs).flatMap (fun p => p.getD [])).length ≤ 4 * xs.length := by
    induction xs with
    | nil => simp [pieces]
    | cons d xs ih =>
      have block : ((SeedBinary.encode d).getD []).length ≤ 4 := by
        cases hit : SeedBinary.encode d with
        | none => simp
        | some out => exact SeedBinary.encode_count hit
      simp only [pieces,List.map_cons,List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_succ] at *
      omega
  exact (List.dedup_sublist _).length_le.trans (bound ds)

theorem packed_complete {ds : List XORSAT.System} (all : ready (pieces ds) = true)
    (a : Nat → Bool) : (packed (pieces ds)).eval a = true ↔ ∀ d ∈ ds, ¬ d.Holds a := by
  rw [packed_exact]
  refine ⟨fun h d hd => ?_,fun h d hd _ _ => h d hd⟩
  have available : (SeedBinary.encode d).isSome = true :=
    List.all_eq_true.mp all _ (List.mem_map_of_mem hd)
  obtain ⟨out,found⟩ := Option.isSome_iff_exists.mp available
  exact h d hd out found

theorem solve_exact {F : XORSAT.System} (live : XORSAT.Satisfiable F)
    {f : CNF Nat} {b : Bool} (found : solve (prepare F) f = some b) :
    b = true ↔ Satisfiable (F,f) := by
  unfold solve at found
  rw [catalog_eq] at found
  dsimp only at found
  split at found
  · rename_i covers
    let ds := demands (SeedBinary.data F) f
    let ps := pieces ds
    have width := packed_width ds
    have conflict : (GuardImplicationTable.build (packed ps)).1 = true ↔ ¬ (packed ps).Satisfiable :=
      GuardImplicationTable.conflict_exact width
    have relax (a : Nat → Bool) (affine : F.Holds a) (ordinary : f.eval a = true) :
        (packed ps).eval a = true := by
      have reads : SeedBinary.Reads F a a := fun _ hv => SignedAffineStamps.stamp_value F affine hv
      have pass := (demands_exact reads covers).mpr ordinary
      exact (packed_exact ds a).mpr (fun d hd _ _ => pass d hd)
    change terminal ps = some b at found
    unfold terminal at found
    split at found
    · rename_i dead
      have no : ¬ Satisfiable (F,f) := fun ⟨a,affine,ordinary⟩ =>
        (conflict.mp dead) ⟨a,relax a affine ordinary⟩
      obtain rfl := Option.some.inj found
      exact iff_of_false Bool.false_ne_true no
    · rename_i healthy
      split at found
      · rename_i all
        obtain rfl := Option.some.inj found
        refine iff_of_true rfl ?_
        obtain ⟨seed,accepted⟩ := Classical.byContradiction
          (fun missing => healthy (conflict.mpr missing))
        have tapeLive : (SignedAffineStamps.certificate F).2 = true :=
          (SignedAffineStamps.analyze_live F).mpr live
        obtain ⟨model,valid,reads⟩ := SignedAffineStamps.seed_model F tapeLive
          (seed := (XORSAT.labels F).map seed) (List.length_map _)
        exact ⟨model,valid,(demands_exact reads covers).mp ((packed_complete all seed).mp accepted)⟩
      · cases found
  · cases found

theorem solves_when_all_compile {F : XORSAT.System} {f : CNF Nat}
    (covers : covered (SeedBinary.data F) f = true)
    (all : ∀ d ∈ demands (SeedBinary.data F) f,(SeedBinary.encode d).isSome = true) :
    (solve (prepare F) f).isSome = true := by
  unfold solve
  rw [catalog_eq]
  have yes : ready (pieces (demands (SeedBinary.data F) f)) = true := by
    rw [ready,List.all_eq_true]
    rintro o ho
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp ho
    exact all d hd
  simp only [covers,ite_true,terminal,yes]
  split <;> rfl

#print axioms catalog_eq
#print axioms demands_count
#print axioms demands_exact
#print axioms packed_exact
#print axioms packed_width
#print axioms packed_count
#print axioms packed_complete
#print axioms solve_exact
#print axioms solves_when_all_compile

end CanonicalResidual.AffinePreparedDenialTerminal
