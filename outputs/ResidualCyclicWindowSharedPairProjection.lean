import ResidualCyclicWindowSharedPairTables
import ResidualCyclicWindowDegreeThreeGroup

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.SharedPairTables

open Cslib.Logic.PL
open CanonicalResidual.NAE.LowOccurrence (Formula)
open DegreeTwoBatch (extend extend_congr independent_exact neighbor_iff)
open DegreeThreeGroup (degreeThreeKeys)
open ProjectionWidth.RelativeBorder (Phase phases mem_phases phaseOf Distinct)
open PairProjection.ThreeBoundary (assignment assignment_phase)

set_option maxHeartbeats 6500000

def wingNames (f : Formula) (p : Ends) : List Nat :=
  (((degreeThreeKeys f).filter fun ks => ks.contains p.1 && ks.contains p.2).flatMap
    fun ks => ks.filter fun v => (v != p.1) && (v != p.2)).dedup

def retained (p : Ends) (ws : List Nat) : List Nat := p.1 :: p.2 :: ws

def privateNames (f : Formula) (p : Ends) (ws : List Nat) (w : Nat) : List Nat :=
  f.distinctVars.filter fun v => !(retained p ws).contains v &&
    (neighborNames f v).all (ProjectionWidth.RelativeBorder.names (border p w)).contains &&
    decide ((neighborNames f v).length = 3)

theorem mem_privateNames {f : Formula} {p : Ends} {ws : List Nat} {w v : Nat} :
    v ∈ privateNames f p ws w ↔ v ∈ f.distinctVars ∧ v ∉ retained p ws ∧
      neighborNames f v ⊆ ProjectionWidth.RelativeBorder.names (border p w) ∧ (neighborNames f v).length = 3 := by
  simp [privateNames,List.all_eq_true,List.subset_def,and_assoc]

theorem wings_off {f : Formula} {p : Ends} {w : Nat} (used : w ∈ wingNames f p) :
    w ≠ p.1 ∧ w ≠ p.2 := by
  obtain ⟨ks,_,hit⟩ := List.mem_flatMap.mp (List.mem_dedup.mp used)
  simpa using (List.mem_filter.mp hit).2

def profile (f : Formula) (p : Ends) (ws : List Nat) (w : Nat) : List Phase :=
  phases.filter fun s => (privateNames f p ws w).all fun v => extend f v (assignment (border p w) s)

def sourceBank (f : Formula) (p : Ends) : Bank :=
  let ws := wingNames f p
  ws.map fun w => (w,profile f p ws w)

def victims (f : Formula) (p : Ends) : List Nat :=
  let ws := wingNames f p
  ws.flatMap (privateNames f p ws)

theorem source_valid {f : Formula} {p : Ends} (off : p.1 ≠ p.2) : valid p (sourceBank f p) := by
  refine ⟨off,?_,?_⟩
  · simpa [sourceBank,List.map_map,Function.comp_def,wingNames] using
      (List.nodup_dedup (((degreeThreeKeys f).filter fun ks => ks.contains p.1 && ks.contains p.2).flatMap
        fun ks => ks.filter fun v => (v != p.1) && (v != p.2)))
  · intro t ht
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp ht
    exact wings_off hw

theorem victims_independent {f : Formula} {p : Ends} {v u : Nat}
    (hv : v ∈ victims f p) (hu : u ∈ victims f p) :
    CommonNeighbors.adjacent f v u ≠ true := by
  intro edge
  obtain ⟨w,hw,near⟩ := List.mem_flatMap.mp hv
  obtain ⟨_,_,away⟩ := List.mem_flatMap.mp hu
  have atPort := (mem_privateNames.mp near).2.2.1 (neighbor_iff.mpr edge)
  have all := (mem_privateNames.mp away).2.1
  simp only [ProjectionWidth.RelativeBorder.names,border,List.mem_cons,List.not_mem_nil,or_false] at atPort
  exact all (by rcases atPort with rfl | rfl | rfl <;> simp [retained,hw])

private theorem profile_exact {f : Formula} {p : Ends} {ws : List Nat} {w : Nat}
    (different : Distinct (border p w)) (a : Nat → Bool) :
    phaseOf (border p w) a ∈ profile f p ws w ↔
      ∀ v ∈ privateNames f p ws w,extend f v a = true := by
  let e := border p w
  have shape := assignment_phase different (phaseOf e a)
  have agrees (v : Nat) (hv : v ∈ privateNames f p ws w) :
      extend f v (assignment e (phaseOf e a)) = extend f v a := by
    apply extend_congr
    intro u hu
    have supported := (mem_privateNames.mp hv).2.2.1 hu
    simp only [ProjectionWidth.RelativeBorder.names,border,List.mem_cons,List.not_mem_nil,or_false] at supported
    rcases supported with h | h | h <;> rw [h]
    · exact congrArg Prod.fst shape
    · exact congrArg (fun s => s.2.1) shape
    · exact congrArg (fun s => s.2.2) shape
  simp only [profile,List.mem_filter,mem_phases,true_and,List.all_eq_true]
  exact ⟨fun h v hv => (agrees v hv).symm.trans (h v hv),fun h v hv => (agrees v hv).trans (h v hv)⟩

theorem source_models {f : Formula} {p : Ends} (off : p.1 ≠ p.2) (a : Nat → Bool) :
    models p (sourceBank f p) a ↔ ∀ v ∈ victims f p,extend f v a = true := by
  have exactFor (w : Nat) (hw : w ∈ wingNames f p) :=
    profile_exact (f := f) (ws := wingNames f p)
      (⟨off,(wings_off hw).1.symm,(wings_off hw).2.symm⟩ : Distinct (border p w)) a
  constructor
  · intro works v hv
    obtain ⟨w,hw,localV⟩ := List.mem_flatMap.mp hv
    have reads := works _ (List.mem_map.mpr ⟨w,hw,rfl⟩)
    exact (exactFor w hw).mp reads v localV
  · intro works t ht
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp ht
    exact (exactFor w hw).mpr (fun v hv => works v (List.mem_flatMap.mpr ⟨w,hw,hv⟩))

def offer (f : Formula) (p : Ends) : Option Formula :=
  let vs := victims f p
  let table := sourceBank f p
  if (p.1 != p.2) && !vs.isEmpty && check p table then
    some (TwoTerminal.outsideRows f vs ++ emit p table)
  else none

theorem offer_data {f out : Formula} {p : Ends} (got : offer f p = some out) :
    p.1 ≠ p.2 ∧ victims f p ≠ [] ∧ check p (sourceBank f p) = true ∧
      out = TwoTerminal.outsideRows f (victims f p) ++ emit p (sourceBank f p) := by
  dsimp only [offer] at got
  split at got
  · rename_i ok
    obtain ⟨nm,read⟩ := Bool.and_eq_true_iff.mp ok
    simp only [Bool.and_eq_true_iff,bne_iff_ne,Bool.not_eq_true'] at nm
    exact ⟨nm.1,fun h => by simpa [h] using nm.2,read,(Option.some.inj got).symm⟩
  · contradiction

theorem offer_exact {f out : Formula} {p : Ends} (got : offer f p = some out) (a : Nat → Bool) :
    out.eval a = true ↔ ∃ b : Nat → Bool,(∀ v ∉ victims f p,b v = a v) ∧ f.eval b = true := by
  obtain ⟨off,_,checked,rfl⟩ := offer_data got
  exact independent_exact a (fun _ _ => victims_independent)
    ((emit_exact checked a).trans (source_models off a))

def next (f : Formula) : Option Formula :=
  (PairProjection.OneBoundary.pairs f).findSome? (offer f)

theorem next_exact {f out : Formula} (got : next f = some out) : out.Satisfiable ↔ f.Satisfiable := by
  obtain ⟨p,_,found⟩ := List.exists_of_findSome?_eq_some got
  constructor
  · rintro ⟨a,ha⟩
    obtain ⟨b,_,hb⟩ := (offer_exact found a).mp ha
    exact ⟨b,hb⟩
  · rintro ⟨a,ha⟩
    exact ⟨a,(offer_exact found a).mpr ⟨a,fun _ _ => rfl,ha⟩⟩

theorem offer_admits {f : Formula} {p : Ends} (off : p.1 ≠ p.2) (nonempty : victims f p ≠ []) :
    (∃ out,offer f p = some out) ↔
      ∃ g : Formula,(∀ r ∈ g,r.length ≤ 2) ∧
        ∀ a,g.eval a = true ↔ ∀ v ∈ victims f p,extend f v a = true := by
  have checkIff : (∃ out,offer f p = some out) ↔ check p (sourceBank f p) = true := by
    refine ⟨fun ⟨out,h⟩ => (offer_data h).2.2.1,fun checked =>
      ⟨TwoTerminal.outsideRows f (victims f p) ++ emit p (sourceBank f p),?_⟩⟩
    simp [offer,off,nonempty,checked]
  rw [checkIff,check_iff_binary (source_valid off)]
  apply exists_congr
  intro g
  apply and_congr_right
  intro _
  simp only [source_models off]

#print axioms source_models
#print axioms victims_independent
#print axioms offer_exact
#print axioms offer_admits
#print axioms next_exact

end CanonicalResidual.SettledCutBarriers.CyclicWindow.SharedPairTables
