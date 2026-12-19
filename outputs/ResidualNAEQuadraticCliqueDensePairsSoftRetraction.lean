import ResidualNAEQuadraticCliqueDensePairsSoftNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.DensePairs.SoftLock

open Iteration (Feasible evalInteger evalInteger_exact)
open Recover
open CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Contraction (Table lookup expand)

set_option maxHeartbeats 2300000

def pairingTable (es : List Coupling) : Table :=
  (liveNames es).map (fun x => (x,(x/2-16,false)))

def collapse (e : Energy) : Energy := Budget.transport (pairingTable e.2) e

private theorem read_pairing {es : List Coupling} {x : Nat} (live : x ∈ liveNames es) :
    lookup (pairingTable es) x = (x/2-16,false) := by
  have distinct : ((pairingTable es).map Prod.fst).Nodup := by
    simpa only [pairingTable,List.map_map,Function.comp_def,List.map_id'] using Iteration.live_nodup es
  have inside : (x,(x/2-16,false)) ∈ pairingTable es := List.mem_map_of_mem live
  have hit := Recover.find_key (key := Prod.fst) distinct inside
  simp [lookup,hit]

private theorem expanded_score (es : List Coupling) (a : Nat → Bool) :
    evalInteger es (expand (pairingTable es) a) = evalInteger es (lift a) := by
  have names (x : Nat) (h : x ∈ liveNames es) : expand (pairingTable es) a x = lift a x := by
    simp [expand,read_pairing h,lift]
  unfold evalInteger
  apply congrArg List.sum
  apply List.map_congr_left
  intro r hr
  rw [names _ (Iteration.live_hit.mpr ⟨r,hr,Or.inl rfl⟩),
    names _ (Iteration.live_hit.mpr ⟨r,hr,Or.inr rfl⟩)]

theorem collapse_score (e : Energy) (a : Nat → Bool) :
    evalInteger (collapse e).2 a - (collapse e).1 = evalInteger e.2 (lift a) - e.1 := by
  unfold collapse
  rw [transport_score,expanded_score]

theorem collapse_pad_score (e : Energy) (a : Nat → Bool) :
    evalInteger (collapse (pad e)).2 a - (collapse (pad e)).1 =
      evalInteger (Budget.normalize e).2 a - (Budget.normalize e).1 := by
  let c := Budget.normalize e
  let raw := rawAt (strength c.2) c
  have rawScore : evalInteger raw.2 (lift a) =
      evalInteger c.2 a - strength c.2 * ((owners c.2).length : Int) := by
    have fit := rawAt_lift_cost a c (strength c.2)
    rw [← evalInteger_exact,← evalInteger_exact] at fit
    exact_mod_cast fit
  rw [collapse_score]
  change evalInteger (Budget.normalize raw).2 (lift a) - (Budget.normalize raw).1 = _
  rw [normalize_score,rawScore]
  change evalInteger c.2 a - _ - (c.1 - _) = evalInteger c.2 a - c.1
  ring

def SameEnergy (e f : Energy) : Prop := e.1 = f.1 ∧ e.2.Perm f.2

theorem same_energy_of_scores {e f : Energy} (ec : Fixed.Canonical e.2) (fc : Fixed.Canonical f.2)
    (same : ∀ a, evalInteger e.2 a - e.1 = evalInteger f.2 a - f.1) : SameEnergy e f := by
  have inRows {x y : Energy} (xc : Fixed.Canonical x.2) (yc : Fixed.Canonical y.2)
      (agree : ∀ a, evalInteger y.2 a - y.1 = evalInteger x.2 a - x.1) : x.2 ⊆ y.2 := by
    intro r hr
    have keys := support_of_scaled_score xc (d := 1) (by decide)
      (fun a => by simpa only [one_mul] using agree a)
    rw [Fixed.normalize_id yc] at keys
    obtain ⟨s,hs,k⟩ := List.mem_map.mp (keys (List.mem_map_of_mem hr))
    let u := r.1.1
    let v := r.1.2
    have order : u < v := (xc.2 r hr).1
    have delta : edgeDifference u v (evalInteger y.2) = edgeDifference u v (evalInteger x.2) := by
      have fn : evalInteger y.2 = fun a => evalInteger x.2 a + (y.1 - x.1) := by
        funext a
        have eq := agree a
        omega
      rw [fn]
      unfold edgeDifference
      ring
    rw [edge_difference order y.2 (fun t ht => (yc.2 t ht).1),
      edge_difference order x.2 (fun t ht => (xc.2 t ht).1)] at delta
    change 4*keySum y.2 r.1 = 4*keySum x.2 r.1 at delta
    have inY : keySum y.2 r.1 = s.2 := k ▸ key_at_row yc hs
    rw [inY,key_at_row xc hr] at delta
    have eq : s = r := Prod.ext k (by omega)
    exact eq ▸ hs
  have p : e.2.Perm f.2 :=
    (List.perm_ext_iff_of_nodup (List.Nodup.of_map Prod.fst ec.1)
      (List.Nodup.of_map Prod.fst fc.1)).mpr (fun _ =>
        ⟨fun hr => inRows ec fc (fun a => (same a).symm) hr,fun hr => inRows fc ec same hr⟩)
  let a : Nat → Bool := fun _ => false
  have equal : evalInteger e.2 a = evalInteger f.2 a := (p.map _).sum_eq
  have val := same a
  exact ⟨by omega,p⟩

theorem collapse_pad (e : Energy) : SameEnergy (collapse (pad e)) (Budget.normalize e) :=
  same_energy_of_scores (Fixed.transport_canonical _ _) (Fixed.normalize_canonical e) (collapse_pad_score e)

#print axioms collapse_score
#print axioms collapse_pad_score
#print axioms collapse_pad

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.DensePairs.SoftLock
