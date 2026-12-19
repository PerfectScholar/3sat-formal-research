import ResidualNAEQuadraticBatch

namespace CanonicalResidual.NAE.QuadraticStar.Batch

open Cslib.Logic.PL

set_option maxHeartbeats 850000

abbrev Report := Nat × Term
abbrev Reports := List Report
abbrev Discovered := Centres × (Int × Terms)

def liveNames (es : List Coupling) : Centres :=
  (es.flatMap (fun e => [e.1.1,e.1.2])).eraseDups

def quarticTicket (q : Four) : Term := (key q allThree,numerator q allThree)

def centreReport (v : Nat) (ss : List Spoke) : Report :=
  if ss.length == 4 && eligible ss then (v,quarticTicket (atFour ss)) else (v,[],0)

def catalogue (es : List Coupling) : Reports :=
  ((liveNames es).map (fun v => centreReport v (spokes v es))).filter (fun t => t.2.2 != 0)

def groupMembers (rs : Reports) (s : Support) : Centres :=
  (rs.filter fun r => r.2.1 == s).map Prod.fst

def chooseKey (rs : Reports) : Option Support :=
  let ts := rs.map Prod.snd
  let keys := (ts.map Prod.fst).eraseDups
  keys.find? (fun s => weightAt ts s == 0)

def pickCentres (es : List Coupling) : Option Centres :=
  let rs := catalogue es
  (chooseKey rs).map (groupMembers rs)

theorem chooseKey_exact {rs : Reports} {s : Support} (h : chooseKey rs = some s) :
    (∃ r ∈ rs, r.2.1 = s) ∧ weightAt (rs.map Prod.snd) s = 0 := by
  have found : ((rs.map Prod.snd).map Prod.fst).eraseDups.find?
      (fun s => weightAt (rs.map Prod.snd) s == 0) = some s := h
  have yes := List.mem_eraseDups.mp (List.mem_of_find?_eq_some found)
  rw [List.map_map] at yes
  have zero := List.find?_some found
  change (weightAt (rs.map Prod.snd) s == 0) = true at zero
  exact ⟨List.mem_map.mp yes,beq_iff_eq.mp zero⟩

def discover (f : CNF Nat) : Option Discovered := do
  let e ← compile f
  let cs ← pickCentres e.2
  let reduced ← batchReduce (cs,e.2)
  return (cs,(8*e.1,reduced))

theorem discover_projection (a : Nat → Bool) {f : CNF Nat} {cs : Centres} {target : Int} {ts : Terms}
    (h : discover f = some (cs,target,ts)) :
    (∀ t ∈ ts, t.1.length ≤ 2) ∧
      (value a ts ≤ (target : ℚ) ↔ ∃ b : Nat → Bool, f.eval (extension cs a b) = true) := by
  cases decoded : compile f with
  | none => simp [discover,decoded] at h
  | some e =>
    cases picked : pickCentres e.2 with
    | none => simp [discover,decoded,picked] at h
    | some vs =>
      cases answer : batchReduce (vs,e.2) with
      | none => simp [discover,decoded,picked,answer] at h
      | some reduced =>
        have eq : vs = cs ∧ 8*e.1 = target ∧ reduced = ts := by
          simpa [discover,decoded,picked,answer] using h
        obtain ⟨rfl,rfl,rfl⟩ := eq
        exact rawBatch_projection a (by simp [rawBatch,decoded,answer])

#print axioms chooseKey_exact
#print axioms discover_projection

end CanonicalResidual.NAE.QuadraticStar.Batch
