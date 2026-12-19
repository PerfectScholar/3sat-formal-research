import ResidualNAEQuadraticTwoSumForestEntry
import ResidualNAEQuadraticTwoSumForestPeelGeometry

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts.TwoSum.Forest

set_option maxHeartbeats 1450000

def graft (p target : Key) : Plan → Plan
  | .atom root => if target == root then .attach (.atom root) (.atom p) else .atom root
  | .attach a b => if a.keys.contains target then .attach (graft p target a) b else .attach a (graft p target b)

theorem graft_root (p target : Key) (a : Plan) : (graft p target a).root = a.root := by
  induction a with
  | atom q => unfold graft; split <;> rfl
  | attach a b ha _ => unfold graft; split <;> simp only [Plan.root,ha]

theorem graft_keys {p target : Key} {a : Plan} (hit : target ∈ a.keys) :
    (graft p target a).keys.Perm (p::a.keys) := by
  induction a with
  | atom q =>
    have eq : target = q := List.mem_singleton.mp hit
    subst target
    simpa only [graft,beq_self_eq_true,ite_true,Plan.keys,List.singleton_append] using List.Perm.swap p q []
  | attach a b ha hb =>
    rw [graft]
    split
    next found =>
      exact (ha (List.contains_iff_mem.mp found)).append_right _
    next missed =>
      have h : target ∈ b.keys := (List.mem_append.mp hit).resolve_left (fun h => missed (List.contains_iff_mem.mpr h))
      exact ((hb h).append_left _).trans List.perm_middle

theorem graft_fits {es : List Coupling} {l : Layout} {p target : Key} {a : Plan}
    (ok : Fits es l a) (nd : a.keys.Nodup) (hit : target ∈ a.keys)
    (clear : ∀ q ∈ a.keys, q ≠ target → bias es p q = rate l p q)
    (back : ∀ q ∈ a.keys, q ≠ target → bias es q p = rate l q p) : Fits es l (graft p target a) := by
  induction a with
  | atom q =>
    have eq : target = q := List.mem_singleton.mp hit
    subst target
    simp only [graft,beq_self_eq_true,ite_true,Fits,and_true]
    intro x hx y hy nr
    have ex : x = q := List.mem_singleton.mp hx
    have ey : y = p := List.mem_singleton.mp hy
    exact (nr.elim (fun h => h ex) (fun h => h ey)).elim
  | attach a b ha hb =>
    obtain ⟨cross,fitA,fitB⟩ := ok
    obtain ⟨ndA,ndB,disjoint⟩ := List.nodup_append'.mp nd
    have takeA (q : Key) (hq : q ∈ a.keys) : q ∈ (a.attach b).keys := List.mem_append_left _ hq
    have takeB (q : Key) (hq : q ∈ b.keys) : q ∈ (a.attach b).keys := List.mem_append_right _ hq
    rw [graft]
    split
    next found =>
      have targetA := List.contains_iff_mem.mp found
      have same := graft_keys (p := p) targetA
      refine ⟨?_,ha fitA ndA targetA (fun q h => clear q (takeA q h)) (fun q h => back q (takeA q h)),fitB⟩
      intro x hx y hy openEdge
      have old := same.subset hx
      rcases List.mem_cons.mp old with rfl | kept
      · exact clear y (takeB y hy) (fun eq => List.disjoint_left.mp disjoint targetA (eq ▸ hy))
      · exact cross x kept y hy (by simpa only [graft_root] using openEdge)
    next missed =>
      have targetB : target ∈ b.keys := (List.mem_append.mp hit).resolve_left (fun h => missed (List.contains_iff_mem.mpr h))
      have same := graft_keys (p := p) targetB
      refine ⟨?_,fitA,hb fitB ndB targetB (fun q h => clear q (takeB q h)) (fun q h => back q (takeB q h))⟩
      intro x hx y hy openEdge
      have old := same.subset hy
      rcases List.mem_cons.mp old with rfl | kept
      · exact back x (takeA x hx) (fun eq => List.disjoint_left.mp disjoint (eq ▸ hx) targetB)
      · exact cross x hx y kept (by simpa only [graft_root] using openEdge)

def insertTokens (p target : Key) : Program → Program
  | [] => []
  | t::ts => if t == some target then t::some p::none::ts else t::insertTokens p target ts

private theorem program_atom {a : Plan} {p : Key} : some p ∈ a.program ↔ p ∈ a.keys := by
  induction a with
  | atom q => simp [Plan.program,Plan.keys]
  | attach a b ha hb => simp [Plan.program,Plan.keys,ha,hb]

private theorem insert_append (p target : Key) (left right : Program) :
    insertTokens p target (left++right) = if some target ∈ left then insertTokens p target left++right
      else left++insertTokens p target right := by
  induction left with
  | nil => simp
  | cons t ts ih =>
    by_cases eq : t = some target
    · simp [insertTokens,eq]
    · have flipped : (t == some target) = false := Bool.eq_false_iff.mpr (fun yes => eq (beq_iff_eq.mp yes))
      have ne : some target ≠ t := Ne.symm eq
      by_cases next : some target ∈ ts
      · simp [insertTokens,flipped,ne,next,ih]
      · simp [insertTokens,flipped,ne,next,ih]

theorem graft_code {p target : Key} {a : Plan} (hit : target ∈ a.keys) :
    (graft p target a).program = insertTokens p target a.program := by
  induction a with
  | atom q =>
    have eq : target = q := List.mem_singleton.mp hit
    subst target
    simp [graft,Plan.program,insertTokens]
  | attach a b ha hb =>
    rw [Plan.program,insert_append]
    by_cases h : target ∈ a.keys
    · have entered := program_atom.mpr h
      have yes : a.keys.contains target = true := List.contains_iff_mem.mpr h
      have seen : some target ∈ a.program++b.program := List.mem_append_left _ entered
      simp only [graft,yes,ite_true,Plan.program,seen,insert_append,entered,ha h]
    · have missed : some target ∉ a.program := fun found => h (program_atom.mp found)
      have no : a.keys.contains target = false := Bool.eq_false_iff.mpr (fun yes => h (List.contains_iff_mem.mp yes))
      have going := (List.mem_append.mp hit).resolve_left h
      have seen : some target ∈ a.program++b.program := List.mem_append_right _ (program_atom.mpr going)
      simp only [graft,no,Bool.false_eq_true,ite_false,Plan.program,seen,ite_true,insert_append,missed,hb going]

theorem insert_length (p target : Key) (code : Program) :
    (insertTokens p target code).length ≤ code.length+2 := by
  induction code with
  | nil => simp [insertTokens]
  | cons cmd code ih =>
    unfold insertTokens
    split <;> simp only [List.length_cons] <;> omega

#print axioms graft_keys
#print axioms graft_fits
#print axioms graft_code
#print axioms insert_length

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts.TwoSum.Forest
