import ResidualFanoRectangleRaw

namespace CanonicalResidual.NAE.FanoIndex.Overlap.Components.Rectangle

open Cslib.Logic.PL
open CanonicalResidual.ProjectionWidth
open Projection (packet)

set_option maxHeartbeats 2250000
set_option maxRecDepth 7000

def solve (q : Input) : Option Bool := CommonPivot.tryCommon (preprocess q)

theorem solve_exact {q : Input} {b : Bool} (hit : solve q = some b) :
    b = true ↔ q.1.Satisfiable := by
  have branch : CommonPivot.tryPivot (LocalBinary.start (preprocess q)) = some b := hit
  exact (CommonPivot.tryPivot_sound branch).2.trans
    (exists_congr (fun a => (Bool.eq_iff_iff.mp (LocalBinary.start_eval (preprocess q) a)).trans
      (preprocess_exact q a)))

private theorem link_binary (u v : Nat) : LocalBinary.Binary (Overlap.link u v) := by
  intro r hr
  by_cases same : u = v
  · simp [Overlap.link,same] at hr
  · simp [Overlap.link,same,CommonQuotient.rows] at hr
    rcases hr with rfl | rfl <;> exact Nat.le_refl 2

private theorem folded_packet_shape (k : Core) (p : Nat) {r : Clause Nat}
    (used : r ∈ packet (site k (p,p,p))) : r.length = 3 ∧ CommonPivot.touches p r = true := by
  obtain ⟨rnames,hasNames,clause⟩ := List.mem_flatMap.mp used
  rw [Projection.ordered_rows] at hasNames
  obtain ⟨⟨x,y,z⟩,shape,rfl⟩ := List.mem_map.mp hasNames
  have anchored : x = p := by
    obtain ⟨⟨a,b,c⟩,d⟩ := k
    simp [Projection.triangles,site] at shape
    aesop
  subst x
  change r ∈ [[(p,true),(y,true),(z,true)],[(p,false),(y,false),(z,false)]] at clause
  simp only [List.mem_cons,List.not_mem_nil,or_false] at clause
  rcases clause with rfl | rfl <;> simp [CommonPivot.touches]

theorem decides_when_binary_leftover {q : Input} (activeBank : active (rawBank q).2 = true)
    (narrow : LocalBinary.Binary (leftover (q.1,region (rawBank q)))) :
    ∃ b, solve q = some b ∧ (b = true ↔ q.1.Satisfiable) := by
  let k := q.2
  let bank := rawBank q
  let p := root bank.2
  have shapeEq : preprocess q =
      (leftover (q.1,region bank) ++ links (p,bank.2)) ++ packet (site k (p,p,p)) := by
    unfold preprocess applyBank
    rw [ite_eq_left activeBank]
    change _ ++ (_ ++ _) = _
    rw [List.append_assoc]
    rfl
  have binaryLinks : LocalBinary.Binary (links (p,bank.2)) := by
    intro r seen
    obtain ⟨x,_,used⟩ := List.mem_flatMap.mp seen
    exact link_binary p x r used
  have shape : ∀ r ∈ preprocess q, 2 < r.length → r.length = 3 ∧ CommonPivot.touches p r = true := by
    rw [shapeEq]
    intro r seen wide
    simp only [List.mem_append] at seen
    rcases seen with (outer | joined) | kept
    · exact (Nat.not_lt_of_ge (narrow r outer) wide).elim
    · exact (Nat.not_lt_of_ge (binaryLinks r joined) wide).elim
    · exact folded_packet_shape k p kept
  let sample : Clause Nat := [(p,true),(k.1.1,true),(k.1.2.1,true)]
  have sampleIn : sample ∈ preprocess q := by
    rw [shapeEq,packet_split]
    exact List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self))
  have answered : (solve q).isSome = true :=
    Phase.EqualPair.tryCommon_defined shape ⟨sample,sampleIn,rfl⟩
  cases answer : solve q with
  | none => simp [answer] at answered
  | some b => exact ⟨b,rfl,solve_exact answer⟩

theorem family_decided {base : CNF Nat} (binary : LocalBinary.Binary base) (k : Core) {ports : Ports}
    (nonempty : active ports = true) :
    ∃ b, solve (source base k ports,k) = some b ∧ (b = true ↔ (source base k ports).Satisfiable) :=
  decides_when_binary_leftover (buffered_active binary nonempty) (family_leftover_binary binary k ports)

end CanonicalResidual.NAE.FanoIndex.Overlap.Components.Rectangle
