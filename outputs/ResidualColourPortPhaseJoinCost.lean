import ResidualColourPortPhaseJoin

namespace CanonicalResidual.ColourApexFold.PortPhaseJoin

def active (v : Verdict) : Nat := if v = some false then 0 else 1

def charge (s : Table) : Nat := active s.1 + active s.2

def measured (q : PortPhaseForce.Cut) (s : Table) : List (List Nat) → Table × Nat
  | [] => (s,0)
  | r :: rest =>
    let suffix := measured q (advance q s r) rest
    (suffix.1,charge s + suffix.2)

def inspectCount (q : PortPhaseForce.Cut) : Table × Nat :=
  measured q (start q) (TilePartialScan.parts (TwoPortProjection.Discovery.frame q))

theorem measured_table (q : PortPhaseForce.Cut) (s : Table) (rs : List (List Nat)) :
    (measured q s rs).1 = rs.foldl (advance q) s := by
  induction rs generalizing s with
  | nil => rfl
  | cons r rs ih => exact ih (advance q s r)

theorem inspect_count_table (q : PortPhaseForce.Cut) : (inspectCount q).1 = inspect q :=
  measured_table q _ _

theorem measured_bound (q : PortPhaseForce.Cut) (s : Table) (rs : List (List Nat)) :
    (measured q s rs).2 ≤ 2 * rs.length := by
  induction rs generalizing s with
  | nil => simp [measured]
  | cons r rs ih =>
    have cost := ih (advance q s r)
    have bound (v : Verdict) : active v ≤ 1 := by simp [active]; split <;> decide
    change charge s + (measured q (advance q s r) rs).2 ≤ 2*(rs.length+1)
    have a := bound s.1
    have b := bound s.2
    unfold charge
    omega

theorem inspect_count_bound (q : PortPhaseForce.Cut) :
    (inspectCount q).2 ≤ 2 * (TilePartialScan.parts (TwoPortProjection.Discovery.frame q)).length :=
  measured_bound q _ _

theorem measured_no_calls (q : PortPhaseForce.Cut) (rs : List (List Nat)) :
    measured q (some false,some false) rs = ((some false,some false),0) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    have unchanged : advance q (some false,some false) r = (some false,some false) := rfl
    simp [measured,unchanged,ih,charge,active]

end CanonicalResidual.ColourApexFold.PortPhaseJoin
