import ModThreePairMasksParallelPivot

/-! Two affine readouts leave a nine-point quotient. A projected
relation can be returned as affine inequalities in the readouts exactly
when its forbidden points are covered by wholly forbidden lines. -/
namespace CanonicalResidual.ModThreeDense.PairMasks.PlanePivot

set_option maxHeartbeats 2400000
set_option maxRecDepth 17500

abbrev Point := F × F
abbrev Rule := Point × F

def residues : List F := [0,1,2]

def points : List Point := residues.flatMap (fun x => residues.map (fun y => (x,y)))

def directions : List Point := [(1,0),(0,1),(1,1),(1,2)]

def lines : List Rule := directions.flatMap (fun p => residues.map (fun c => (p,c)))

def reading (l : Rule) (p : Point) : F := l.1.1 * p.1 + l.1.2 * p.2

def on (l : Rule) (p : Point) : Bool := reading l p == l.2

def passes (rs : List Rule) (p : Point) (b : Bool) : Bool :=
  rs.all (fun r => reading r p + bit b != r.2)

def admitted (rs : List Rule) (p : Point) : Bool := passes rs p false || passes rs p true

def avoids (rs : List Rule) (p : Point) : Bool := rs.all (fun r => !on r p)

def whollyForbidden (keep : Point → Bool) (l : Rule) : Bool :=
  points.all (fun p => !on l p || !keep p)

def safeLines (keep : Point → Bool) : List Rule := lines.filter (whollyForbidden keep)

def covered (keep : Point → Bool) (ls : List Rule) := points.all (fun p => keep p || ls.any (on · p))

def encode (keep : Point → Bool) : Option (List Rule) :=
  if points.all (fun p => !keep p) then some [((0,0),0)]
  else
    let ls := safeLines keep
    if covered keep ls then some ls else none

def project (rs : List Rule) : Option (List Rule) := encode (admitted rs)

theorem points_size : points.length = 9 := by decide +kernel

theorem lines_size : lines.length = 12 := by decide +kernel

theorem point_mem : ∀ p : Point,p ∈ points := by decide +kernel

private def canonical (l : Rule) : Rule :=
  let c := if l.1.1 == 0 then l.1.2 else l.1.1
  ((c * l.1.1,c * l.1.2),c*l.2)

private theorem canonical_mem : ∀ l : Rule,l.1 ≠ (0,0) → canonical l ∈ lines := by decide +kernel

private theorem canonical_same : ∀ (l : Rule) (p : Point),
    l.1 ≠ (0,0) → on (canonical l) p = on l p := by decide +kernel

theorem admitted_exact (rs : List Rule) (p : Point) :
    admitted rs p = true ↔ ∃ b,∀ r ∈ rs,reading r p + bit b ≠ r.2 := by
  simp [admitted,passes,List.all_eq_true,Bool.exists_bool]

theorem avoids_exact (rs : List Rule) (p : Point) :
    avoids rs p = true ↔ ∀ r ∈ rs,reading r p ≠ r.2 := by
  simp [avoids,on,List.all_eq_true]

theorem conflict_pair (rs : List Rule) (p : Point) :
    admitted rs p = false ↔
      (∃ r ∈ rs,reading r p = r.2) ∧ (∃ r ∈ rs,reading r p + 1 = r.2) := by
  have failed (b : Bool) : passes rs p b = false ↔ ∃ r ∈ rs,reading r p + bit b = r.2 := by
    simp [passes]
  have zeroBit : bit false = 0 := rfl
  have oneBit : bit true = 1 := rfl
  simp only [admitted,Bool.or_eq_false_iff,failed,zeroBit,oneBit,add_zero]

private theorem whollyForbidden_exact (keep : Point → Bool) (l : Rule) :
    whollyForbidden keep l = true ↔ ∀ p,on l p = true → keep p = false := by
  simp only [whollyForbidden,List.all_eq_true,Bool.or_eq_true,Bool.not_eq_true']
  constructor
  · intro h p onLine
    exact (h p (point_mem p)).resolve_left (by rw [onLine]; decide)
  · intro h p _
    cases e : on l p with
    | false => exact Or.inl rfl
    | true => exact Or.inr (h p e)

private theorem covered_exact (keep : Point → Bool) (ls : List Rule) :
    covered keep ls = true ↔ ∀ p,keep p = false → ∃ l ∈ ls,on l p = true := by
  simp only [covered,List.all_eq_true,Bool.or_eq_true,List.any_eq_true]
  constructor
  · intro h p deny
    exact (h p (point_mem p)).resolve_left (by rw [deny]; decide)
  · intro h p _
    cases e : keep p with
    | false => exact Or.inr (h p e)
    | true => exact Or.inl rfl

theorem safe_exact {keep : Point → Bool} (covers : covered keep (safeLines keep) = true) (p : Point) :
    avoids (safeLines keep) p = keep p := by
  apply Bool.eq_iff_iff.mpr
  rw [avoids_exact]
  constructor
  · intro h
    cases e : keep p with
    | true => rfl
    | false =>
      obtain ⟨l,used,off⟩ := (covered_exact keep _).mp covers p e
      exact (h l used (beq_iff_eq.mp off)).elim
  · intro yes l used denied
    have safe := (List.mem_filter.mp used).2
    have bad := (whollyForbidden_exact keep l).mp safe p (beq_iff_eq.mpr denied)
    rw [yes] at bad
    contradiction

theorem encode_exact {keep : Point → Bool} {out : List Rule} (hit : encode keep = some out) :
    ∀ p,avoids out p = keep p := by
  by_cases none : points.all (fun p => !keep p) = true
  · have eq : out = [((0,0),0)] := by simpa [encode,none,eq_comm] using hit
    intro p
    have bad : keep p = false := by
      simpa only [Bool.not_eq_true'] using List.all_eq_true.mp none p (point_mem p)
    simp [eq,bad,avoids,on,reading]
  · by_cases complete : covered keep (safeLines keep) = true
    · have eq : out = safeLines keep := by simpa [encode,none,complete,eq_comm] using hit
      rw [eq]
      exact safe_exact complete
    · simp [encode,none,complete] at hit

theorem encode_size {keep : Point → Bool} {out : List Rule} (hit : encode keep = some out) :
    out.length ≤ 12 := by
  by_cases none : points.all (fun p => !keep p) = true
  · simp [encode,none] at hit
    simp [← hit]
  · by_cases complete : covered keep (safeLines keep) = true
    · simp [encode,none,complete] at hit
      rw [← hit]
      exact (List.length_filter_le _ _).trans (le_of_eq lines_size)
    · simp [encode,none,complete] at hit

private theorem safe_cover_of_representation {keep : Point → Bool} {rs : List Rule}
    (model : ∃ p,keep p = true) (same : ∀ p,avoids rs p = keep p) :
    covered keep (safeLines keep) = true := by
  apply (covered_exact keep _).mpr
  intro p off
  have missing : ¬ ∀ r ∈ rs,reading r p ≠ r.2 := by
    rw [← avoids_exact,same p,off]
    decide
  push Not at missing
  obtain ⟨r,used,denied⟩ := missing
  have hits (q : Point) (h : on r q = true) : keep q = false := by
    cases e : keep q with
    | false => rfl
    | true => exact ((avoids_exact rs q).mp ((same q).trans e) r used (beq_iff_eq.mp h)).elim
  have nonzero : r.1 ≠ (0,0) := by
    intro zero
    obtain ⟨q,good⟩ := model
    have eq (x : Point) : reading r x = 0 := by simp [reading,zero]
    have bad := hits q (beq_iff_eq.mpr ((eq q).trans ((eq p).symm.trans denied)))
    rw [good] at bad
    contradiction
  refine ⟨canonical r,List.mem_filter.mpr ⟨canonical_mem _ nonzero,?_⟩,?_⟩
  · apply (whollyForbidden_exact _ _).mpr
    intro q h
    exact hits q ((canonical_same _ _ nonzero).symm.trans h)
  · exact (canonical_same _ _ nonzero).trans (beq_iff_eq.mpr denied)

theorem encode_available (keep : Point → Bool) :
    (encode keep).isSome = true ↔ ∃ rs : List Rule,∀ p,avoids rs p = keep p := by
  constructor
  · intro hit
    obtain ⟨rs,h⟩ := Option.isSome_iff_exists.mp hit
    exact ⟨rs,encode_exact h⟩
  · rintro ⟨rs,same⟩
    by_cases none : points.all (fun p => !keep p) = true
    · simp [encode,none]
    · have m : ∃ p,keep p = true := by
        by_contra! all
        apply none
        exact List.all_eq_true.mpr (fun p _ => by
          have off : keep p = false := by cases h : keep p <;> simp_all
          simp [off])
      have covers := safe_cover_of_representation m same
      simp [encode,none,covers]

theorem project_exact {rs out : List Rule} (hit : project rs = some out) (p : Point) :
    (∀ l ∈ out,reading l p ≠ l.2) ↔ ∃ b,∀ r ∈ rs,reading r p + bit b ≠ r.2 := by
  rw [← avoids_exact,encode_exact hit p,admitted_exact]

theorem project_available (rs : List Rule) :
    (project rs).isSome = true ↔ ∃ out : List Rule,∀ p,
      (∀ l ∈ out,reading l p ≠ l.2) ↔ ∃ b,∀ r ∈ rs,reading r p + bit b ≠ r.2 := by
  rw [project,encode_available]
  refine exists_congr fun out => forall_congr' fun p => ?_
  rw [← avoids_exact,← admitted_exact]
  exact Bool.eq_iff_iff

end CanonicalResidual.ModThreeDense.PairMasks.PlanePivot
