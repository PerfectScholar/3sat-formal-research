import ResidualChoiceHallReachCertificate
import ResidualChoiceMaximumRepairTargets

namespace CanonicalResidual.ChoiceCapacity.Transversal.Deficit.HallProbe.Ranked

open ConflictTransversal ConflictTransversal.ClassRelaxation MaximumRepair

def color (v : Nat) : Color := Sum.inl v

def marks (rs : List (List Nat)) : List Mark :=
  rs.zipIdx.flatMap (fun p => p.1.zipIdx.map (fun x => (p.2,((p.2,x.2),color x.1))))

abbrev Assignment := Array (Option Nat)
abbrev Hops := Array (Nat × Option (Nat × Nat))

def target (assigned : Assignment) (i : Nat) : Option Color := (assigned.getD i none).map color

def ordinary (rs : List (List Nat)) (assigned : Assignment) : Targets OptionLabel :=
  (marks rs).filter (fun t => target assigned t.1 == some t.2.2)

def rank (hops : Hops) (i : Nat) : Nat := (hops.getD i (0,none)).1

def checkTrace (rs : List (List Nat)) (assigned : Assignment) (hops : Hops) (i : Nat) : Bool :=
  match (hops.getD i (0,none)).2 with
  | none => (assigned.getD i none).isNone
  | some (j,c) => decide (rank hops j < rank hops i) &&
    (assigned.getD i none == some c) &&
    (rs.getD i []).contains c && (rs.getD j []).contains c

private theorem row_mark (rs : List (List Nat)) {r c : Nat} (there : c ∈ rs.getD r []) :
    ∃ t ∈ marks rs, t.1 = r ∧ t.2.2 = color c := by
  cases eq : rs[r]? with
  | none => simp [List.getD,eq] at there
  | some row =>
    have inside : c ∈ row := by simpa [List.getD,eq] using there
    obtain ⟨k,hk⟩ := List.mem_iff_getElem?.mp inside
    have outer : (row,r) ∈ rs.zipIdx := List.mem_zipIdx_iff_getElem?.mpr eq
    have inner : (c,k) ∈ row.zipIdx := List.mem_zipIdx_iff_getElem?.mpr hk
    exact ⟨(r,((r,k),color c)),List.mem_flatMap.mpr
      ⟨(row,r),outer,List.mem_map_of_mem inner⟩,rfl,rfl⟩

theorem fullCore_from_trace {q : Input} (shape : Shape q) (rs : List (List Nat))
    (assigned : Assignment) (hops : Hops) (marks_eq : marked q = marks rs)
    (distinctRows : ((ordinary rs assigned).map Prod.fst).Nodup)
    (distinctColors : ((ordinary rs assigned).map (fun t => t.2.2)).Nodup)
    (paletteFits : (q.2.map Prod.snd).toFinset.card ≤ (ordinary rs assigned).length)
    (positive : (ordinary rs assigned).length < q.1.1.length)
    (checked : (List.range q.1.1.length).all (checkTrace rs assigned hops) = true) :
    fullCore q = List.range q.1.1.length := by
  have valid : verifyTargets q (ordinary rs assigned) = true := by
    apply verifyTargets_exact.mpr
    refine ⟨distinctRows,distinctColors,fun t offered => ?_⟩
    rw [marks_eq]
    exact (List.mem_filter.mp offered).1
  obtain ⟨m,encodes,size⟩ := decoded_matching shape valid
  let palette := (q.2.map Prod.snd).toFinset
  have maxMatch (other : Matching (system q shape)) : other.colors.card ≤ m.colors.card := by
    have included : other.colors ⊆ palette := by
      intro c used
      let k : {c // c ∈ other.colors} := ⟨c,used⟩
      exact List.mem_toFinset.mpr (List.mem_map.mpr
        ⟨other.option k,(other.offered k).2.1,other.correct k⟩)
    rw [size]
    exact (Finset.card_le_card included).trans paletteFits
  apply fullCore_of_rank shape m maxMatch (Nat.sub_pos_of_lt (size.symm ▸ positive)) (fun i => rank hops i.val)
  intro i
  have good := List.all_eq_true.mp checked i.val (List.mem_range.mpr i.isLt)
  unfold checkTrace at good
  cases path : (hops.getD i.val (0,none)).2 with
  | none =>
    rw [path] at good
    have no : assigned.getD i.val none = none := by
      cases status : assigned.getD i.val none <;> simp [status] at good ⊢
    left
    intro c eq
    have entry := (encodes ((m.row c).val,m.option c)).mpr ⟨c,rfl⟩
    have targetKnown := beq_iff_eq.mp (List.mem_filter.mp entry).2
    change target assigned (m.row c).val = some (m.option c).2 at targetKnown
    rw [eq,target,no] at targetKnown
    contradiction
  | some next =>
    obtain ⟨j,c⟩ := next
    rw [path] at good
    have checks : ((rank hops j < rank hops i.val ∧ assigned.getD i.val none = some c) ∧
        c ∈ rs.getD i.val []) ∧ c ∈ rs.getD j [] := by
      simpa only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,List.contains_iff_mem] using good
    obtain ⟨a,ha,atRow,atColor⟩ := row_mark rs checks.1.2
    obtain ⟨b,hb,atParent,parentColor⟩ := row_mark rs checks.2
    have aListed : a ∈ ordinary rs assigned := List.mem_filter.mpr ⟨ha,beq_iff_eq.mpr (by
      rw [atColor,atRow,target,checks.1.1.2]
      rfl)⟩
    obtain ⟨label,equal⟩ := (encodes a).mp aListed
    have bListed : b ∈ marked q := marks_eq.symm ▸ hb
    obtain ⟨fits,offered⟩ := (marked_exact shape b).mp bListed
    let parent : At q := ⟨b.1,fits⟩
    have below : rank hops parent.val < rank hops i.val := by
      change rank hops b.1 < rank hops i.val
      rw [atParent]
      exact checks.1.1.1
    have matchedAt : m.row label = i := Fin.ext ((congrArg Prod.fst equal).symm.trans atRow)
    have same : b.2.2 = label.val :=
      parentColor.trans (atColor.symm.trans ((congrArg (fun x : Mark => x.2.2) equal).trans (m.correct label)))
    have available := HallProbe.offered_color shape parent offered
    exact Or.inr ⟨parent,label,below,matchedAt,same ▸ available⟩

end CanonicalResidual.ChoiceCapacity.Transversal.Deficit.HallProbe.Ranked
