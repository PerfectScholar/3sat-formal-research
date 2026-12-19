import ResidualWideRelativeColourCrownRecovery
import ResidualColourCutFactorRun

namespace CanonicalResidual.ColourApexFold.CrownAdmission

open CrownRecovery (Layout layout representative representatives compress compressWith)
open TerminalPadding.PairBank.Choice

set_option maxHeartbeats 480000

abbrev Plan := Graph × (Layout × List Edge)
abbrev Book := List (Nat × List Nat)
abbrev Prepared := Plan × (Graph × Book)

namespace Plan

abbrev graph (p : Plan) : Graph := p.1
abbrev core (p : Plan) : List Nat := p.2.1.1
abbrev stems (p : Plan) : List Nat := p.2.1.2
abbrev tags (p : Plan) : List Edge := p.2.2
abbrev tag (p : Plan) (x : Nat) : Nat := SignedTwin.lookup p.tags x

def make (g : Graph) : Plan :=
  let chosen := layout g
  (g,chosen,representatives g chosen)

def output (p : Plan) : Graph :=
  let out := SignedTwin.emit (induce p.graph p.core,p.tags)
  (out.1.dedup,out.2.dedup)

def group (p : Plan) (r : Nat) : List Nat := p.core.filter (fun x => p.tag x == r)

def quartet (p : Plan) (r : Nat) : List Nat := (p.group r).take 4

def book (p : Plan) (rs : List Nat) : Book := rs.map (fun r => (r,p.quartet r))

def prepare (p : Plan) : Prepared :=
  let q := p.output
  (p,q,p.book q.1)

theorem make_tag (g : Graph) {x : Nat} (hx : x ∈ (layout g).1) :
    (make g).tag x = representative g (layout g) x := TileKeys.lookup_map x _ hx

theorem make_output (g : Graph) : (make g).output = CrownRecovery.compress g := rfl

theorem make_core_live (g : Graph) : (make g).core ⊆ g.1 := by
  intro x hx
  exact List.mem_dedup.mp (List.mem_filter.mp hx).1

theorem make_nodup (g : Graph) : (make g).core.Nodup := (List.nodup_dedup _).filter _

theorem make_disjoint (g : Graph) {x : Nat} (hx : x ∈ (make g).core) : x ∉ (make g).stems := by
  have h := (List.mem_filter.mp hx).2
  simp only [Bool.and_eq_true_iff,Bool.not_eq_true'] at h
  intro found
  exact Bool.noConfusion (h.2.symm.trans (List.contains_iff_mem.mpr found))

theorem mem_group {p : Plan} {r x : Nat} : x ∈ p.group r ↔ x ∈ p.core ∧ p.tag x = r := by
  simp only [group,List.mem_filter,beq_iff_eq]

theorem quartet_correct {p : Plan} {r x : Nat} (hx : x ∈ p.quartet r) : x ∈ p.core ∧ p.tag x = r :=
  mem_group.mp (List.mem_of_mem_take hx)

theorem output_vertex {p : Plan} {x : Nat} :
    x ∈ p.output.1 ↔ x ∈ p.core ∧ p.tag x = x := by
  change x ∈ (p.core.filter (SignedTwin.stableName p.tags)).dedup ↔ _
  simp only [List.mem_dedup,List.mem_filter,SignedTwin.stableName,beq_iff_eq]

theorem output_edge {p : Plan} {e : Edge} :
    e ∈ p.output.2 ↔ ∃ uv ∈ p.graph.2,uv.1 ∈ p.core ∧ uv.2 ∈ p.core ∧ e = (p.tag uv.1,p.tag uv.2) := by
  change e ∈ ((induce p.graph p.core).2.map (fun uv => (p.tag uv.1,p.tag uv.2))).dedup ↔ _
  simp only [induce,List.mem_dedup,List.mem_map,List.mem_filter,Bool.and_eq_true_iff,List.contains_iff_mem]
  constructor
  · rintro ⟨uv,⟨he,ha,hb⟩,rfl⟩
    exact ⟨uv,he,ha,hb,rfl⟩
  · rintro ⟨uv,he,ha,hb,rfl⟩
    exact ⟨uv,⟨he,ha,hb⟩,rfl⟩

def tagsOK (p : Plan) : Bool :=
  p.core.all fun x => p.core.contains (p.tag x) && (p.tag (p.tag x) == p.tag x)

def edgeOK (p : Plan) (uv : Edge) : Bool :=
  (p.core.contains uv.1 && p.core.contains uv.2 && (p.tag uv.1 != p.tag uv.2)) ||
  (p.stems.contains uv.1 && !p.stems.contains uv.2) ||
  (p.stems.contains uv.2 && !p.stems.contains uv.1)

def attachments (p : Plan) (s : Nat) : List Nat :=
  (p.core.filter (adjacent p.graph s)).map p.tag

def sameAttachment (ns : List Nat) : Bool := ns.all fun x => x == ns.headD x

def stemOK (p : Plan) (s : Nat) : Bool := sameAttachment (p.attachments s)

theorem attachment_mem {p : Plan} {s r : Nat} :
    r ∈ p.attachments s ↔ ∃ v ∈ p.core,adjacent p.graph s v = true ∧ p.tag v = r := by
  simp only [attachments,List.mem_map,List.mem_filter,and_assoc]

theorem attachment_exact (ns : List Nat) :
    sameAttachment ns = true ↔ ∀ a ∈ ns,∀ b ∈ ns,a = b := by
  cases ns with
  | nil => simp [sameAttachment]
  | cons x xs =>
    simp only [sameAttachment,List.headD_cons,List.all_eq_true,beq_iff_eq]
    exact ⟨fun h a ha b hb => (h a ha).trans (h b hb).symm,
      fun h a ha => h a ha x List.mem_cons_self⟩

theorem edge_ok_exact {p : Plan} {uv : Edge} : p.edgeOK uv = true ↔
    (uv.1 ∈ p.core ∧ uv.2 ∈ p.core ∧ p.tag uv.1 ≠ p.tag uv.2) ∨
    (uv.1 ∈ p.stems ∧ uv.2 ∉ p.stems) ∨ (uv.2 ∈ p.stems ∧ uv.1 ∉ p.stems) := by
  simp [edgeOK,and_assoc,or_assoc]

end Plan

def pick (b : Book) (r : Nat) : List Nat := TileKeys.lookup [] b r

theorem pick_from_book {p : Plan} {r : Nat} (used : r ∈ p.output.1) :
    pick (p.book p.output.1) r = p.quartet r := TileKeys.lookup_map [] p.quartet used

def misses (g : Graph) (a b : Nat) (right : List Nat) : List Nat :=
  right.filter fun w => !adjacent g a w && !adjacent g b w

/-- Two names from each side cannot form an empty crossing. -/
def crossingOK (g : Graph) (left right : List Nat) : Bool :=
  left.all fun a => left.all fun b => (a == b) || decide ((misses g a b right).length ≤ 1)

theorem crossing_ok_exact {g : Graph} {left right : List Nat} : crossingOK g left right = true ↔
    ∀ a ∈ left,∀ b ∈ left,a ≠ b → (misses g a b right).length ≤ 1 := by
  simp only [crossingOK,List.all_eq_true,Bool.or_eq_true_iff,beq_iff_eq,decide_eq_true_eq]
  constructor
  · intro h a ha b hb ne
    exact (h a ha b hb).resolve_left ne
  · intro h a ha b hb
    by_cases same : a = b
    · exact Or.inl same
    · exact Or.inr (h a ha b hb same)

def taggedCrossing (q : Prepared) (e : Edge) : Bool :=
  crossingOK q.1.graph (pick q.2.2 e.1) (pick q.2.2 e.2)

def check (q : Prepared) : Bool :=
  q.1.tagsOK &&
    q.1.graph.2.all q.1.edgeOK &&
    q.1.stems.all q.1.stemOK &&
    q.2.2.all (fun row => decide (row.2.length = 4)) &&
    q.2.1.2.all (taggedCrossing q)

structure Ready (p : Plan) : Prop where
  tagged : ∀ x ∈ p.core,p.tag x ∈ p.core ∧ p.tag (p.tag x) = p.tag x
  edges : ∀ e ∈ p.graph.2,p.edgeOK e = true
  attachments : ∀ s ∈ p.stems,∀ a ∈ p.attachments s,∀ b ∈ p.attachments s,a = b
  four : ∀ r ∈ p.output.1,(p.quartet r).length = 4
  crosses : ∀ e ∈ p.output.2, crossingOK p.graph (pick (p.book p.output.1) e.1) (pick (p.book p.output.1) e.2) = true

theorem check_exact (p : Plan) : check p.prepare = true ↔ Ready p := by
  have tags : p.tagsOK = true ↔ ∀ x ∈ p.core,p.tag x ∈ p.core ∧ p.tag (p.tag x) = p.tag x := by
    simp [Plan.tagsOK,List.all_eq_true]
  have stems : (p.stems.all p.stemOK) = true ↔
      ∀ s ∈ p.stems,∀ a ∈ p.attachments s,∀ b ∈ p.attachments s,a = b := by
    simp only [List.all_eq_true,Plan.stemOK,Plan.attachment_exact]
  have four : (p.book p.output.1).all (fun row => decide (row.2.length = 4)) = true ↔
      ∀ r ∈ p.output.1,(p.quartet r).length = 4 := by
    simp [Plan.book,List.all_eq_true]
  unfold check Plan.prepare
  simp only [Bool.and_eq_true_iff,tags,stems,four,List.all_eq_true,taggedCrossing,and_assoc]
  exact ⟨fun ⟨a,b,c,d,e⟩ => ⟨a,b,c,d,e⟩,fun h => ⟨h.tagged,h.edges,h.attachments,h.four,h.crosses⟩⟩

end CanonicalResidual.ColourApexFold.CrownAdmission
