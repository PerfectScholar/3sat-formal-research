import ResidualChoiceFrontierMajorityValueSplitTerminalCutPortsTernarySummary

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Ports.Ternary

open SignedSharing (Form Triple Source)

def Distinct (p : Triple) : Prop := p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2

def Closed (f : Form) (p : Triple) (c : Names) : Prop :=
  ∀ r ∈ Ports.body f c, ∀ x ∈ Pivot.rowNames r, x ∈ c ∨ x ∈ ThreePortEdges.names p

abbrev Trial := Form × Triple × Names

def assignment (p : Triple) (v : Phase) (c : Names) (word : List Bool) : Nat → Bool :=
  UniformAutarky.read (ThreePortEdges.pins p v ++ c.zip word)

theorem assigned_phase {p : Triple} (different : Distinct p) (v : Phase) (c : Names) (word : List Bool) :
    ThreePortEdges.view p (assignment p v c word) = v := by
  obtain ⟨x,y,z⟩ := p
  obtain ⟨i,j,k⟩ := v
  obtain ⟨xy,xz,yz⟩ := different
  simp [ThreePortEdges.view,assignment,ThreePortEdges.pins,BoundedFree.read_cons,xy,xz,yz]

private theorem assignment_off (p : Triple) (v : Phase) (c : Names) (a : Nat → Bool)
    {x : Nat} (off : x ∉ ThreePortEdges.names p) (used : x ∈ c) :
    assignment p v c (c.map a) x = a x := by
  have absent (y : Nat) (live : y ∈ ThreePortEdges.names p) : y ≠ x := fun eq => off (eq ▸ live)
  have names : p.1 ≠ x ∧ p.2.1 ≠ x ∧ p.2.2 ≠ x :=
    ⟨absent _ (by simp [ThreePortEdges.names]),absent _ (by simp [ThreePortEdges.names]),
      absent _ (by simp [ThreePortEdges.names])⟩
  simp [assignment,ThreePortEdges.pins,BoundedFree.read_cons,names.1,names.2.1,names.2.2,
    BoundedFree.read_zip c a used]

def trial (t : Trial) (phase : Phase) (word : List Bool) : Bool :=
  t.1.all fun r => Ports.rowEval r (assignment t.2.1 phase t.2.2 word)

def test (cap : Nat) (t : Trial) (phase : Phase) : Bool :=
  (ConsequenceClosure.shortWords [false,true] cap).any (trial t phase)

theorem test_exact {cap : Nat} {t : Trial} (different : Distinct t.2.1) (small : t.2.2.length ≤ cap)
    (inside : ∀ r ∈ t.1, ∀ x ∈ Pivot.rowNames r, x ∈ t.2.2 ∨ x ∈ ThreePortEdges.names t.2.1)
    (phase : Phase) : test cap t phase = true ↔ Fiber t.1 t.2.1 phase := by
  constructor
  · intro ok
    obtain ⟨word,_,yes⟩ := List.any_eq_true.mp ok
    exact ⟨assignment t.2.1 phase t.2.2 word,
      fun r hr => (Ports.rowEval_exact ..).mp (List.all_eq_true.mp yes r hr),
      assigned_phase different phase _ _⟩
  · rintro ⟨a,works,values⟩
    refine List.any_eq_true.mpr ⟨t.2.2.map a,ConsequenceClosure.mem_shortWords.mpr ⟨by simpa,?_⟩,?_⟩
    · intro b _
      cases b <;> simp
    · apply List.all_eq_true.mpr
      intro r hr
      let b := assignment t.2.1 phase t.2.2 (t.2.2.map a)
      have agrees : ThreePortEdges.view t.2.1 b = ThreePortEdges.view t.2.1 a :=
        (assigned_phase different phase _ _).trans values.symm
      apply (Ports.rowEval_exact ..).mpr
      refine (Ports.row_congr (a := b) (b := a) ?_).mpr (works r hr)
      intro x hx
      by_cases port : x ∈ ThreePortEdges.names t.2.1
      · simp only [ThreePortEdges.names,List.mem_cons,List.not_mem_nil,or_false] at port
        rcases port with rfl | rfl | rfl
        · exact congrArg Prod.fst agrees
        · exact congrArg (fun v => v.2.1) agrees
        · exact congrArg (fun v => v.2.2) agrees
      · exact assignment_off _ _ _ _ port ((inside r hr x hx).resolve_right port)

def profile (cap : Nat) (t : Trial) : Phase :=
  (test cap t oddFirst,test cap t oddSecond,test cap t oddThird)

theorem profile_exact {cap : Nat} {t : Trial} (different : Distinct t.2.1) (small : t.2.2.length ≤ cap)
    (inside : ∀ r ∈ t.1, ∀ x ∈ Pivot.rowNames r, x ∈ t.2.2 ∨ x ∈ ThreePortEdges.names t.2.1) :
    Exact t.1 t.2.1 (profile cap t) :=
  ⟨test_exact different small inside _,test_exact different small inside _,test_exact different small inside _⟩

def replace (q : Query) (p : Triple) (c : Names) (bits : Phase) : Query :=
  (Ports.exterior q.1 c ++ summary p bits,q.2)

theorem replace_projects {f : Form} {p : Triple} {c : Names} {bits : Phase}
    (closed : Closed f p c) (boundary : ∀ x ∈ ThreePortEdges.names p, x ∉ c)
    (known : Exact (Ports.body f c) p bits) (b : Nat → Bool) :
    Source (Ports.exterior f c ++ summary p bits) b ↔
      ∃ a, Source f a ∧ ∀ x ∉ c, a x = b x := by
  have exterior_off {r : Triple} (used : r ∈ Ports.exterior f c) {x : Nat} (visible : x ∈ Pivot.rowNames r) :
      x ∉ c := by
    intro marked
    have touches := (Ports.touches_exact ..).mpr ⟨x,visible,marked⟩
    have sign := (List.mem_filter.mp used).2
    simp [touches] at sign
  constructor
  · intro knownModel
    obtain ⟨z,zModel,zPhase⟩ := (summary_exact known b).mp
      (fun r hr => knownModel r (List.mem_append_right _ hr))
    let a (x : Nat) := if x ∈ c then z x else b x
    have off (x : Nat) (hx : x ∉ c) : a x = b x := by simp [a,hx]
    refine ⟨a,fun r hr => ?_,off⟩
    cases touches : Ports.touches c r
    · have remains : r ∈ Ports.exterior f c := List.mem_filter.mpr ⟨hr,by simp [touches]⟩
      exact (Ports.row_congr (fun x hx => off x (exterior_off remains hx))).mpr
        (knownModel r (List.mem_append_left _ remains))
    · have localRow : r ∈ Ports.body f c := List.mem_filter.mpr ⟨hr,touches⟩
      refine (Ports.row_congr (a := a) (b := z) ?_).mpr (zModel r localRow)
      intro x hx
      rcases closed r localRow x hx with owned | port
      · simp [a,owned]
      · refine (off x (boundary x port)).trans ?_
        simp only [ThreePortEdges.names,List.mem_cons,List.not_mem_nil,or_false] at port
        rcases port with rfl | rfl | rfl
        · exact (congrArg Prod.fst zPhase).symm
        · exact (congrArg (fun v => v.2.1) zPhase).symm
        · exact (congrArg (fun v => v.2.2) zPhase).symm
  · rintro ⟨a,works,agrees⟩ r hr
    rcases List.mem_append.mp hr with remains | projected
    · exact (Ports.row_congr (fun x hx => agrees x (exterior_off remains hx))).mp
        (works r (List.mem_filter.mp remains).1)
    · have view : ThreePortEdges.view p a = ThreePortEdges.view p b := by
        unfold ThreePortEdges.view
        rw [agrees p.1 (boundary _ (by simp [ThreePortEdges.names])),
          agrees p.2.1 (boundary _ (by simp [ThreePortEdges.names])),
          agrees p.2.2 (boundary _ (by simp [ThreePortEdges.names]))]
      exact (summary_exact known b).mpr
        ⟨a,fun r hr => works r (List.mem_filter.mp hr).1,view⟩ r projected

theorem replace_pinned {q : Query} {p : Triple} {c : Names} {bits : Phase}
    (closed : Closed q.1 p c) (boundary : ∀ x ∈ ThreePortEdges.names p, x ∉ c)
    (h₁ : q.2.1 ∉ c) (h₂ : q.2.2 ∉ c) (known : Exact (Ports.body q.1 c) p bits) :
    Pinned (replace q p c bits) ↔ Pinned q := by
  constructor
  · rintro ⟨b,works,lo,hi⟩
    obtain ⟨a,model,agrees⟩ := (replace_projects closed boundary known b).mp works
    exact ⟨a,model,(agrees _ h₁).trans lo,(agrees _ h₂).trans hi⟩
  · rintro ⟨a,works,lo,hi⟩
    exact ⟨a,(replace_projects closed boundary known a).mpr ⟨a,works,fun _ _ => rfl⟩,lo,hi⟩

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Ports.Ternary
