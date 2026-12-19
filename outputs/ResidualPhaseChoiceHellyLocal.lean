import ResidualPhaseChoiceHellyExact
import ResidualPhaseChoicePairDegreeTwo

/-! Check common pivot witnesses only on triples of distinct neighboring rows. -/
namespace CanonicalResidual.ProjectionWidth.ChoiceHelly.Local

open Cslib.Logic.PL
open ChoicePair (Domain Choice Relation State offer allowed joint support others options)

def nearOptions (s : State) (r : Domain) : List Choice :=
  options (ChoicePair.neighbors s.2 r (others s.1 r))

def keptPair (before : Relation) (r : Domain) (a b : Choice) : Bool :=
  allowed before a b && joint before r a b

def obstruction (before : Relation) (r : Domain) (a b c : Choice) : Bool :=
  (a.1 != b.1) && (a.1 != c.1) && (b.1 != c.1) &&
    keptPair before r a b && keptPair before r a c && keptPair before r b c &&
    !commonThree before r a b c

def scan (before : Relation) (r : Domain) (pool : List Choice) : Bool :=
  pool.any fun a => pool.any fun b => pool.any (obstruction before r a b)

def badLocal (s : State) (r : Domain) : Bool := scan s.2 r (nearOptions s r)

theorem badLocal_iff {s : State} {r : Domain} :
    badLocal s r = true ↔
      ∃ a ∈ nearOptions s r, ∃ b ∈ nearOptions s r, ∃ c ∈ nearOptions s r,
        a.1 ≠ b.1 ∧ a.1 ≠ c.1 ∧ b.1 ≠ c.1 ∧
        keptPair s.2 r a b = true ∧ keptPair s.2 r a c = true ∧ keptPair s.2 r b c = true ∧
        commonThree s.2 r a b c = false := by
  simp only [badLocal,scan,List.any_eq_true,obstruction,Bool.and_eq_true_iff,bne_iff_ne,Bool.not_eq_true',and_assoc]

private theorem option_origin {ds : List Domain} {a : Choice} (ha : a ∈ options ds) :
    ∃ d ∈ ds, a.2 ∈ d.1 ∧ a.1 = d.2 := by
  obtain ⟨d,hd,found⟩ := List.mem_flatMap.mp ha
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp found
  exact ⟨d,hd,hl,rfl⟩

private theorem option_present {ds : List Domain} {a : Choice} {d : Domain}
    (hd : d ∈ ds) (lives : a.2 ∈ d.1) (id : a.1 = d.2) : a ∈ options ds := by
  have eq : offer d a.2 = a := Prod.ext id.symm rfl
  exact eq ▸ ChoicePair.offer_mem hd lives

theorem projected_option {s : State} {r : Domain} {a : Choice} :
    a ∈ options (ChoiceHelly.project s r).1 ↔
      a ∈ options (others s.1 r) ∧ support s.2 r a = true := by
  constructor
  · intro here
    obtain ⟨d,hd,hl,eq⟩ := option_origin here
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hd
    obtain ⟨atP,live⟩ := List.mem_filter.mp hl
    have same : offer p a.2 = a := Prod.ext eq.symm rfl
    exact ⟨option_present hp atP eq, same ▸ live⟩
  · rintro ⟨here,live⟩
    obtain ⟨p,hp,hl,eq⟩ := option_origin here
    have same : offer p a.2 = a := Prod.ext eq.symm rfl
    exact option_present (List.mem_map_of_mem hp) (List.mem_filter.mpr ⟨hl,same.symm ▸ live⟩) eq

private theorem near_in_rest {s : State} {r : Domain} {a : Choice} (seen : a ∈ nearOptions s r) :
    a ∈ options (others s.1 r) := by
  obtain ⟨d,hd,hl,id⟩ := option_origin seen
  exact option_present (List.mem_filter.mp hd).1 hl id

private theorem universal_off_boundary {s : State} {r : Domain} {a : Choice}
    (found : a ∈ options (others s.1 r)) (absent : a ∉ nearOptions s r) :
    ∀ u ∈ r.1, allowed s.2 (offer r u) a = true := by
  obtain ⟨d,hd,used,id⟩ := option_origin found
  have named : offer d a.2 = a := Prod.ext id.symm rfl
  intro u hu
  apply Bool.eq_true_of_not_eq_false
  intro deny
  apply absent
  have conflict : ChoicePair.touches s.2 r d = true :=
    List.any_eq_true.mpr ⟨u,hu,List.any_eq_true.mpr ⟨a.2,used,by simp [named,deny]⟩⟩
  exact option_present (List.mem_filter.mpr ⟨hd,conflict⟩) used id

private theorem coherent_same {rel : Relation} {a b : Choice} (ids : a.1 = b.1)
    (pass : coherent rel a b = true) : a = b :=
  Prod.ext ids (by simpa [coherent,ids] using pass)

private theorem coherent_joint {s : State} {r : Domain} {a b : Choice}
    (aLive : a ∈ options (ChoiceHelly.project s r).1)
    (edge : coherent (ChoiceHelly.project s r).2 a b = true) : joint s.2 r a b = true := by
  by_cases ids : a.1 = b.1
  · have eq := coherent_same ids edge
    subst b
    simpa [joint,support] using (projected_option.mp aLive).2
  · have keep : allowed (constrain s.2 r) a b = true := by simpa [coherent,ids,project] using edge
    exact (allowed_constrain ..).mp keep |>.2

private theorem joint_left {rel : Relation} {r : Domain} {a b : Choice} (ok : joint rel r a b = true) :
    support rel r a = true := by
  obtain ⟨z,hz,has⟩ := List.any_eq_true.mp ok
  exact List.any_eq_true.mpr ⟨z,hz,(Bool.and_eq_true_iff.mp has).1⟩

private theorem joint_right {rel : Relation} {r : Domain} {a b : Choice} (ok : joint rel r a b = true) :
    support rel r b = true := by
  obtain ⟨z,hz,has⟩ := List.any_eq_true.mp ok
  exact List.any_eq_true.mpr ⟨z,hz,(Bool.and_eq_true_iff.mp has).2⟩

private theorem common_rotate (rel : Relation) (r : Domain) (a b c : Choice) :
    commonThree rel r a b c = commonThree rel r b c a := by
  apply List.any_congr rfl
  intro _
  ac_rfl

private theorem common_swap (rel : Relation) (r : Domain) (a b c : Choice) :
    commonThree rel r a b c = commonThree rel r a c b := by
  apply List.any_congr rfl
  intro _
  ac_rfl

private theorem failed_near {s : State} {r : Domain} {a b c : Choice}
    (aLive : a ∈ options (ChoiceHelly.project s r).1) (bc : joint s.2 r b c = true)
    (fail : commonThree s.2 r a b c = false) : a ∈ nearOptions s r := by
  by_contra absent
  obtain ⟨z,hz,tests⟩ := List.any_eq_true.mp bc
  have aa := universal_off_boundary (projected_option.mp aLive).1 absent z hz
  have yes : commonThree s.2 r a b c = true := List.any_eq_true.mpr
    ⟨z,hz,by simp [aa,(Bool.and_eq_true_iff.mp tests).1,(Bool.and_eq_true_iff.mp tests).2]⟩
  exact Bool.false_ne_true (fail.symm.trans yes)

private theorem failed_distinct {s : State} {r : Domain} {a b c : Choice}
    (ab : coherent (ChoiceHelly.project s r).2 a b = true) (ac : joint s.2 r a c = true)
    (fail : commonThree s.2 r a b c = false) : a.1 ≠ b.1 := by
  intro ids
  have eq := coherent_same ids ab
  subst b
  have yes : commonThree s.2 r a a c = true := by simpa [commonThree,joint] using ac
  exact Bool.false_ne_true (fail.symm.trans yes)

private theorem pair_after {s : State} {r : Domain} {a b : Choice} (ids : a.1 ≠ b.1) :
    coherent (ChoiceHelly.project s r).2 a b = true ↔ keptPair s.2 r a b = true := by
  simpa only [coherent,beq_eq_false_iff_ne.mpr ids,Bool.false_eq_true,ite_false,project,keptPair,
    Bool.and_eq_true_iff] using allowed_constrain s.2 r a b

theorem badLocal_eq (s : State) (r : Domain) : badLocal s r = ChoiceHelly.bad s.2 r (project s r) := by
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro hit
    obtain ⟨a,ha,b,hb,c,hc,abD,acD,bcD,ab,ac,bc,stop⟩ := badLocal_iff.mp hit
    have abJoint := (Bool.and_eq_true_iff.mp ab).2
    have acJoint := (Bool.and_eq_true_iff.mp ac).2
    have aLive := projected_option.mpr ⟨near_in_rest ha,joint_left abJoint⟩
    have bLive := projected_option.mpr ⟨near_in_rest hb,joint_right abJoint⟩
    have cLive := projected_option.mpr ⟨near_in_rest hc,joint_right acJoint⟩
    have abAfter := (pair_after abD).mpr ab
    have acAfter := (pair_after acD).mpr ac
    have bcAfter := (pair_after bcD).mpr bc
    exact List.any_eq_true.mpr ⟨a,aLive,List.any_eq_true.mpr
      ⟨b,bLive,Bool.and_eq_true_iff.mpr ⟨abAfter,List.any_eq_true.mpr
        ⟨c,cLive,by simp [acAfter,bcAfter,stop]⟩⟩⟩⟩
  · intro hit
    obtain ⟨a,ha,first⟩ := List.any_eq_true.mp hit
    obtain ⟨b,hb,second⟩ := List.any_eq_true.mp first
    obtain ⟨ab,later⟩ := Bool.and_eq_true_iff.mp second
    obtain ⟨c,hc,third⟩ := List.any_eq_true.mp later
    obtain ⟨checks,no⟩ := Bool.and_eq_true_iff.mp third
    obtain ⟨ac,bc⟩ := Bool.and_eq_true_iff.mp checks
    have stop := (Bool.not_eq_true' _).mp no
    have abJ := coherent_joint ha ab
    have acJ := coherent_joint ha ac
    have bcJ := coherent_joint hb bc
    have caJ : joint s.2 r c a = true := by simpa [joint,Bool.and_comm] using acJ
    have rotate := (common_rotate s.2 r a b c).symm.trans stop
    have rotateTwice := (common_rotate s.2 r b c a).symm.trans rotate
    have abD := failed_distinct ab acJ stop
    have acD := failed_distinct ac abJ ((common_swap s.2 r a b c).symm.trans stop)
    have bcD := failed_distinct bc (by simpa [joint,Bool.and_comm] using abJ)
      (by exact rotate : commonThree s.2 r b c a = false)
    exact badLocal_iff.mpr
      ⟨a,failed_near ha bcJ stop,b,failed_near hb caJ rotate,c,failed_near hc abJ rotateTwice,
        abD,acD,bcD,(pair_after abD).mp ab,(pair_after acD).mp ac,(pair_after bcD).mp bc,stop⟩

def eligible (s : State) (r : Domain) : Bool := decide (r.1.length ≤ 3) && !badLocal s r

theorem eligible_eq (s : State) (r : Domain) : eligible s r = ChoiceHelly.eligible s r := by
  simp only [eligible,ChoiceHelly.eligible,badLocal_eq]

def pick (s : State) : Option Domain := s.1.find? (eligible s)

def advance (s : State) : State :=
  if ChoicePair.emptyDomain s then s else (pick s).elim s (project s)

theorem advance_eq (s : State) : advance s = ChoiceHelly.advance s := by
  have same : pick s = ChoiceHelly.pick s := by
    apply List.find?_congr
    exact fun r _ => eligible_eq s r
  simp [advance,ChoiceHelly.advance,same]

def sweep (s : State) : State := advance^[s.1.length] s

theorem sweep_eq (s : State) : sweep s = ChoiceHelly.sweep s := by
  have same : advance = ChoiceHelly.advance := funext advance_eq
  simp [sweep,ChoiceHelly.sweep,same]

theorem sweep_exact {s : State} (unique : ChoicePair.Unique s) : ChoicePair.Model (sweep s) ↔ ChoicePair.Model s :=
  by rw [sweep_eq]; exact ChoiceHelly.sweep_exact unique

end CanonicalResidual.ProjectionWidth.ChoiceHelly.Local
