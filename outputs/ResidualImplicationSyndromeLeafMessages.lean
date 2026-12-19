import ResidualImplicationSyndromePartitionNative
import ResidualProbeSharedSeedPairCoverSignedInteractionSourceTorsoContextAffineLocalRankConsensusAliasSaturationContextGroundNative

/-! Eliminate ordered mixed packets across single-name interfaces without branching the suffix. -/
namespace CanonicalResidual.ImplicationSyndrome.SharedFrame.LeafMessages

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PhaseJoin.AffineClauseVolume (Query Satisfiable)
namespace Ground
export CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw.ContextGround
  (rewrite rewrite_exact rewrite_poly)
end Ground

set_option maxHeartbeats 2600000
set_option maxRecDepth 15500

abbrev Message := Bool × Clause Nat
abbrev Status := Option Message
abbrev Job := Query × Names

def Pins (pins : Clause Nat) (a : Nat → Bool) : Prop := ∀ l ∈ pins, a l.1 = l.2

def Models (qs : List Query) (a : Nat → Bool) : Prop := ∀ q ∈ qs, Partition.Holds q a

def Feasible (qs : List Query) (s : Status) : Prop :=
  ∃ answer, s = some answer ∧ answer.1 = true ∧ ∃ a, Models qs a ∧ Pins answer.2 a

def permits (q : Query) (ns : Names) (a : Nat → Bool) : Prop :=
  ∃ b, Partition.Holds q b ∧ ∀ v ∈ ns, b v = a v

def pin (q : Query) (v : Nat) (b : Bool) : Query :=
  Ground.rewrite q [(v,b)]

theorem pin_sat (q : Query) (v : Nat) (b : Bool) :
    Satisfiable (pin q v b) ↔ ∃ a, Partition.Holds q a ∧ a v = b := by
  apply exists_congr
  intro a
  exact (Ground.rewrite_exact q [(v,b)] a).trans (by
    simp only [Partition.Holds,List.forall_mem_singleton,and_assoc])

def scalar (v : Nat) (p : Bool × Bool) : Message :=
  match p with
  | (false,false) => (false,[])
  | (false,true) => (true,[(v,true)])
  | (true,false) => (true,[(v,false)])
  | (true,true) => (true,[])

theorem scalar_exact (v : Nat) (l h : Bool) (a : Nat → Bool) :
    (scalar v (l,h)).1 = true ∧ Pins (scalar v (l,h)).2 a ↔
      (if a v then h else l) = true := by
  cases l <;> cases h <;> cases av : a v <;> simp [scalar,Pins,av]

def report (k : Nat) (q : Query) (ns : Names) : Status :=
  match ns with
  | [] => (Partition.solve k q).map (fun b => (b,[]))
  | [v] => (Partition.solve k (pin q v false)).bind fun l =>
      (Partition.solve k (pin q v true)).map fun h => scalar v (l,h)
  | _ => none

theorem report_exact {k : Nat} {q : Query} {ns : Names} {msg : Message}
    (found : report k q ns = some msg) (a : Nat → Bool) :
    msg.1 = true ∧ Pins msg.2 a ↔ permits q ns a := by
  rcases ns with _ | ⟨v,_ | ⟨w,rest⟩⟩
  · obtain ⟨b,hit,rfl⟩ := Option.map_eq_some_iff.mp found
    simpa [permits,Pins,Satisfiable,Partition.Holds] using Partition.solve_exact hit
  · obtain ⟨l,hitL,step⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨h,hitH,rfl⟩ := Option.map_eq_some_iff.mp step
    rw [scalar_exact]
    have low := (Partition.solve_exact hitL).trans (pin_sat q v false)
    have high := (Partition.solve_exact hitH).trans (pin_sat q v true)
    cases atV : a v
    · simpa only [atV,Bool.false_eq_true,ite_false,permits,List.forall_mem_singleton] using low
    · simpa only [atV,ite_true,permits,List.forall_mem_singleton] using high
  · cases found

theorem report_size {k : Nat} {q : Query} {ns : Names} {msg : Message}
    (found : report k q ns = some msg) :
    msg.2 = [] ∨ ∃ l : Literal Nat, msg.2 = [l] ∧ l.1 ∈ ns := by
  rcases ns with _ | ⟨v,_ | ⟨w,rest⟩⟩
  · obtain ⟨b,hit,rfl⟩ := Option.map_eq_some_iff.mp found
    exact .inl rfl
  · obtain ⟨l,_,step⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨h,_,rfl⟩ := Option.map_eq_some_iff.mp step
    cases l <;> cases h <;> simp [scalar]
  · cases found

def scope (qs : List Query) : Names := qs.flatMap names

def boundary (q : Query) (rest : Names) : Names :=
  ((names q).dedup).filter rest.contains

theorem boundary_mem {q : Query} {rest : Names} {v : Nat} :
    v ∈ boundary q rest ↔ v ∈ names q ∧ v ∈ rest := by
  simp only [boundary,List.mem_filter,List.mem_dedup,List.contains_iff_mem]

def touches (q : Query) (l : Literal Nat) : Bool := (names q).contains l.1

def incoming (q : Query) (ps : Clause Nat) : Clause Nat := ps.filter (touches q)
def bypass (q : Query) (ps : Clause Nat) : Clause Nat := ps.filter fun l => !touches q l

def attach (q : Query) (ps : Clause Nat) : Query :=
  (q.1,(ps.map fun l => [l]) ++ q.2)

theorem attach_exact (q : Query) (ps : Clause Nat) (a : Nat → Bool) :
    Partition.Holds (attach q ps) a ↔ Partition.Holds q a ∧ Pins ps a := by
  simp only [Partition.Holds,attach,CNF.eval_append,Bool.and_eq_true,Pins]
  have units : CNF.eval a (ps.map fun l => [l]) = true ↔ ∀ l ∈ ps, a l.1 = l.2 := by
    simp only [CNF.eval_eq_true_iff,List.forall_mem_map,
      Clause.eval_cons,Clause.eval_nil,Bool.or_false,Literal.eval_eq_true_iff]
  rw [units]
  tauto

def dispatch (k : Nat) (job : Job) (ps : Clause Nat) : Status :=
  (report k (attach job.1 (incoming job.1 ps)) (boundary job.1 job.2)).map fun msg =>
    (msg.1,msg.2 ++ bypass job.1 ps)

def advance (k : Nat) (st : Status) (job : Job) : Status :=
  st.bind fun s => if s.1 then dispatch k job s.2 else some s

private theorem holds_congr {q : Query} {a b : Nat → Bool}
    (same : ∀ v ∈ names q, a v = b v) (model : Partition.Holds q a) : Partition.Holds q b := by
  refine ⟨?_,?_⟩
  · intro e he
    have eq : e.vars.map a = e.vars.map b := List.map_congr_left fun v hv =>
      same v (List.mem_append_left _ (XORSAT.mem_labels.mpr ⟨e,he,hv⟩))
    simpa only [AffineEquation.Holds,← eq] using model.1 e he
  · have eq : q.2.eval a = q.2.eval b := CNF.eval_congr fun v hv =>
      same v (List.mem_append_right _ (CNF.mem_distinctVars.mpr hv))
    exact eq ▸ model.2

private theorem pin_split (q : Query) (ps : Clause Nat) (a : Nat → Bool) :
    Pins ps a ↔ Pins (incoming q ps) a ∧ Pins (bypass q ps) a := by
  constructor
  · intro h
    exact ⟨fun _ used => h _ (List.mem_filter.mp used).1,
      fun _ used => h _ (List.mem_filter.mp used).1⟩
  · rintro ⟨inside,outside⟩ l used
    cases seen : touches q l
    · exact outside l (List.mem_filter.mpr ⟨used,by simp [seen]⟩)
    · exact inside l (List.mem_filter.mpr ⟨used,seen⟩)

theorem dispatch_exact {k : Nat} (q : Query) (rest : List Query) (ps : Clause Nat)
    {s : Message} (done : dispatch k (q,scope rest) ps = some s) :
    Feasible (q::rest) (some (true,ps)) ↔ Feasible rest (some s) := by
  classical
  obtain ⟨msg,found,rfl⟩ := Option.map_eq_some_iff.mp done
  constructor
  · rintro ⟨_,eq,_,a,model,pins⟩
    cases eq
    have pinning := (pin_split q ps a).mp pins
    have qSat := (attach_exact q (incoming q ps) a).mpr ⟨model q List.mem_cons_self,pinning.1⟩
    have reply := (report_exact found a).mpr ⟨a,qSat,fun _ _ => rfl⟩
    refine ⟨_,rfl,reply.1,a,fun p hp => model p (List.mem_cons_of_mem _ hp),?_⟩
    intro l used
    exact (List.mem_append.mp used).elim (reply.2 l) (pinning.2 l)
  · rintro ⟨_,eq,live,a,remaining,pins⟩
    cases eq
    have h : msg.1 = true ∧ Pins msg.2 a :=
      ⟨live,fun l used => pins l (List.mem_append_left _ used)⟩
    obtain ⟨b,qSat,atBoundary⟩ := (report_exact found a).mp h
    let merged (v : Nat) := if v ∈ names q then b v else a v
    have readsQ (v : Nat) (hv : v ∈ names q) : merged v = b v := ite_eq_left hv
    have readsOld (v : Nat) (hv : v ∈ scope rest) : merged v = a v := by
      by_cases inQ : v ∈ names q
      · exact (readsQ v inQ).trans (atBoundary v (boundary_mem.mpr ⟨inQ,hv⟩))
      · exact ite_eq_right inQ
    have local_ := (attach_exact q (incoming q ps) b).mp qSat
    refine ⟨_,rfl,rfl,merged,?_,(pin_split q ps merged).mpr ⟨?_,?_⟩⟩
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | tail
      · exact holds_congr (fun v hv => (readsQ v hv).symm) local_.1
      · exact holds_congr (fun v hv => (readsOld v (List.mem_flatMap.mpr ⟨p,tail,hv⟩)).symm)
          (remaining p tail)
    · intro l used
      exact (readsQ l.1 (List.contains_iff_mem.mp (List.mem_filter.mp used).2)).trans (local_.2 l used)
    · intro l used
      have off : l.1 ∉ names q := by
        intro seen
        have tag : touches q l = true := List.contains_iff_mem.mpr seen
        have flag := (List.mem_filter.mp used).2
        simp [tag] at flag
      exact (show merged l.1 = a l.1 from ite_eq_right off).trans
        (pins l (List.mem_append_right _ used))

def program : List Query → List Job
  | [] => []
  | q::rest => (q,scope rest)::program rest

def run (k : Nat) (s : Status) (qs : List Query) : Status :=
  (program qs).foldl (advance k) s

def finish (s : Status) : Option Bool :=
  s.map Prod.fst

def decide (k : Nat) (qs : List Query) : Option Bool :=
  finish (run k (some (true,[])) qs)

private theorem final_incoming {k : Nat} {s : Status} {qs : List Query} {res : Message}
    (found : run k s qs = some res) :
    Feasible qs s ↔ Feasible [] (some res) := by
  induction qs generalizing s with
  | nil =>
    change s = some res at found
    rw [found]
  | cons q qs ih =>
    change run k (advance k s (q,scope qs)) qs = some res at found
    have tail := ih found
    cases s with
    | none =>
      have absorbs : run k none qs = none := by
        unfold run
        induction program qs with
        | nil => rfl
        | cons j js equal => exact equal
      rw [show advance k none (q,scope qs) = none from rfl,absorbs] at found
      contradiction
    | some state =>
      rcases state with ⟨live,ps⟩
      cases live
      · have frozen : advance k (some (false,ps)) (q,scope qs) = some (false,ps) := rfl
        rw [frozen] at tail
        have impossible (us : List Query) : ¬Feasible us (some (false,ps)) := by
          rintro ⟨t,eq,ht,_⟩
          cases eq
          contradiction
        exact (iff_of_false (impossible _) (impossible _)).trans tail
      · cases bit : dispatch k (q,scope qs) ps with
        | none =>
          have absorbs : run k none qs = none := by
            unfold run
            induction program qs with
            | nil => rfl
            | cons j js equal => exact equal
          rw [show advance k (some (true,ps)) (q,scope qs) = dispatch k (q,scope qs) ps from rfl,
            bit,absorbs] at found
          contradiction
        | some ans =>
          have same : advance k (some (true,ps)) (q,scope qs) = some ans := bit
          rw [same] at tail
          exact (dispatch_exact q qs ps bit).trans tail

def Scoped (qs : List Query) (s : Status) : Prop :=
  ∀ msg, s = some msg → msg.1 = true → ∀ l ∈ msg.2, l.1 ∈ scope qs

private theorem dispatch_scope {k : Nat} {q : Query} {rest : List Query} {ps : Clause Nat}
    (initial : ∀ l ∈ ps, l.1 ∈ scope (q::rest))
    {msg : Message} (done : dispatch k (q,scope rest) ps = some msg) :
    ∀ l ∈ msg.2, l.1 ∈ scope rest := by
  obtain ⟨out,accepted,rfl⟩ := Option.map_eq_some_iff.mp done
  intro l used
  rcases List.mem_append.mp used with fresh | copied
  · rcases report_size accepted with empty | ⟨t,one,atPort⟩
    · rw [empty] at fresh
      exact (List.not_mem_nil fresh).elim
    · rw [one] at fresh
      rcases List.mem_singleton.mp fresh with rfl
      exact (boundary_mem.mp atPort).2
  · have comes := List.mem_filter.mp copied
    have old := initial l comes.1
    change l.1 ∈ names q ++ scope rest at old
    have elsewhere : l.1 ∉ names q := by
      intro seen
      have tag : touches q l = true := List.contains_iff_mem.mpr seen
      have flag := comes.2
      simp [tag] at flag
    exact (List.mem_append.mp old).resolve_left elsewhere

private theorem advance_scope (k : Nat) (q : Query) (rest : List Query) (s : Status)
    (start : Scoped (q::rest) s) :
    Scoped rest (advance k s (q,scope rest)) := by
  intro msg found live
  rcases s with _ | ⟨bit,ps⟩
  · cases found
  · cases bit
    · cases found
      contradiction
    · exact dispatch_scope (start _ rfl rfl) found

theorem run_scope (k : Nat) (qs : List Query) (s : Status) (initial : Scoped qs s) :
    Scoped [] (run k s qs) := by
  induction qs generalizing s with
  | nil => exact initial
  | cons q rest ih =>
    exact ih _ (advance_scope k q rest s initial)

theorem run_empty_output {k : Nat} {qs : List Query} {res : Message}
    (found : run k (some (true,[])) qs = some res) (live : res.1 = true) :
    res.2 = [] := by
  have initial : Scoped qs (some (true,[])) := by
    intro msg eq _ l hl
    cases eq
    exact (List.not_mem_nil hl).elim
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro l listed
  exact List.not_mem_nil (run_scope k qs _ initial res found live l listed)

theorem decide_exact {k : Nat} {qs : List Query} {b : Bool}
    (found : decide k qs = some b) : b = true ↔ Satisfiable (Partition.pack qs) := by
  obtain ⟨res,got,same⟩ := Option.map_eq_some_iff.mp found
  rw [← same]
  have carry := final_incoming got
  constructor
  · intro live
    have final : Feasible [] (some res) := by
      refine ⟨res,rfl,live,fun _ => false,by simp [Models],?_⟩
      rw [run_empty_output got live]
      simp [Pins]
    obtain ⟨_,_,_,a,all,_⟩ := carry.mpr final
    exact ⟨a,(Partition.pack_exact qs a).mpr all⟩
  · rintro ⟨a,model⟩
    have start : Feasible qs (some (true,[])) :=
      ⟨_,rfl,rfl,a,(Partition.pack_exact qs a).mp model,by simp [Pins]⟩
    obtain ⟨msg,eq,live,_⟩ := carry.mp start
    cases eq
    exact live

theorem program_indexed (qs : List Query) :
    program qs = (qs.zipIdx).map (fun p => (p.1,scope (qs.drop (p.2+1)))) := by
  induction qs with
  | nil => rfl
  | cons q rest ih =>
    rw [program,List.zipIdx_cons',List.map_cons,ih,List.map_map]
    congr 1

end CanonicalResidual.ImplicationSyndrome.SharedFrame.LeafMessages
