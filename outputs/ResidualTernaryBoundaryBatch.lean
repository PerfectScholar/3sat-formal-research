import ResidualTernaryBoundaryPanel

/-! Eliminate a bounded batch of whole controls without widening the surviving binary frame. -/
namespace CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Boundary.Batch

open Cslib.Logic.PL Cslib.Complexity
open SemanticJointPivot (Binary)
open Panel (Form)

def extend (b : Block) (ps : List Form) : List Form := ps.flatMap fun f => [f ++ b.1,f ++ b.2]

def panels : Nat → Form → List Block → List Form
  | 0, f, _ => [f]
  | _+1, f, [] => [f]
  | k+1, f, b::bs => extend b (panels k f bs)

private theorem extend_exact (b : Block) (ps : List Form) (a : Assignment) :
    (∃ g ∈ extend b ps, g.eval a = true) ↔ (∃ f ∈ ps, f.eval a = true) ∧ Model b a := by
  constructor
  · rintro ⟨g,hg,good⟩
    obtain ⟨f,hf,side⟩ := List.mem_flatMap.mp hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at side
    rcases side with rfl | rfl <;> rw [CNF.eval_append,Bool.and_eq_true] at good
    · exact ⟨⟨f,hf,good.1⟩,Or.inl good.2⟩
    · exact ⟨⟨f,hf,good.1⟩,Or.inr good.2⟩
  · rintro ⟨⟨f,hf,faithful⟩,low | high⟩
    · exact ⟨f ++ b.1,List.mem_flatMap.mpr ⟨f,hf,by simp⟩,by simp [CNF.eval_append,faithful,low]⟩
    · exact ⟨f ++ b.2,List.mem_flatMap.mpr ⟨f,hf,by simp⟩,by simp [CNF.eval_append,faithful,high]⟩

theorem panels_exact (k : Nat) (f : Form) (bs : List Block) (fits : bs.length ≤ k) (a : Assignment) :
    (∃ p ∈ panels k f bs, p.eval a = true) ↔ f.eval a = true ∧ ∀ b ∈ bs, Model b a := by
  induction k generalizing bs with
  | zero =>
    have empty : bs = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero fits)
    simp [panels,empty]
  | succ k ih =>
    cases bs with
    | nil => simp [panels]
    | cons b bs =>
      have prior : bs.length ≤ k := by simpa using fits
      rw [panels,extend_exact,ih _ prior]
      simp only [List.forall_mem_cons]
      tauto

theorem panels_binary (k : Nat) {f : Form} {bs : List Block} (base : Binary f)
    (widths : ∀ b ∈ bs, Binary b.1 ∧ Binary b.2) : ∀ g ∈ panels k f bs, Binary g := by
  induction k generalizing bs with
  | zero => intro g hg; simpa [panels] using (List.mem_singleton.mp hg) ▸ base
  | succ k ih =>
    cases bs with
    | nil => intro g hg; simpa [panels] using (List.mem_singleton.mp hg) ▸ base
    | cons b bs =>
      intro g hg r hr
      obtain ⟨h,hh,side⟩ := List.mem_flatMap.mp hg
      have old := ih (fun c hc => widths c (List.mem_cons_of_mem _ hc)) h hh
      have wb := widths b List.mem_cons_self
      simp only [List.mem_cons,List.not_mem_nil,or_false] at side
      rcases side with rfl | rfl
      · exact (List.mem_append.mp hr).elim (old r) (wb.1 r)
      · exact (List.mem_append.mp hr).elim (old r) (wb.2 r)

theorem panels_count (k : Nat) (f : Form) (bs : List Block) : (panels k f bs).length ≤ 2^k := by
  induction k generalizing bs with
  | zero => simp [panels]
  | succ k ih =>
    cases bs with
    | nil =>
      simp only [panels,List.length_singleton]
      exact Nat.succ_le_iff.mpr (by positivity)
    | cons b bs =>
      have count (ps : List Form) : (extend b ps).length = 2*ps.length := by
        induction ps with
        | nil => rfl
        | cons p ps ip =>
          simp only [extend,List.flatMap_cons,List.length_append,List.length_cons,List.length_nil] at ip ⊢
          omega
      rw [panels,count,pow_succ,Nat.mul_comm 2]
      exact Nat.mul_le_mul_right 2 (ih bs)

abbrev Layout := (Form × Names) × State

def layout (s : State) (take : List Block) : Layout :=
  let rest := s.2.filter fun b => !(take.contains b)
  let live := bankNames rest
  let fs := split s.1 live
  ((fs.1,(fs.1.distinctVars ++ bankNames take).dedup.filter live.contains),(fs.2,rest))

theorem layout_shared (s : State) (take : List Block) {v : Nat} :
    v ∈ (layout s take).1.2 ↔ (v ∈ (layout s take).1.1.vars ∨ v ∈ bankNames take) ∧
      v ∈ bankNames (layout s take).2.2 := by
  simp only [layout,List.mem_filter,List.mem_dedup,List.mem_append,List.contains_iff_mem,CNF.mem_distinctVars]

theorem layout_bank (s : State) (take : List Block) : (layout s take).2.2.Sublist s.2 := List.filter_sublist

theorem layout_vars {s : State} {take : List Block} {v : Nat} (hv : v ∈ (layout s take).1.2) :
    v ∈ bankNames s.2 := ((layout_bank s take).flatMap names).subset ((layout_shared s take).mp hv).2

def cutQuery (k : Nat) (c : Layout) (take : List Block) : Panel.Query := (panels k c.1.1 take,c.1.2)

theorem cut_binary (k : Nat) {s : State} {take : List Block} (valid : CheckedInput s) (sub : take ⊆ s.2) :
    ∀ p ∈ (cutQuery k (layout s take) take).1, Binary p :=
  panels_binary k (fun r hr => valid.1 r (List.mem_filter.mp hr).1) fun b hb => valid.2 b (sub hb)

def commit (c : Layout) (g : Form) : State := Wide.normalize (c.2.1 ++ g,c.2.2)

theorem commit_scope {s : State} {take : List Block} {g : Form} (scope : g.vars ⊆ (layout s take).1.2) :
    stateNames (commit (layout s take) g) ⊆ bankNames (layout s take).2.2 := by
  intro v hv
  rcases List.mem_append.mp hv with fromFrame | fromBank
  · obtain ⟨r,hr,bit,hl⟩ := CNF.mem_vars.mp fromFrame
    have used : r ∈ (layout s take).2.1 ++ g := List.mem_dedup.mp hr
    rcases List.mem_append.mp used with old | new
    · exact kept_names s.1 _ (CNF.mem_vars.mpr ⟨r,old,bit,hl⟩)
    · exact (layout_shared s take).mp (scope (CNF.mem_vars.mpr ⟨r,new,bit,hl⟩)) |>.2
  · exact fromBank

theorem commit_checked {s : State} {take : List Block} {g : Form} (valid : CheckedInput s)
    (short : Binary g) : CheckedInput (commit (layout s take) g) := by
  apply Wide.normalize_checked
  constructor
  · intro r hr
    rcases List.mem_append.mp hr with old | new
    · exact valid.1 r (List.mem_filter.mp old).1
    · exact short r new
  · exact fun b hb => valid.2 b ((layout_bank s take).subset hb)

theorem commit_readback {k : Nat} {s : State} {take : List Block} (valid : CheckedInput s)
    (sub : take ⊆ s.2) (fits : take.length ≤ k) {g : Form}
    (checked : Panel.inspect (2^k) (cutQuery k (layout s take) take) = some g) (a : Assignment) :
    Holds (commit (layout s take) g) a ↔
      ∃ t : Assignment, Holds s t ∧ ∀ v ∈ stateNames (commit (layout s take) g), t v = a v := by
  let c := layout s take
  let rest := c.2.2
  let live := bankNames rest
  let inside := c.1.1
  let outside := c.2.1
  have msg := Panel.inspect_exact (cut_binary k valid sub) checked a
  have scope : g.vars ⊆ c.1.2 := by
    intro v used
    obtain ⟨r,hr,bit,hl⟩ := CNF.mem_vars.mp used
    rw [(Panel.inspect_some checked).2.1] at hr
    exact (Panel.message_spec hr).2 (v,bit) hl
  have agree : stateNames (commit c g) ⊆ live := commit_scope scope
  have iff' (t : Assignment) : (∃ p ∈ (cutQuery k c take).1, p.eval t = true) ↔
      inside.eval t = true ∧ ∀ b ∈ take, Model b t := panels_exact k inside take fits t
  rw [commit,Wide.normalize_holds]
  change ((outside ++ g).eval a = true ∧ ∀ b ∈ rest, Model b a) ↔ _
  simp only [CNF.eval_append,Bool.and_eq_true]
  constructor
  · rintro ⟨⟨outsideModel,projected⟩,remain⟩
    obtain ⟨t,known,pins⟩ := msg.mp projected
    obtain ⟨inmodel,blocks⟩ := (iff' t).mp known
    let glue (v : Nat) := if v ∈ live then a v else t v
    have ext (v) (hv : v ∈ live) : glue v = a v := ite_eq_left hv
    have localSame (v) (hv : v ∈ inside.vars ∨ v ∈ bankNames take) : glue v = t v := by
      by_cases persist : v ∈ live
      · exact (ext v persist).trans (pins v ((layout_shared s take).mpr ⟨hv,persist⟩)).symm
      · exact ite_eq_right persist
    have in' := (CNF.eval_congr (fun v hv => localSame v (.inl hv))).trans inmodel
    have out' := (CNF.eval_congr (fun v hv => ext v (kept_names s.1 _ hv))).trans outsideModel
    refine ⟨glue,⟨(split_eval s.1 live glue).mpr ⟨in',out'⟩,?_⟩,fun v hv => ext v (agree hv)⟩
    intro b hb
    by_cases chosen : b ∈ take
    · exact (block_agrees chosen (fun v hv => localSame v (.inr hv))).mpr (blocks b chosen)
    · have survives : b ∈ rest := List.mem_filter.mpr ⟨hb,by simpa using chosen⟩
      exact (block_agrees survives ext).mpr (remain b survives)
  · rintro ⟨t,⟨base,all⟩,pins⟩
    have ext (v) (hv : v ∈ live) : t v = a v := pins v (List.mem_append_right _ hv)
    obtain ⟨known,outer⟩ := (split_eval s.1 live t).mp base
    refine ⟨⟨(CNF.eval_congr (fun v hv => ext v (kept_names s.1 _ hv))) ▸ outer,
      msg.mpr ⟨t,(iff' t).mpr ⟨known,fun b hb => all b (sub hb)⟩,
        fun v hv => ext v ((layout_shared s take).mp hv).2⟩⟩,?_⟩
    exact fun b hb => (block_agrees hb ext).mp (all b ((layout_bank s take).subset hb))

def choices : Nat → List Block → List (List Block)
  | 0, _ => [[]]
  | k+1, bank => [] :: bank.flatMap fun b => (choices k bank).map (b::·)

theorem choices_spec (k : Nat) (bank take : List Block) :
    take ∈ choices k bank ↔ take.length ≤ k ∧ take ⊆ bank := by
  induction k generalizing take with
  | zero =>
    cases take <;> simp [choices]
  | succ k ih =>
    cases take with
    | nil => simp [choices]
    | cons b bs =>
      simp only [choices,List.mem_cons,List.cons_ne_nil,false_or,List.mem_flatMap,List.mem_map]
      constructor
      · rintro ⟨c,hc,source,holds,eq⟩
        obtain ⟨sameHead,sameTail⟩ := List.cons.inj eq
        subst c
        subst source
        obtain ⟨short,sub⟩ := (ih bs).mp holds
        exact ⟨by simpa using short,fun _ hx => (List.mem_cons.mp hx).elim (fun eq' => eq'.symm ▸ hc) (fun h => sub h)⟩
      · rintro ⟨short,sub⟩
        exact ⟨b,sub List.mem_cons_self,bs,(ih bs).mpr ⟨by simpa using short,
          fun a ha => sub (List.mem_cons_of_mem _ ha)⟩,rfl⟩

theorem choices_count (k : Nat) (bank : List Block) :
    (choices (k+1) bank).length = 1 + bank.length * (choices k bank).length := by
  have equation (bs : List Block) :
      (bs.flatMap fun b => (choices k bank).map (b::·)).length = bs.length * (choices k bank).length := by
    induction bs with
    | nil => simp
    | cons b bs ih => simp [List.flatMap_cons,ih,Nat.succ_mul,Nat.add_comm]
  simp [choices,equation,Nat.add_comm]

def offer (k : Nat) (s : State) (take : List Block) : Option State :=
  if take.isEmpty || decide (k < take.length) then none
  else
    let c := layout s take
    (Panel.inspect (2^k) (cutQuery k c take)).map (commit c)

def pick (k : Nat) (s : State) : Option State := (choices k s.2).findSome? (offer k s)

def step (k : Nat) (s : State) : State := (pick k s).getD s

def close (k : Nat) (s : State) : State := (step k)^[s.2.length] (Wide.normalize s)

theorem offer_spec {k : Nat} {s t : State} {take : List Block} (ok : offer k s take = some t) :
    take ≠ [] ∧ take.length ≤ k ∧ ∃ g : Form,
      Panel.inspect (2^k) (cutQuery k (layout s take) take) = some g ∧ t = commit (layout s take) g := by
  by_cases nonempty : take = []
  · simp [offer,nonempty] at ok
  · by_cases short : take.length ≤ k
    · have good : take.isEmpty = false := List.isEmpty_eq_false_iff.mpr nonempty
      have no : ¬ k < take.length := Nat.not_lt.mpr short
      cases out : Panel.inspect (2^k) (cutQuery k (layout s take) take) with
      | none => simp [offer,good,no,out] at ok
      | some g => exact ⟨nonempty,short,g,rfl,by simpa [offer,good,no,out] using ok.symm⟩
    · simp [offer,Nat.lt_of_not_ge short] at ok

theorem step_cases (k : Nat) (s : State) : (pick k s = none ∧ step k s = s) ∨
    ∃ take : List Block, take ≠ [] ∧ take.length ≤ k ∧ take ⊆ s.2 ∧ ∃ g : Form,
      Panel.inspect (2^k) (cutQuery k (layout s take) take) = some g ∧ step k s = commit (layout s take) g := by
  cases h : pick k s with
  | none => exact .inl ⟨rfl,by simp [step,h]⟩
  | some t =>
    obtain ⟨take,ht,ok⟩ := List.exists_of_findSome?_eq_some h
    obtain ⟨ne,short,g,cert,eq⟩ := offer_spec ok
    exact .inr ⟨take,ne,short,((choices_spec k s.2 take).mp ht).2,g,cert,by simpa [step,h] using eq⟩

end CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Boundary.Batch
