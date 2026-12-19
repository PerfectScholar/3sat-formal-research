import ResidualColourBalancedPortStack

namespace CanonicalResidual.ColourApexFold.BalancedPort

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open TwoPortProjection (rewrite)
open TwoPortProjection.Discovery (Region)

def GraphBound (source g : Graph) : Prop :=
  Admissible source g ∧ g.2.Sublist (PairQuotient.pool g.1)

def FrameBound (source : Graph) (f : Frame) : Prop :=
  GraphBound source f.1.1 ∧ Valid f.1.1 f.1.2

def StackBound (source : Graph) (xs : List Frame) : Prop := ∀ f ∈ xs, FrameBound source f

def StateBound (source : Graph) (s : State) : Prop :=
  s.1.elim (GraphBound source) (fun _ => True) ∧ StackBound source s.2

theorem root_graph_bound (g : Graph) : GraphBound g (root g) :=
  ⟨⟨(prepare_admissible g).1,PairQuotient.normalize_scoped _, (prepare_admissible g).2.2⟩,
    PairQuotient.normalize_edges _⟩

theorem phase_graph_bound {source g : Graph} {cut : Region} (scope : GraphBound source g)
    (valid : Valid g cut) (same : Bool) : GraphBound source (regionGraph g cut same) :=
  ⟨region_admissible scope.1 valid same,PairQuotient.normalize_edges _⟩

theorem remainder_graph_bound {source g next : Graph} {cut : Region} {same diff : Bool}
    (scope : GraphBound source g) (hit : rewrite g cut.1 cut.2 same diff = some next) :
    GraphBound source next := by
  refine ⟨remainder_admissible scope.1 hit,?_⟩
  cases same <;> cases diff <;> simp [rewrite] at hit
  all_goals subst next; exact PairQuotient.normalize_edges _

private theorem add_frame {source g} {cut : Region} {seen : Verdict} {xs : List Frame}
    (store : StackBound source xs) (safe : GraphBound source g) (valid : Valid g cut) :
    StackBound source (((g,cut),seen)::xs) := by
  intro f used
  rcases List.mem_cons.mp used with rfl | tail
  · exact ⟨safe,valid⟩
  · exact store f tail

theorem tick_state_bound (base : Oracle) {source : Graph} {s : State}
    (safe : StateBound source s) : StateBound source (tick base s) := by
  obtain ⟨command,stack⟩ := s
  obtain ⟨here,store⟩ := safe
  cases command with
  | inl g =>
    change GraphBound source g at here
    cases cut : locate g with
    | none => simpa [tick,cut,StateBound,reply] using store
    | some chosen =>
      have valid := locate_valid cut
      have held := phase_graph_bound here valid true
      have saved : StackBound source (((g,chosen),none)::stack) := add_frame store here valid
      simpa [tick,cut,StateBound,ask] using And.intro held saved
  | inr result =>
    cases stack with
    | nil => exact ⟨here,store⟩
    | cons f rest =>
      obtain ⟨⟨g,cut⟩,seen⟩ := f
      have current := store _ List.mem_cons_self
      have tail : StackBound source rest := fun f h => store f (List.mem_cons_of_mem _ h)
      cases result with
      | none => simpa [tick,StateBound,reply] using tail
      | some vote =>
        cases seen with
        | none =>
          have child := phase_graph_bound current.1 current.2 false
          have saved : StackBound source (((g,cut),some vote)::rest) := add_frame tail current.1 current.2
          simpa [tick,StateBound,ask] using And.intro child saved
        | some a =>
          cases h : rewrite g cut.1 cut.2 a vote with
          | none => simpa [tick,h,StateBound,reply] using tail
          | some next =>
            have child := remainder_graph_bound current.1 h
            simpa [tick,h,StateBound,ask] using And.intro child tail

theorem tick_height (base : Oracle) (s : State) : (tick base s).2.length ≤ s.2.length+1 := by
  obtain ⟨job,stack⟩ := s
  cases job with
  | inl g => cases found : locate g <;> simp [tick,found,reply,ask]
  | inr r =>
    cases stack with
    | nil => simp [tick]
    | cons f rest =>
      obtain ⟨⟨g,cut⟩,stage⟩ := f
      cases r with
      | none => simp [tick,reply]; omega
      | some b =>
        cases stage with
        | none => simp [tick,ask]
        | some a => cases h : rewrite g cut.1 cut.2 a b <;> simp [tick,h,reply,ask] <;> omega

theorem iterate_state_bound (base : Oracle) (source : Graph) (i : Nat) :
    let state := (tick base)^[i] (ask (root source) [])
    StateBound source state ∧ state.2.length ≤ i := by
  induction i with
  | zero =>
    exact ⟨⟨root_graph_bound source,fun _ h => (List.not_mem_nil h).elim⟩,by rfl⟩
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨tick_state_bound _ ih.1,(tick_height _ _).trans (Nat.add_le_add_right ih.2 _)⟩

private theorem list_bits {α : Type} (enc : α ↪ List Bool) (xs : List α) (cap : Nat)
    (fits : ∀ x ∈ xs,(enc x).length ≤ cap) :
    (encList enc xs).length ≤ xs.length*(2*cap+1) := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    have first := fits x List.mem_cons_self
    have tail := ih (fun y used => fits y (List.mem_cons_of_mem _ used))
    simp only [encList_cons,List.length_append,length_frame,List.length_cons,Nat.succ_mul] at *
    omega

def nameBits (n : Nat) : Nat := n*(2*n+1)
def pairBits (n : Nat) : Nat := 3*n+1
def graphBits (n : Nat) : Nat := 2*nameBits n + (n*n)*(2*pairBits n+1) + 1
def regionBits (n : Nat) : Nat := 2*pairBits n+nameBits n+1
def frameBits (n : Nat) : Nat := 2*(2*graphBits n+regionBits n+1)+3
def stateBits (n i : Nat) : Nat := 2*(graphBits n+3)+i*(2*frameBits n+1)+1

private theorem names_le {source : Graph} {xs : List Nat} (unique : xs.Nodup) (sub : xs ⊆ source.1) :
    (EncNames xs).length ≤ nameBits (EncNames source.1).length := by
  let n := (EncNames source.1).length
  have count : xs.length ≤ n :=
    (unique.length_le_of_subset sub).trans (length_le_length_encList _ _)
  have localBit (x : Nat) (h : x ∈ xs) : (EncName x).length ≤ n :=
    length_le_encList_of_mem _ (sub h)
  exact (list_bits _ xs n localBit).trans (Nat.mul_le_mul_right _ count)

private theorem ports_le {source : Graph} {e : Edge} (first : e.1 ∈ source.1) (last : e.2 ∈ source.1) :
    (EncPorts e).length ≤ pairBits (EncNames source.1).length := by
  have a : (EncName e.1).length ≤ (EncNames source.1).length := length_le_encList_of_mem EncName first
  have b : (EncName e.2).length ≤ (EncNames source.1).length := length_le_encList_of_mem EncName last
  change (encPair EncName EncName e).length ≤ _
  simp only [length_encPair,pairBits] at *
  omega

theorem graph_bits_le {source g : Graph} (safe : GraphBound source g) :
    (EncGraph g).length ≤ graphBits (EncNames source.1).length := by
  let n := (EncNames source.1).length
  have names : (EncNames g.1).length ≤ nameBits n := names_le safe.1.1 safe.1.2.2
  have count : g.1.length ≤ n :=
    (safe.1.1.length_le_of_subset safe.1.2.2).trans (length_le_length_encList _ _)
  have edges : g.2.length ≤ n*n :=
    (safe.2.length_le.trans (PairQuotient.pool_count _)).trans (Nat.mul_le_mul count count)
  have edgeLength (e : Edge) (used : e ∈ g.2) : (EncPorts e).length ≤ pairBits n := by
    obtain ⟨first,last⟩ := safe.1.2.1 e used
    exact ports_le (safe.1.2.2 first) (safe.1.2.2 last)
  have bits := (list_bits EncPorts g.2 (pairBits n) edgeLength).trans (Nat.mul_le_mul_right _ edges)
  change (encPair EncNames (encList EncPorts) g).length ≤ graphBits n
  simp only [length_encPair,graphBits]
  omega

private theorem region_bits_le {source g : Graph} {r : Region} (bound : GraphBound source g)
    (valid : Valid g r) : (EncRegion r).length ≤ regionBits (EncNames source.1).length := by
  have names := names_le valid.2.1 (fun _ h => bound.1.2.2 (valid.1.contained h))
  have pins := ports_le (bound.1.2.2 valid.1.primary) (bound.1.2.2 valid.1.secondary)
  change (encPair EncPorts EncNames r).length ≤ _
  rw [length_encPair,regionBits]
  omega

private theorem verdict_bits_le (v : Verdict) : (EncVerdict v).length ≤ 2 := by
  rcases v with _ | (_ | _) <;> decide

private theorem frame_bits_le {source : Graph} {f : Frame} (safe : FrameBound source f) :
    (EncFrame f).length ≤ frameBits (EncNames source.1).length := by
  have graph := graph_bits_le safe.1
  have localCut := region_bits_le safe.1 safe.2
  have flag := verdict_bits_le f.2
  have body : ((encPair EncGraph EncRegion) f.1).length ≤
      2*graphBits (EncNames source.1).length+regionBits (EncNames source.1).length+1 := by
    rw [length_encPair]
    omega
  change (encPair (encPair EncGraph EncRegion) EncVerdict f).length ≤ _
  rw [length_encPair,frameBits]
  omega

theorem state_bits_le {source : Graph} {s : State} {i : Nat} (bounds : StateBound source s)
    (height : s.2.length ≤ i) :
    (EncState s).length ≤ stateBits (EncNames source.1).length i := by
  let n := (EncNames source.1).length
  have each (f : Frame) (use : f ∈ s.2) : (EncFrame f).length ≤ frameBits n :=
    frame_bits_le (bounds.2 f use)
  have stack : (EncStack s.2).length ≤ i*(2*frameBits n+1) :=
    (list_bits EncFrame s.2 (frameBits n) each).trans (Nat.mul_le_mul_right _ height)
  have head : (EncCommand s.1).length ≤ graphBits n+3 := by
    cases cmd : s.1 with
    | inl g =>
      have safe : GraphBound source g := by simpa only [StateBound,cmd,Sum.elim_inl] using bounds.1
      have bits : (EncGraph g).length ≤ graphBits n := graph_bits_le safe
      change (encSum EncGraph EncVerdict (.inl g)).length ≤ _
      rw [encSum_inl,List.length_cons]
      omega
    | inr r =>
      have bits := verdict_bits_le r
      change (encSum EncGraph EncVerdict (.inr r)).length ≤ _
      rw [encSum_inr,List.length_cons]
      omega
  change (encPair EncCommand EncStack s).length ≤ stateBits n i
  rw [length_encPair,stateBits]
  omega


end CanonicalResidual.ColourApexFold.BalancedPort
