import ResidualNAEQuadraticSignedBalanceReducedReach
import ResidualClosedComponentSqueeze

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.Components

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Constraint (Balances HoldsBalances encVertices encBalances)
open Feedback (State Models)
open TwoTerminal (Names localRows mem_local)
open TwoTerminal.SignedIncidence.Components (atSeed catalogue_ready seed_hit seed_catalogued discover_mem)
open ClosedComponentSqueeze (components components_closed components_poly)
open PhaseJoin.Cofactor
open ProjectionWidth.RelativeBorder.Search (fuel)
set_option maxHeartbeats 2000000
set_option maxRecDepth 18000
attribute [local irreducible] ComputableInPolyTime

def prepare (rs : Balances) : Balances := ReducedReach.reduceEven ((rs.map cancel).dedup)

theorem prepare_exact (rs : Balances) (a : Nat→Bool) : HoldsBalances a (prepare rs)↔HoldsBalances a rs := by
  rw [prepare,ReducedReach.reduce_even_exact]
  simp only [HoldsBalances,List.mem_dedup,List.forall_mem_map,cancel_tally]

theorem component_covers (rs : Balances) (v : Nat) (vm : v∈CNF.distinctVars (rs : CNF Nat)) :
    ∃ b∈components rs,v∈b := by
  let q := ClosedComponentSqueeze.allNames rs
  have active : v∈Blocks.active q := by
    simp [q,ClosedComponentSqueeze.allNames,Blocks.active,vm]
  exact ⟨atSeed q v,discover_mem.mpr (seed_catalogued active),seed_hit active⟩

theorem component_overlap (rs : Balances) {b c : Names} (bm : b∈components rs)
    (cm : c∈components rs) {v : Nat} (vb : v∈b) (vc : v∈c) : b=c :=
  Blocks.overlap_equal (catalogue_ready (ClosedComponentSqueeze.allNames rs)) (discover_mem.mp bm) (discover_mem.mp cm) vb vc

theorem tally_agree (a b : Nat→Bool) (r : Vertices)
    (agree : ∀ l∈r,a l.1=b l.1) : tally a r=tally b r := by
  induction r with
  | nil => rfl
  | cons l ls ih =>
    rw [tally_cons,tally_cons,ih (fun q qm=>agree q (List.mem_cons_of_mem _ qm))]
    unfold sign
    have h := agree l List.mem_cons_self
    simp [Literal.eval,h]

theorem components_exact (rs : Balances) :
    (∃ a : Nat→Bool,HoldsBalances a rs)↔
      ∀ b∈components rs,∃ a : Nat→Bool,HoldsBalances a (localRows rs b) := by
  constructor
  · rintro ⟨a,fit⟩ b _
    exact ⟨a,fun r rm=>fit r (mem_local.mp rm).1⟩
  · intro localModels
    classical
    let choose : Names→Nat→Bool := fun b=>if hb : b∈components rs then Classical.choose (localModels b hb) else fun _=>false
    let owner (v : Nat) := (components rs).find? (fun b=>b.contains v)
    let out (v : Nat) := (owner v).elim false (fun b=>choose b v)
    have choose_fit (b : Names) (bm : b∈components rs) :
        HoldsBalances (choose b) (localRows rs b) := by
      simpa [choose,bm] using Classical.choose_spec (localModels b bm)
    have owner_eq (v : Nat) (b : Names) (bm : b∈components rs) (vb : v∈b) :
        owner v=some b := by
      cases h : owner v with
      | none =>
        have no := List.find?_eq_none.mp h b bm
        have yes := List.contains_iff_mem.mpr vb
        rw [yes] at no
        contradiction
      | some c =>
        have cm : c∈components rs := List.mem_of_find?_eq_some h
        have vc : v∈c := List.contains_iff_mem.mp (List.find?_some (p:=fun (b : Names)=>b.contains v) h)
        rw [component_overlap rs cm bm vc vb]
    refine ⟨out,?_⟩
    intro r rm
    cases r with
    | nil => simp [tally]
    | cons l ls =>
      let r : Vertices := l::ls
      have live : l.1∈CNF.distinctVars (rs : CNF Nat) :=
        CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,rm,l.2,List.mem_cons_self⟩)
      obtain ⟨b,bm,lb⟩ := component_covers rs l.1 live
      have rb : r∈localRows rs b := mem_local.mpr ⟨rm,l,List.mem_cons_self,lb⟩
      have agrees (q : Vertex) (qm : q∈r) : out q.1=choose b q.1 := by
        have qb := components_closed bm rb qm
        simp [out,owner_eq q.1 b bm qb]
      rw [tally_agree out (choose b) r agrees]
      exact choose_fit b bm r rb

def pieces (rs : Balances) : List Balances :=
  (components rs).map (localRows rs)

def answers (k : Nat) (rs : Balances) : List (Option Bool) :=
  (pieces rs).map (fun p=>ReducedReach.solve k ([],p))

def collect (xs : List (Option Bool)) : Option Bool :=
  if xs.contains (some false) then some false
  else if xs.all (fun x=>x==some true) then some true else none

def decidePieces (k : Nat) (rs : Balances) : Option Bool := collect (answers k rs)

theorem piece_exact (k : Nat) (p : Balances) (b : Bool)
    (hit : ReducedReach.solve k ([],p)=some b) :
    b=true↔∃ a : Nat→Bool,HoldsBalances a p :=
  (ReducedReach.solve_exact k ([],p) b hit).trans (exists_congr (ReducedReach.empty_pins p))

theorem decide_pieces_exact (k : Nat) (rs : Balances) (b : Bool)
    (hit : decidePieces k rs=some b) :
    b=true↔∃ a : Nat→Bool,HoldsBalances a rs := by
  by_cases bad : (some false : Option Bool)∈answers k rs
  · have bf : b=false := by simpa [decidePieces,collect,bad] using hit.symm
    subst b
    simp only [Bool.false_eq_true,false_iff]
    rintro ⟨a,fit⟩
    obtain ⟨p,pm,hp⟩ := List.mem_map.mp bad
    obtain ⟨s,sm,rfl⟩ := List.mem_map.mp pm
    exact Bool.false_ne_true ((piece_exact k _ false hp).mpr ⟨a,fun r rm=>fit r (mem_local.mp rm).1⟩)
  · by_cases good : (answers k rs).all (fun x=>x==some true)=true
    · have bt : b=true := by simpa [decidePieces,collect,bad,good] using hit.symm
      subst b
      refine ⟨fun _=> (components_exact rs).mpr ?_,fun _=>rfl⟩
      intro s sm
      have hm : ReducedReach.solve k ([],localRows rs s)∈answers k rs :=
        List.mem_map_of_mem (List.mem_map_of_mem sm)
      have yes := beq_iff_eq.mp (List.all_eq_true.mp good _ hm)
      exact (piece_exact k _ true yes).mp rfl
    · simp [decidePieces,collect,bad,good] at hit

theorem decide_pieces_covered (k : Nat) (rs : Balances)
    (total : ∀ p∈pieces rs,∃ b,ReducedReach.solve k ([],p)=some b) :
    ∃ b,decidePieces k rs=some b := by
  by_cases bad : (some false : Option Bool)∈answers k rs
  · exact ⟨false,by simp [decidePieces,collect,bad]⟩
  · have good : (answers k rs).all (fun x=>x==some true)=true := by
      apply List.all_eq_true.mpr
      intro x xm
      obtain ⟨p,pm,rfl⟩ := List.mem_map.mp xm
      obtain ⟨b,h⟩ := total p pm
      cases b with
      | false => exact (bad (h ▸ xm)).elim
      | true => simp [h]
    exact ⟨true,by simp [decidePieces,collect,bad,good]⟩

def solve (k : Nat) (s : State) : Option Bool := decidePieces k (prepare (Gram.rows s))

theorem solve_exact (k : Nat) (s : State) (b : Bool) (hit : solve k s=some b) :
    b=true↔∃ a,Models s a :=
  (decide_pieces_exact k _ b hit).trans (exists_congr (fun a=>
    (prepare_exact (Gram.rows s) a).trans (Gram.models_rows s a)))

theorem solve_small_components (k : Nat) (s : State)
    (fits : ∀ p∈pieces (prepare (Gram.rows s)),(ReducedReach.reduceEven (Gram.rows ([],p))).length≤2) :
    ∃ b,solve k s=some b :=
  decide_pieces_covered k _ (fun p pm=>ReducedReach.solve_covered k ([],p) (fits p pm))

theorem rank_piece_covered (k : Nat) (p : Balances) (even : RankTwo.allEven p=true)
    (rank : RankTwo.rankAtMostTwo p) : ∃ b,ReducedReach.solve k ([],p)=some b := by
  have ev : ReducedReach.evenRows p=p := by
    apply List.filter_eq_self.mpr
    exact List.all_eq_true.mp even
  have od : ReducedReach.oddRows p=[] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro r rm
    obtain ⟨mem,no⟩ := List.mem_filter.mp rm
    have yes := List.all_eq_true.mp even r mem
    change (!ReducedReach.isEven r)=true at no
    change ReducedReach.isEven r=true at yes
    rw [yes] at no
    contradiction
  obtain ⟨out,hit⟩ := RankTwo.reduce_covered p even rank
  apply ReducedReach.solve_covered k ([],p)
  change (ReducedReach.reduceEven p).length≤2
  rw [ReducedReach.reduceEven,ev,hit,od]
  simpa using (RankTwo.reduce_shape p out hit).2

theorem solve_rank_components (k : Nat) (s : State)
    (fits : ∀ p∈pieces (prepare (Gram.rows s)),RankTwo.allEven p=true ∧ RankTwo.rankAtMostTwo p) :
    ∃ b,solve k s=some b :=
  decide_pieces_covered k _ (fun p pm=>rank_piece_covered k p (fits p pm).1 (fits p pm).2)
private abbrev N := encNat
private abbrev B := encBool
private abbrev R := encVertices
private abbrev RS := encBalances
private abbrev S := Feedback.encState
private abbrev Ns := encList N
private abbrev Z := encList Ns
private abbrev P := encList RS
private abbrev O := encOption B
private abbrev Os := encList O

theorem prepare_poly : ComputableInPolyTime prepare RS RS :=
  ReducedReach.reduce_even_poly.comp ((AutarkyProfile.dedup_poly R).comp (map cancel_poly))

theorem pieces_poly : ComputableInPolyTime pieces RS P :=
  mapWithInput (f:=fun (rs : Balances) ns=>localRows rs ns) components_poly TwoTerminal.localRows_poly

theorem answers_poly (k : Nat) : ComputableInPolyTime (answers k) RS Os :=
  (map ((ReducedReach.solve_poly k).comp ((const (encOut:=encPins) []).prod id'))).comp pieces_poly

theorem collect_poly : ComputableInPolyTime collect Os O := by
  let bad := contains (id' (encIn:=Os)) (const (encOut:=O) (some false))
  let good := allWithInput (test:=fun (_ : List (Option Bool)) v=>v==some true)
    id' (beq (snd Os O) (const (some true)))
  exact bad.ite (const (some false)) (good.ite (const (some true)) (const none))

theorem solve_poly (k : Nat) : ComputableInPolyTime (solve k) S O :=
  collect_poly.comp ((answers_poly k).comp (prepare_poly.comp Gram.rows_poly))

#print axioms prepare_exact
#print axioms components_exact
#print axioms decide_pieces_exact
#print axioms solve_exact
#print axioms solve_small_components
#print axioms solve_rank_components
#print axioms solve_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.Components
