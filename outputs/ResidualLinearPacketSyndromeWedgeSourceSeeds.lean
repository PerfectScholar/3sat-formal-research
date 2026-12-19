import ResidualLinearPacketSyndromeWedgeJointClosureNative
import ResidualFanoPairIndexRun

/-! Recover the Fano-port and quartet consequences in the actual compiler's
shifted coordinates, before any edge labels have been prescribed. -/
namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Syndrome.CutKernel.PartialCut.WedgeContraction.SourceSeeds

open Cslib.Logic.PL Cslib.Complexity
open PairBatch.SignSplit.Graph (MenuModel Hit menuModel_exact)
open CanonicalResidual.NonGrowingPivot.Overlap.PairModes
open CanonicalResidual.PhaseJoin.AffineRows (Eqn)
open NAE (edgesOf Coloring rootName)

set_option maxHeartbeats 2300000
set_option maxRecDepth 11500

abbrev wire := NAE.PairedPivot.fanoWire
abbrev intermediate := toPositiveOneInExactThreeSATThree

def host (p : CNF Nat) : CNF Nat := p.flatMap NAEEUThreeSAT.clause
def layout (p : CNF Nat) : CNF Nat := LinearPacket.Hardness.source wire p
def offset (p : CNF Nat) : Nat := (layout p).length

theorem input_ready (f : CNF Nat) : PositiveOneInExactThreeSAT.syntaxCheck (intermediate f) = true :=
  (PositiveOneInExactThreeSAT.syntaxCheck_iff _).mpr
    ⟨exactClauses_toPositiveOneInExactThreeSATThree f,positive_toPositiveOneInExactThreeSATThree f⟩

private def menuOf (n : Nat) (r : Clause Nat) : Menu :=
  let t := PacketBarrier.triple r
  (((n+t.1.1,n+t.2.1.1),true),((n+t.1.1,n+t.2.2.1),true))

theorem source_menu_present {h : CNF Nat} (shape : h.IsExactThreeDistinct)
    (linear : LinearPacket.SourceLinear h) (positive : OneSAT.positiveCheck h = true)
    {r : Clause Nat} (hr : r ∈ h) : menuOf h.length r ∈ read (compiled h) := by
  obtain ⟨indexed,hi,readRow⟩ : ∃ p ∈ h.zipIdx, p.1 = r := by
    exact List.mem_map.mp (by simpa using hr : r ∈ h.zipIdx.map Prod.fst)
  let e := PacketBarrier.attach h.length indexed
  have planted : e ∈ PacketBarrier.plant h := List.mem_map_of_mem hi
  let tests : List ParityLiteral := [Direct.test (e.1.2,e.2.1) true,Direct.test (e.1.2,e.2.2) true]
  have emitted : tests ∈ (PacketBarrier.plant h).flatMap Direct.projected :=
    List.mem_flatMap.mpr ⟨e,planted,List.mem_singleton_self tests⟩
  have picked : tests ∈ compiled h := (LinearPacket.direct_projected shape linear).mem_iff.mpr emitted
  have actual := List.mem_map_of_mem
    (f := fun row => (readTest (row.headD ([],false)),readTest (row.tail.headD ([],false)))) picked
  have signs := triple_positive (shape r hr).1 ((OneSAT.positiveCheck_iff _).mp positive _ hr)
  have menuEq : (readTest (tests.headD ([],false)),readTest (tests.tail.headD ([],false))) =
      menuOf h.length r := by
    simp [menuOf,tests,e,readTest,Direct.test,parity,lits,PacketBarrier.attach,PacketBarrier.visible,
      readRow,signs.1,signs.2.1,signs.2.2]
    rfl
  change (readTest (tests.headD ([],false)),readTest (tests.tail.headD ([],false))) ∈ read (compiled h) at actual
  rwa [menuEq] at actual

private theorem mixed_of_xor {e : Finset Nat} {p : Nat → Bool} {a b : Nat}
    (ha : a ∈ e) (hb : b ∈ e) (different : (p a ^^ p b) = true) : NAE.Mixed e p := by
  cases va : p a <;> cases vb : p b <;> simp only [va,vb] at different
  · contradiction
  · exact ⟨b,hb,a,ha,vb,va⟩
  · exact ⟨a,ha,b,hb,va,vb⟩
  · contradiction

theorem model_coloring {h : CNF Nat} (shape : h.IsExactThreeDistinct) (linear : LinearPacket.SourceLinear h)
    (positive : OneSAT.positiveCheck h = true) {a : Potential} (model : MenuModel (read (compiled h)) a) :
    Coloring (edgesOf (h.map (List.map Prod.fst))) (fun v => a (h.length+v)) := by
  intro e he
  obtain ⟨rs,hr,rfl⟩ := NAE.mem_edgesOf.mp he
  obtain ⟨r,used,rfl⟩ := List.mem_map.mp hr
  let t := PacketBarrier.triple r
  have slot (v : Nat) (hv : v ∈ [t.1.1,t.2.1.1,t.2.2.1]) : v ∈ (r.map Prod.fst).toFinset :=
    List.mem_toFinset.mpr ((LinearPacket.triple_names (shape r used).1 v).mp hv)
  have one := model (menuOf h.length r) (source_menu_present shape linear positive used)
  change (a (h.length+t.1.1) ^^ a (h.length+t.2.1.1)) = true ∨
    (a (h.length+t.1.1) ^^ a (h.length+t.2.2.1)) = true at one
  rcases one with first | second
  · exact mixed_of_xor (slot _ (by simp)) (slot _ (by simp)) first
  · exact mixed_of_xor (slot _ (by simp)) (slot _ (by simp)) second

private theorem host_shape {p : CNF Nat} (ok : PositiveOneInExactThreeSAT.syntaxCheck p = true) :
    ∀ r ∈ host p, r.length = 3 := by
  intro row hr
  obtain ⟨r,used,made⟩ := List.mem_flatMap.mp hr
  exact (NAEEUThreeSAT.exact_clause r
    (((PositiveOneInExactThreeSAT.syntaxCheck_iff p).mp ok).1 r used) row made).1

theorem model_wires {f : CNF Nat} {a : Potential} (model : MenuModel (menusFor f) a) :
    Coloring (edgesOf (NAE.wiredRows wire (host (intermediate f)))) (fun v => a (offset (intermediate f)+v)) := by
  let p := intermediate f
  have ok : PositiveOneInExactThreeSAT.syntaxCheck p = true := input_ready f
  let h := layout p
  have pos : OneSAT.positiveCheck h = true := by
    dsimp only [h,layout,LinearPacket.Hardness.source]
    rw [ite_eq_left ok]
    exact LinearPacket.Hardness.normalize_positive _
  have raw := model_coloring (LinearPacket.Hardness.source_shape wire p)
    (LinearPacket.Hardness.source_linear wire p) pos model
  change Coloring (edgesOf (h.map (List.map Prod.fst))) (fun v => a (offset p + v)) at raw
  have eq : edgesOf (h.map (List.map Prod.fst)) = edgesOf (NAE.wiredRows wire (host p)) := by
    dsimp only [h,layout,LinearPacket.Hardness.source]
    rw [ite_eq_left ok]
    exact LinearPacket.Hardness.normalize_edges (fun r hr => (NAE.wiredRows_shape wire _ hr).1)
  rwa [eq] at raw

def wirePins (shift : Nat) (w : NAE.Wire) : Board :=
  [((shift + NAE.placedName wire w 1,shift + NAE.placedName wire w 2),false),
   ((shift + NAE.placedName wire w 1,shift + NAE.placedName wire w 3),false)]

def portSeeds (p : CNF Nat) : Board :=
  (NAE.wires (host p)).flatMap (wirePins (offset p))

theorem portSeeds_sound {f : CNF Nat} {a : Potential} (model : MenuModel (menusFor f) a) :
    ∀ e ∈ portSeeds (intermediate f), edgeBit a e.1 = e.2 := by
  let p := intermediate f
  intro e he
  obtain ⟨w,hw,used⟩ := List.mem_flatMap.mp he
  let assigned := fun v => a (offset p + v)
  have col : Coloring (edgesOf (NAE.wireRows wire w)) assigned :=
    fun r hr => model_wires model r (NAE.member_wire_formula wire (host p) hw hr)
  have ports := NAE.FanoIndex.local_ports ((NAE.encodeRows_coloring _ _).mpr
    (show Coloring (edgesOf (NAE.FanoIndex.rowsAt (NAE.FanoIndex.wireSite w))) assigned by
      rwa [NAE.FanoIndex.wireSite_rows]))
  change assigned (NAE.placedName wire w 1) = assigned (NAE.placedName wire w 2) ∧
    assigned (NAE.placedName wire w 1) = assigned (NAE.placedName wire w 3) at ports
  simp only [wirePins,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl
  · change (assigned (NAE.placedName wire w 1) ^^ assigned (NAE.placedName wire w 2)) = false
    rw [ports.1,Bool.xor_self]
  · change (assigned (NAE.placedName wire w 1) ^^ assigned (NAE.placedName wire w 3)) = false
    rw [ports.2,Bool.xor_self]

def mixed3 (a b c : Bool) : Prop := (a || b || c) = true ∧ (!a || !b || !c) = true

theorem quartet_factor (a b c ref : Bool) :
    (mixed3 a b c ∧ mixed3 a b ref ∧ mixed3 a c ref ∧ mixed3 b c ref) ↔
      a + (b + (c + ref)) = (0 : Bool) ∧ mixed3 a b c := by
  unfold mixed3
  cases a <;> cases b <;> cases c <;> cases ref <;> decide

def addressAt (shift v : Nat) : Nat := shift + rootName v
def address (p : CNF Nat) (v : Nat) : Nat := addressAt (offset p) v

def quartetAt (shift : Nat) (c : Clause Nat) : Eqn :=
  ⟨[addressAt shift ((c.getD 0 (0,false)).1+1),
    addressAt shift ((c.getD 1 (0,false)).1+1),
    addressAt shift ((c.getD 2 (0,false)).1+1),addressAt shift 0],false⟩

def quartet (p : CNF Nat) : Clause Nat → Eqn := quartetAt (offset p)

def shadow (p : CNF Nat) : XORSAT.System := p.map (quartetAt (offset p))

private theorem four_rows_value {p : CNF Nat} {c : Clause Nat} (used : c ∈ p)
    (ok : PositiveOneInExactThreeSAT.syntaxCheck p = true) (a : Potential) :
    (NAEEUThreeSAT.clause c).evalNAE (fun v => a (address p v)) = true ↔
      (quartet p c).Holds a ∧
        mixed3 (a (address p ((c.getD 0 (0,false)).1+1)))
          (a (address p ((c.getD 1 (0,false)).1+1)))
          (a (address p ((c.getD 2 (0,false)).1+1))) := by
  obtain ⟨shape,pos⟩ := (PositiveOneInExactThreeSAT.syntaxCheck_iff p).mp ok
  obtain ⟨x,y,z,rfl⟩ := List.length_eq_three.mp (shape c used).1
  have sx := (OneSAT.positiveCheck_iff _).mp pos _ used x (by simp)
  have sy := (OneSAT.positiveCheck_iff _).mp pos _ used y (by simp)
  have sz := (OneSAT.positiveCheck_iff _).mp pos _ used z (by simp)
  have four := quartet_factor (a (address p (x.1+1))) (a (address p (y.1+1)))
    (a (address p (z.1+1))) (a (address p 0))
  simpa [NAEEUThreeSAT.clause,Clause.oneNAEEncoding,NAEEUThreeSAT.liftLiteral,CNF.evalNAE,
    CNF.eval,Clause.eval,Literal.eval,quartet,quartetAt,address,AffineEquation.Holds,mixed3,sx,sy,sz,
    Bool.zero_eq_false,Bool.add_eq_xor,Bool.xor_false,
    Bool.and_eq_true, Bool.or_assoc,and_assoc,and_left_comm,and_comm] using four

theorem host_factor {p : CNF Nat} (ok : PositiveOneInExactThreeSAT.syntaxCheck p = true) (a : Potential) :
    (host p).evalNAE (fun v => a (address p v)) = true ↔
      (shadow p).Holds a ∧ ∀ c ∈ p,
        mixed3 (a (address p ((c.getD 0 (0,false)).1+1)))
          (a (address p ((c.getD 1 (0,false)).1+1)))
          (a (address p ((c.getD 2 (0,false)).1+1))) := by
  have groups :
      (host p).evalNAE (fun v => a (address p v)) = true ↔
        ∀ c ∈ p, (NAEEUThreeSAT.clause c).evalNAE (fun v => a (address p v)) = true := by
    constructor
    · intro full c hc
      simp only [CNF.evalNAE,Bool.and_eq_true,CNF.eval_eq_true_iff] at full ⊢
      constructor <;> intro r hr
      · exact full.1 r (List.mem_flatMap.mpr ⟨c,hc,hr⟩)
      · exact full.2 r (List.mem_flatMap.mpr ⟨c,hc,hr⟩)
    · intro every
      simp only [CNF.evalNAE,Bool.and_eq_true,CNF.eval_eq_true_iff] at every ⊢
      constructor <;> intro r hr <;> obtain ⟨c,hc,hr⟩ := List.mem_flatMap.mp hr
      · exact (every c hc).1 r hr
      · exact (every c hc).2 r hr
  rw [groups]
  constructor
  · intro all
    refine ⟨?_,fun c hc => ((four_rows_value hc ok a).mp (all c hc)).2⟩
    intro e he
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp he
    exact ((four_rows_value hc ok a).mp (all c hc)).1
  · rintro ⟨system,main⟩ c hc
    exact (four_rows_value hc ok a).mpr ⟨system _ (List.mem_map_of_mem hc),main c hc⟩

theorem shadow_sound {f : CNF Nat} {a : Potential} (model : MenuModel (menusFor f) a) :
    (shadow (intermediate f)).Holds a := by
  let p := intermediate f
  have ok : PositiveOneInExactThreeSAT.syntaxCheck p = true := input_ready f
  have colors := NAE.projected_coloring wire (host p) (host_shape ok) (model_wires model)
  have full : (host p).evalNAE (fun v => a (address p v)) = true :=
    (NAE.positive_coloring (host p) (NAE.positive_nae_image p ok) _).mpr colors
  exact ((host_factor ok a).mp full).1

def vertices (p : CNF Nat) : List Nat :=
  (address p 0 :: p.vars.map (fun v => address p (v+1))).dedup

def pairs (vs : List Nat) : List Edge :=
  vs.flatMap (fun x => (vs.filter (fun y => x < y)).map (fun y => (x,y)))

def tests (sys : XORSAT.System) (e : Edge) : Bool :=
  !(XORSAT.solve (Contraction.equation (e,true) :: sys))

theorem tests_exact (sys : XORSAT.System) (e : Edge) :
    tests sys e = true ↔ ∀ p : Potential, sys.Holds p → edgeBit p e = false := by
  have one (p : Potential) : AffineSystem.Holds (Contraction.equation (e,true) :: sys) p ↔
      edgeBit p e = true ∧ sys.Holds p := by
    simp only [AffineSystem.Holds,List.forall_mem_cons,Contraction.equation,AffineEquation.Holds,
      List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,Bool.add_eq_xor,edgeBit]
  have denied : tests sys e = true ↔ ¬ ∃ p : Potential, edgeBit p e = true ∧ sys.Holds p := by
    have neg (b : Bool) : (!b) = true ↔ ¬ b = true := by cases b <;> decide
    rw [tests,neg,XORSAT.solve_eq_true_iff]
    exact not_congr (exists_congr one)
  rw [denied]
  constructor
  · intro n p fits
    exact Bool.eq_false_iff.mpr (fun yes => n ⟨p,yes,fits⟩)
  · rintro n ⟨p,yes,fits⟩
    rw [n p fits] at yes
    contradiction

def shadowSeeds (p : CNF Nat) : Board :=
  ((pairs (vertices p)).filter (tests (shadow p))).map (fun e => (e,false))

theorem shadowSeeds_exact (p : CNF Nat) (e : Edge) :
    (e,false) ∈ shadowSeeds p ↔ e ∈ pairs (vertices p) ∧
      ∀ a : Potential, (shadow p).Holds a → edgeBit a e = false := by
  constructor
  · intro seen
    obtain ⟨v,found,eq⟩ := List.mem_map.mp seen
    obtain ⟨rfl,_⟩ := Prod.mk.inj eq
    have read := List.mem_filter.mp found
    exact ⟨read.1,(tests_exact _ _).mp read.2⟩
  · rintro ⟨seen,rule⟩
    exact List.mem_map_of_mem (List.mem_filter.mpr ⟨seen,(tests_exact _ _).mpr rule⟩)

def seeds (p : CNF Nat) : Board := portSeeds p ++ shadowSeeds p

theorem seeds_sound {f : CNF Nat} {a : Potential} (model : MenuModel (menusFor f) a) :
    ∀ e ∈ seeds (intermediate f), edgeBit a e.1 = e.2 := by
  intro e used
  rcases List.mem_append.mp used with ports | parity
  · exact portSeeds_sound model e ports
  · obtain ⟨v,has,rfl⟩ := List.mem_map.mp parity
    exact ((shadowSeeds_exact _ _).mp parity).2 a (shadow_sound model)

def solve (f : CNF Nat) : Option Bool := PairFusion.Joint.solveCNF (f,seeds (intermediate f))

attribute [local irreducible] seeds menusFor toPositiveOneInExactThreeSATThree in
theorem solve_exact {f : CNF Nat} {b : Bool} (hit : solve f = some b) : b = true ↔ f ∈ ThreeSAT := by
  unfold solve at hit
  have bridge := PairFusion.Joint.solveCNF_exact (f := f) (pins := seeds (intermediate f)) hit
  have drop : (∃ a : Potential, (∀ e ∈ seeds (intermediate f),edgeBit a e.1 = e.2) ∧ MenuModel (menusFor f) a)
      ↔ ∃ a, MenuModel (menusFor f) a :=
    exists_congr (fun a => ⟨And.right,fun m => ⟨seeds_sound m,m⟩⟩)
  have nd := List.Nodup.of_map PairBatch.Simple.normalEdge
    ((PairBatch.Simple.simple_exact _).mp (PairBatch.Simple.menusFor_simple f)).2
  refine bridge.trans (drop.trans ?_)
  simp only [menuModel_exact]
  rw [exists_comm]
  exact ((exists_congr fun bits => (learn_none nd bits).symm).trans (learnThreeSAT_exact f))

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Syndrome.CutKernel.PartialCut.WedgeContraction.SourceSeeds
