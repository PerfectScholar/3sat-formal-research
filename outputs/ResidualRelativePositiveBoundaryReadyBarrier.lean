import ResidualRelativePositiveBoundaryBarrierNative
import ResidualWideRelativeContextElimination

/-! Realize the hard packet instances as a single ready report with linear row count. -/
namespace CanonicalResidual.RelativePositiveBoundary.Barrier.ReadyImage

open Cslib.Logic.PL
open PositiveBoundary (Packets)
open SameScopeTrim (Names)
open WideRelativeCompletion.Entry.Exterior (Batch Report Ready stamp)
open WideRelativeCompletion.ReportElimination (Edge outside touches leaves directed extract packets)
open WideRelativeCompletion.PairCut.Ordered (orderedPairs ordered_mem ordered_size)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch

def port (i : Nat) : Nat := 4 * i + 3

def names (ps : Packets) : Names := ps.zipIdx.map fun t => port t.2

def mutexRow (p : Nat × Nat) : Clause Nat := [(p.1,false),(p.2,false)]
def mutex (ns : Names) : CNF Nat := (orderedPairs ns).map mutexRow

def packetEdges (p : Names × Nat) : List Edge := p.1.map fun v => ((port p.2,false),v)
def edges (ps : Packets) : List Edge := ps.zipIdx.flatMap packetEdges

def link (e : Edge) : Clause Nat := [e.1,(e.2,true)]

def base (q : Query) : CNF Nat := q.1 ++ mutex (names q.2) ++ (edges q.2).map link

def line (ns : Names) (on : Option Nat) : Clause Nat := ns.map fun v => (v,on == some v)

def positiveRows (ns : Names) : List (Clause Nat) := ns.map fun v => line ns (some v)

def report (ps : Packets) : Report :=
  let ns := names ps
  let positives := positiveRows ns
  (ns,line ns none :: positives,positives)

def batch (q : Query) : Batch := (base q,[report q.2])

def liftAt (ns : Names) (on : Option Nat) (a : Nat → Bool) (v : Nat) : Bool :=
  if v ∈ ns then on == some v else a v

structure Admissible (q : Query) : Prop where
  thin : ProjectedPins.Binary q.1
  allTrue : q.1.eval (fun _ => true) = true
  exterior : ∀ c ∈ q.1, ∀ l ∈ c, ∀ i, l.1 ≠ port i
  packetSide : ∀ p ∈ q.2, ∀ v ∈ p, ∀ i, v ≠ port i

set_option maxHeartbeats 1900000

private theorem port_injective : Function.Injective port := by intro u v h; unfold port at h; omega

private theorem at_index {ps : Packets} {p : Names} {i : Nat} (used : (p,i) ∈ ps.zipIdx) : p ∈ ps :=
  List.fst_mem_of_mem_zipIdx used

private theorem name_index {ps : Packets} {v : Nat} (used : v ∈ names ps) :
    ∃ p i,(p,i) ∈ ps.zipIdx ∧ v = port i := by
  obtain ⟨⟨p,i⟩,hi,eq⟩ := List.mem_map.mp used
  exact ⟨p,i,hi,eq.symm⟩

private theorem index_name {ps : Packets} {p : Names} {i : Nat} (used : (p,i) ∈ ps.zipIdx) :
    port i ∈ names ps := List.mem_map_of_mem used

private theorem no_named {ps : Packets} {v : Nat} (no : ∀ i, v ≠ port i) : v ∉ names ps := by
  rintro hv
  obtain ⟨p,i,hi,eq⟩ := name_index hv
  exact no i eq

private theorem edge_data {ps : Packets} {e : Edge} (used : e ∈ edges ps) :
    ∃ p i,(p,i) ∈ ps.zipIdx ∧ e.1 = (port i,false) ∧ e.2 ∈ p := by
  obtain ⟨⟨p,i⟩,hi,edge⟩ := List.mem_flatMap.mp used
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp edge
  exact ⟨p,i,hi,rfl,hv⟩

private theorem edge_sides {q : Query} (ok : Admissible q) {e : Edge} (used : e ∈ edges q.2) :
    e.1.1 ∈ names q.2 ∧ e.1.2 = false ∧ e.2 ∉ names q.2 := by
  obtain ⟨p,i,hp,h,v⟩ := edge_data used
  exact ⟨h.symm ▸ index_name hp,by rw [h],no_named (ok.packetSide p (at_index hp) _ v)⟩

theorem base_binary {q : Query} (ok : Admissible q) : ProjectedPins.Binary (base q) := by
  intro c used
  rcases List.mem_append.mp used with first | last
  · rcases List.mem_append.mp first with old | duos
    · exact ok.thin c old
    · obtain ⟨p,_,rfl⟩ := List.mem_map.mp duos
      rfl
  · obtain ⟨e,_,rfl⟩ := List.mem_map.mp last
    rfl

private theorem stamp_lift (ns : Names) (on : Option Nat) (a : Nat → Bool) :
    stamp ns (liftAt ns on a) = line ns on := by
  exact List.map_congr_left fun v hv => congrArg (v,·) (ite_eq_left hv)

private theorem base_lift {q : Query} (ok : Admissible q) {on : Option Nat} {a : Nat → Bool}
    (model : q.1.eval a = true)
    (demandsOn : ∀ p i, (p,i) ∈ q.2.zipIdx → on = some (port i) → ∀ v ∈ p,a v = true) :
    (base q).eval (liftAt (names q.2) on a) = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro c hc
  rcases List.mem_append.mp hc with first | last
  · rcases List.mem_append.mp first with old | pairs
    · have agrees : ∀ l ∈ c, liftAt (names q.2) on a l.1 = a l.1 := fun l hl =>
        ite_eq_right (no_named (ok.exterior c old l hl))
      exact (Clause.eval_congr agrees).trans ((CNF.eval_eq_true_iff ..).mp model c old)
    · obtain ⟨⟨u,v⟩,used,rfl⟩ := List.mem_map.mp pairs
      obtain ⟨hu,hv,less⟩ := ordered_mem.mp used
      apply (Clause.eval_eq_true_iff ..).mpr
      by_cases hit : on = some u
      · refine ⟨(v,false),List.mem_cons_of_mem _ List.mem_cons_self,?_⟩
        simp [liftAt,hv,hit,show u ≠ v by omega]
      · exact ⟨(u,false),List.mem_cons_self,by simp [liftAt,hu,hit]⟩
  · obtain ⟨e,used,rfl⟩ := List.mem_map.mp last
    obtain ⟨p,i,hp,lit,uses⟩ := edge_data used
    apply (Clause.eval_eq_true_iff ..).mpr
    by_cases hit : on = some (port i)
    · refine ⟨(e.2,true),List.mem_cons_of_mem _ List.mem_cons_self,?_⟩
      change liftAt _ _ _ e.2 = true
      rw [show liftAt (names q.2) on a e.2 = a e.2 from
        ite_eq_right ((edge_sides ok used).2.2)]
      exact demandsOn p i hp hit _ uses
    · refine ⟨e.1,List.mem_cons_self,?_⟩
      simp [lit,liftAt,index_name hp,hit]

private theorem no_two {q : Query} {a : Nat → Bool} (model : (base q).eval a = true)
    {u v : Nat} (hu : u ∈ names q.2) (hv : v ∈ names q.2)
    (uOn : a u = true) (vOn : a v = true) : u = v := by
  have impossible (u v : Nat) (hu : u ∈ names q.2) (hv : v ∈ names q.2)
      (left : a u = true) (right : a v = true) (less : u < v) : False := by
    have used : mutexRow (u,v) ∈ base q := List.mem_append_left _
      (List.mem_append_right _ (List.mem_map_of_mem (ordered_mem.mpr ⟨hu,hv,less⟩)))
    have holds := (CNF.eval_eq_true_iff ..).mp model _ used
    simp [mutexRow,Clause.eval_cons,Literal.eval,left,right] at holds
  rcases lt_trichotomy u v with l | eq | r
  · exact (impossible u v hu hv uOn vOn l).elim
  · exact eq
  · exact (impossible v u hv hu vOn uOn r).elim

theorem ready {q : Query} (ok : Admissible q) : Ready (batch q) := by
  refine ⟨base_binary ok,?_⟩
  intro r used
  obtain rfl := List.mem_singleton.mp used
  refine ⟨fun p => ?_,fun _ seen => List.mem_cons_of_mem _ seen⟩
  change p ∈ line (names q.2) none :: positiveRows (names q.2) ↔
    p ∈ ProjectedPins.projection (base q) (names q.2)
  rw [ProjectedPins.projection_exact (base_binary ok)]
  constructor
  · intro known
    have witness (on : Option Nat) : (base q).eval (liftAt (names q.2) on (fun _ => true)) = true :=
      base_lift ok ok.allTrue (fun _ _ _ _ _ _ => rfl)
    rcases List.mem_cons.mp known with rfl | positive
    · exact ⟨_,witness none,(stamp_lift ..).symm⟩
    · obtain ⟨v,_,rfl⟩ := List.mem_map.mp positive
      exact ⟨_,witness (some v),(stamp_lift ..).symm⟩
  · rintro ⟨a,model,rfl⟩
    change stamp (names q.2) a ∈ line (names q.2) none :: positiveRows (names q.2)
    by_cases positive : ∃ v ∈ names q.2, a v = true
    · obtain ⟨v,hv,on⟩ := positive
      have eq : stamp (names q.2) a = line (names q.2) (some v) := by
        apply List.map_congr_left
        intro w hw
        apply congrArg (w,·)
        by_cases same : w = v
        · subst w; simp [on]
        · have off : a w = false := Bool.eq_false_iff.mpr (fun h => same (no_two model hw hv h on))
          simp [off,Ne.symm same]
      rw [eq]
      exact List.mem_cons_of_mem _ (List.mem_map_of_mem hv)
    · have eq : stamp (names q.2) a = line (names q.2) none := by
        apply List.map_congr_left
        intro w hw
        exact congrArg (w,·) (Bool.eq_false_iff.mpr fun h => positive ⟨w,hw,h⟩)
      rw [eq]
      exact List.mem_cons_self

theorem report_sizes (q : Query) :
    (report q.2).1.length = q.2.length ∧ (report q.2).2.1.length = q.2.length+1 ∧
      (report q.2).2.2.length = q.2.length := by
  simp [report,positiveRows,names]

theorem outside_exact {q : Query} (ok : Admissible q) : outside (names q.2) (base q) = q.1 := by
  have old : q.1.filter (fun c => !(touches (names q.2) c)) = q.1 := by
    apply List.filter_eq_self.mpr
    intro c hc
    simp only [Bool.not_eq_true',touches,List.any_eq_false,List.contains_iff_mem]
    exact fun l hl => no_named (ok.exterior c hc l hl)
  have noMutex : (mutex (names q.2)).filter (fun c => !(touches (names q.2) c)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro c used
    obtain ⟨⟨u,v⟩,pair,rfl⟩ := List.mem_map.mp used
    have inside := (ordered_mem.mp pair).1
    simp [mutexRow,touches,inside]
  have noLinks : ((edges q.2).map link).filter (fun c => !(touches (names q.2) c)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro c used
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp used
    simp [link,touches,(edge_sides ok he).1]
  simp only [outside,base,List.filter_append,old,noMutex,noLinks,List.append_nil]

theorem extract_exact {q : Query} (ok : Admissible q) :
    extract (names q.2) (base q) = some (edges q.2) := by
  let cross (c : Clause Nat) := touches (names q.2) c && leaves (names q.2) c
  have noOld : q.1.filter cross = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro c hc hit
    obtain ⟨l,hl,yes⟩ := List.any_eq_true.mp (Bool.and_eq_true_iff.mp hit).1
    exact no_named (ok.exterior c hc l hl) (List.contains_iff_mem.mp yes)
  have noMutex : (mutex (names q.2)).filter cross = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro c used
    obtain ⟨⟨u,v⟩,pair,rfl⟩ := List.mem_map.mp used
    obtain ⟨hu,hv,_⟩ := ordered_mem.mp pair
    simp [cross,mutexRow,leaves,hu,hv]
  have allLinks : ((edges q.2).map link).filter cross = (edges q.2).map link := by
    apply List.filter_eq_self.mpr
    intro c used
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp used
    obtain ⟨on,_,off⟩ := edge_sides ok he
    simp [cross,link,touches,leaves,on,off]
  have selecting : (base q).filter cross = (edges q.2).map link := by
    simp only [base,List.filter_append,noOld,noMutex,allLinks,List.nil_append]
  have oriented : ((edges q.2).map link).map (directed (names q.2)) =
      (edges q.2).map some := by
    rw [List.map_map]
    apply List.map_congr_left
    intro e used
    obtain ⟨on,_,off⟩ := edge_sides ok used
    simp [directed,link,on,off]
  change (if (((base q).filter cross).map (directed (names q.2))).all Option.isSome
          then some ((((base q).filter cross).map (directed (names q.2))).filterMap id)
          else none) = some (edges q.2)
  rw [selecting,oriented]
  simp [List.all_map,List.filterMap_map]

private theorem mem_line {ns : Names} {pick : Option Nat} {v : Nat} {b : Bool} :
    (v,b) ∈ line ns pick ↔ v ∈ ns ∧ (pick == some v) = b := by
  simp only [line,List.mem_map,Prod.mk.injEq]
  constructor
  · rintro ⟨w,hw,rfl,h⟩
    exact ⟨hw,h⟩
  · rintro ⟨hv,h⟩
    exact ⟨v,hv,rfl,h⟩

private theorem select_packet {xs : List (Names × Nat)} {p : Names} {i : Nat}
    (unique : (xs.map Prod.snd).Nodup) (used : (p,i) ∈ xs) :
    xs.flatMap (fun t => if t.2 = i then packetEdges t else []) = packetEdges (p,i) := by
  induction xs with
  | nil => contradiction
  | cons t tl ih =>
    obtain ⟨off,tail⟩ := List.nodup_cons.mp unique
    by_cases yes : t.2 = i
    · have notTail : i ∉ tl.map Prod.snd := yes ▸ off
      have eq : t = (p,i) := (List.mem_cons.mp used).resolve_right
        (fun h => notTail (List.mem_map_of_mem h)) |>.symm
      subst t
      have other : (tl.flatMap fun x => if x.2 = i then packetEdges x else []) = [] := by
        apply List.flatMap_eq_nil_iff.mpr
        intro x hx
        have different : x.2 ≠ i := fun eq => notTail (eq ▸ List.mem_map_of_mem hx)
        simp [different]
      simp [other]
    · have rest := (List.mem_cons.mp used).resolve_left (fun eq => yes (congrArg Prod.snd eq).symm)
      simp [yes, ih tail rest]

private theorem recovered_packet {ps : Packets} {p : Names} {i : Nat} (used : (p,i) ∈ ps.zipIdx) :
    WideRelativeCompletion.ReportElimination.packet (edges ps) (line (names ps) (some (port i))) = p := by
  let keep (e : Edge) := !(line (names ps) (some (port i))).contains e.1
  have block (t : Names × Nat) (ht : t ∈ ps.zipIdx) :
      (packetEdges t).filter keep = if t.2 = i then packetEdges t else [] := by
    rcases t with ⟨w,j⟩
    have named : port j ∈ names ps := index_name ht
    by_cases equal : j = i
    · subst j
      rw [ite_eq_left rfl]
      apply List.filter_eq_self.mpr
      intro e he
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp he
      simp [keep,mem_line,named]
    · rw [ite_eq_right equal]
      apply List.filter_eq_nil_iff.mpr
      intro e he
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp he
      have other : port i ≠ port j := fun h => equal (port_injective h).symm
      simp [keep,mem_line,named,other]
  have filtered :
      (edges ps).filter keep = ps.zipIdx.flatMap (fun t => if t.2 = i then packetEdges t else []) := by
    rw [edges,List.filter_flatMap]
    exact List.flatMap_congr block
  change ((edges ps).filter keep).map Prod.snd = p
  rw [filtered,select_packet (List.nodup_zipIdx_map_snd ps) used]
  simp [packetEdges,List.map_map,Function.comp_def]

theorem recovered_packets (ps : Packets) : packets (edges ps) (report ps) = ps := by
  change ((ps.zipIdx.map fun t => port t.2).map fun v => line (names ps) (some v)).map
    (WideRelativeCompletion.ReportElimination.packet (edges ps)) = ps
  rw [List.map_map,List.map_map]
  have same : (ps.zipIdx.map fun t =>
      WideRelativeCompletion.ReportElimination.packet (edges ps) (line (names ps) (some (port t.2)))) =
      ps.zipIdx.map Prod.fst := by
    apply List.map_congr_left
    rintro ⟨p,i⟩ used
    exact recovered_packet used
  exact same.trans (List.zipIdx_map_fst ..)

def extractedQuery (q : Query) : Query :=
  (outside (names q.2) (batch q).1,packets (edges q.2) (report q.2))

theorem extracted_exact {q : Query} (ok : Admissible q) : extractedQuery q = q :=
  Prod.ext (outside_exact ok) (recovered_packets q.2)

theorem summary_transport {q : Query} (ok : Admissible q) :
    HasSummary (extractedQuery q) ↔ HasSummary q := by
  rw [extracted_exact ok]

theorem formula_admissible (f : CNF Nat) : Admissible (fromFormula f) := by
  refine ⟨frame_binary f,?_,?_,?_⟩
  · apply (CNF.eval_eq_true_iff ..).mpr
    intro c hc
    obtain ⟨v,_,rfl⟩ := frame_matching f c hc
    exact (Clause.eval_eq_true_iff ..).mpr ⟨(pos v,true),List.mem_cons_self,rfl⟩
  · intro c hc l hl i
    obtain ⟨v,_,rfl⟩ := frame_matching f c hc
    rcases List.mem_pair.mp hl with rfl | rfl <;> simp only [port,pos,neg] <;> omega
  · intro p used v hv i
    change p ∈ demands f at used
    rcases List.mem_append.mp used with left | rows
    · rcases List.mem_append.mp left with guard | conflicts
      · simp only [flags,List.mem_cons,List.not_mem_nil,or_false] at guard
        rcases guard with rfl | rfl | rfl <;> simp only [List.mem_singleton] at hv <;>
          subst v <;> unfold port <;> omega
      · obtain ⟨u,_,rfl⟩ := List.mem_map.mp conflicts
        rcases List.mem_pair.mp hv with hv | hv <;> subst v <;> simp only [port,pos,neg] <;> omega
    · obtain ⟨c,_,rfl⟩ := List.mem_map.mp rows
      obtain ⟨⟨w,s⟩,_,rfl⟩ := List.mem_map.mp hv
      cases s
      · change 4*w+4 ≠ 4*i+3
        omega
      · change 4*w+5 ≠ 4*i+3
        omega

def ValidOffer (b : Batch) : Prop :=
  Ready b ∧ ∃ r es, b.2 = [r] ∧ WideRelativeCompletion.ReportElimination.separated b r = true ∧
    extract r.1 b.1 = some es

def OffersSummary (b : Batch) : Prop :=
  ∃ r es, b.2 = [r] ∧ extract r.1 b.1 = some es ∧
    HasSummary (outside r.1 b.1,packets es r)

theorem valid_offer {q : Query} (ok : Admissible q) : ValidOffer (batch q) := by
  refine ⟨ready ok,report q.2,edges q.2,rfl,?_,extract_exact ok⟩
  simp [WideRelativeCompletion.ReportElimination.separated,WideRelativeCompletion.ReportElimination.others,batch]

theorem offers_summary_exact {q : Query} (ok : Admissible q) :
    OffersSummary (batch q) ↔ HasSummary q := by
  refine Iff.trans ?_ (summary_transport ok)
  constructor
  · rintro ⟨r,es,only,found,has⟩
    have eq : report q.2 = r := List.cons.inj only |>.1
    subst r
    have same := Option.some.inj ((extract_exact ok).symm.trans found)
    subst es
    exact has
  · intro has
    exact ⟨report q.2,edges q.2,rfl,extract_exact ok,has⟩

end CanonicalResidual.RelativePositiveBoundary.Barrier.ReadyImage
