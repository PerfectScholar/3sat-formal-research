import ResidualRelativePositiveBoundaryReadyBarrier

namespace CanonicalResidual.RelativePositiveBoundary.Barrier.ReadyImage

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PositiveBoundary (Packets)
open SameScopeTrim (Names)
open WideRelativeCompletion.Entry.Exterior (Batch Report)
open WideRelativeCompletion.ReportElimination (Edge)
open WideRelativeCompletion.PairCut.Ordered (ordered_pairs_poly)

private abbrev N := encNat
private abbrev B := encBool
private abbrev Ns := encList N
private abbrev Ps := encList Ns
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev Rs := encList R
private abbrev C := encCNF
private abbrev E := encPair L N
private abbrev Es := encList E
private abbrev Pair := encPair N N
private abbrev Ix := encPair Ns encUnary
private abbrev ON := encOption N
private abbrev LN := encPair Ns ON
private abbrev Rep := encPair Ns (encPair Rs Rs)
abbrev encBatch : Batch ↪ List Bool := encPair C (encList Rep)

set_option maxHeartbeats 1700000

private theorem port_poly : ComputableInPolyTime port N N := by unfold port; fun_prop

private theorem port_index_poly : ComputableInPolyTime port encUnary N :=
  port_poly.comp unary_to_binary

theorem names_poly : ComputableInPolyTime names Ps Ns :=
  (map (port_index_poly.comp (snd Ns encUnary))).comp (zipIdx Ns)

private theorem mutex_row_poly : ComputableInPolyTime mutexRow Pair R :=
  cons' ((fst N N).prod (const false)) (cons' ((snd N N).prod (const false)) (const []))

theorem mutex_poly : ComputableInPolyTime mutex Ns C :=
  (map mutex_row_poly).comp ordered_pairs_poly

attribute [local irreducible] ComputableInPolyTime encPair encList in
private theorem packet_edges_poly : ComputableInPolyTime packetEdges Ix Es := by
  let index := (fst Ix N).snd'
  let port := port_index_poly.comp index
  let localLiteral := port.prod (const (encOut := B) false)
  exact mapWithInput (f := fun (p : Names × Nat) v => ((ReadyImage.port p.2,false),v))
    (fst Ns encUnary) (localLiteral.prod (snd Ix N))

theorem edges_poly : ComputableInPolyTime edges Ps Es :=
  flatMapWithInput (f := fun (_ : Packets) p => packetEdges p) (zipIdx Ns)
    (packet_edges_poly.comp (snd Ps Ix))

private theorem link_poly : ComputableInPolyTime link E R :=
  cons' (fst L N) (cons' ((snd L N).prod (const true)) (const []))

theorem base_poly : ComputableInPolyTime base encQuery C := by
  let ps := snd C Ps
  let mutexRows := mutex_poly.comp (names_poly.comp ps)
  let links := (map link_poly).comp (edges_poly.comp ps)
  exact listAppend' (listAppend' (fst C Ps) mutexRows) links

attribute [local irreducible] ComputableInPolyTime encPair encList in
private theorem line_poly : ComputableInPolyTime (fun q : Names × Option Nat => line q.1 q.2) LN R := by
  let v := snd LN N
  let selected := (optionSome N).comp v
  let marked := beq (fst LN N).snd' selected
  exact mapWithInput (f := fun (q : Names × Option Nat) v => (v,q.2 == some v)) (fst Ns ON)
    (v.prod marked)

attribute [local irreducible] ComputableInPolyTime encPair encList in
theorem positive_rows_poly : ComputableInPolyTime positiveRows Ns Rs := by
  let args := (fst Ns N).prod ((optionSome N).comp (snd Ns N))
  exact mapWithInput (f := fun ns v => line ns (some v)) id' (line_poly.comp args)

attribute [local irreducible] ComputableInPolyTime encPair encList in
theorem report_poly : ComputableInPolyTime report Ps Rep := by
  have zero : ComputableInPolyTime (fun ns : Names => line ns none) Ns R :=
    line_poly.comp (id'.prod (const (encOut := ON) none))
  let all := cons' zero positive_rows_poly
  exact (id'.prod (all.prod positive_rows_poly)).comp names_poly

theorem batch_poly : ComputableInPolyTime batch encQuery encBatch :=
  base_poly.prod (cons' (report_poly.comp (snd C Ps)) (const []))

def reduce (f : CNF Nat) : Batch := batch (source f)

theorem reduce_poly : ComputableInPolyTime reduce C encBatch :=
  batch_poly.comp source_poly

theorem reduce_has_valid_offer (f : CNF Nat) : ValidOffer (reduce f) :=
  valid_offer (formula_admissible (prepare f))

theorem reduce_has_summary (f : CNF Nat) : OffersSummary (reduce f) ↔ f ∉ ThreeSAT :=
  (offers_summary_exact (formula_admissible (prepare f))).trans (source_exact f)

def ValidSummary : Set Batch := {b | ValidOffer b ∧ OffersSummary b}

theorem ready_summary_coNP_hard : coNPHard encBatch ValidSummary :=
  ThreeSAT_npHard.compl.trans
    ⟨reduce,reduce_poly,fun f => ((and_iff_right (reduce_has_valid_offer f)).trans (reduce_has_summary f)).symm⟩

theorem P_eq_NP_of_ready_decider (ask : Batch → Bool)
    (native : ComputableInPolyTime ask encBatch B)
    (exactOn : ∀ b,ValidOffer b → (ask b = true ↔ OffersSummary b))
    {Input : Type} (enc : Input ↪ List Bool) : P enc = NP enc := by
  refine PvsNPNativeBridge.P_eq_NP_of_threeSAT_decider (fun f => !ask (reduce f))
    (bool_not.comp (native.comp reduce_poly)) (fun f => ?_) enc
  rw [Bool.not_eq_true']
  have eq := (exactOn (reduce f) (reduce_has_valid_offer f)).trans (reduce_has_summary f)
  classical
  cases got : ask (reduce f) <;> simp_all

end CanonicalResidual.RelativePositiveBoundary.Barrier.ReadyImage
