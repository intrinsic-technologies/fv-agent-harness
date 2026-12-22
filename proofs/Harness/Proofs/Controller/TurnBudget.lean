import Harness.Proofs.Controller.PlanBound

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
namespace JobChannel.Controller
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u : X86.State σ}

namespace Dispatch
variable {img : ByteArray} {code : Region} {i j n k lo hi pos : Nat}
  {origin a b root : X86.State σ} {x y v sp fp : Word} {d data raw : Bytes} {vs : List Word}
variable [DataModel σ] {ed : Edition} {level off len count tag slot yes no : Nat}
  {tail body token pre left right : Bytes} {mode : Bool} {ch : UInt8}
  {item : Harness.Item} {items : List Harness.Item} {call : Harness.Call}
  {keys : List Bytes} {cfg : Harness.Config}
variable {idx seen size : Nat} {tool : Harness.Tool} {out gap : Bytes}
variable {cnt turn before current num : Nat} {args extra prior : Bytes}
  {todo xs : List Harness.Item} {records : List Harness.Record}
  {k1 k2 : List Bytes} {rc : Word}

open Writing
variable {pipe : Harness.Pipe} {signals : List Signal} {stop mid : Stop σ}
  {entryPc returnPc' : Nat} {stream : Bytes} {outcome : Harness.Transfer}
  {caller copy other : X86.State σ}

open Parsing
variable {record : Harness.Record} {frame : Harness.Frame} {remaining : List Harness.Item}
variable {r : ReplyHead} {beg hst zst : X86.State σ} {first tailSignals : List Signal}
variable {w : X86.State σ} {unused : List Signal} {back : Bool}
  {c c' c₀ : Harness.Traffic.Channel} {sent input consumed rest : Bytes}
variable {q q' q₀ last : Ports} {net results requests replies commands outputs : Bytes}
variable {history additions : List Harness.Record} {fuel : Nat} {outputs₀ : List Harness.Output}
  {plan : Harness.Plan} {calls : List Harness.Call}

def transcript (cfg : Harness.Config) (history : List Harness.Record) : Bytes :=
  cfg.start ++ history.flatMap Harness.Record.json

/-- `fuel` is the allowance on entry to the request. At the first write, EBX
contains `turn`, the balance after charging the entire frame. Beyond 2040 IDs,
each added ID accounts for at least 16 KiB of previously charged requests. -/
structure Budget (cfg : Harness.Config) (turn fuel : Nat) (history : List Harness.Record) : Prop where
  paid : Harness.requestCost (Harness.request cfg history) ≤ fuel
  left : turn = fuel - Harness.requestCost (Harness.request cfg history)
  distinct : (Harness.prior history).Nodup
  room : fuel + 16384 * ((Harness.prior history).length - 2040) ≤ Harness.requestAllowance

def Covers (img : ByteArray) (ed : Edition) (cfg : Harness.Config)
    (origin : X86.State σ) (last : Ports) (fuel : Nat) : Prop :=
  ∀ {s : X86.State σ} {q : Ports} {turn : Nat} {history : List Harness.Record}
    {requests commands net results : Bytes},
    Budget cfg turn fuel history →
    Sending img ed cfg origin s (Harness.prior history) turn (transcript cfg history) →
    Synced q requests commands net results → Trace last s q →
    PlanBound last requests commands (Harness.core cfg fuel history net results)

section
omit [Bindings]

theorem transcriptJoin (cfg : Harness.Config) (h rs : List Harness.Record) :
    transcript cfg (h ++ rs) = transcript cfg h ++ rs.flatMap Harness.Record.json := by
  simp only [transcript,List.flatMap_append,List.append_assoc]

theorem Budget.initial (fits : JobChannel.fits requestMax (Harness.request cfg []).length) :
    Budget cfg (initialLeft cfg) Harness.requestAllowance [] := by
  refine ⟨?_,rfl,by decide,by decide⟩
  have bound := fits.2
  unfold requestMax at bound
  unfold Harness.requestCost Harness.requestAllowance
  omega

theorem Budget.core (b : Budget cfg turn fuel history)
    (fits : JobChannel.fits requestMax (Harness.request cfg history).length) :
    Harness.core cfg fuel history net results =
      (Harness.afterReply cfg history turn net results (Harness.core cfg turn)).prepend
        [.request (Harness.request cfg history)] := by
  have ok : Harness.affordable fuel (Harness.request cfg history) := ⟨fits,b.paid⟩
  rw [Harness.core]
  simp only [ok,↓reduceIte,b.left]

theorem unpaid (short : ¬ Harness.requestCost (Harness.request cfg history) ≤ fuel) :
    Harness.core cfg fuel history net results = Harness.halt .limit := by
  have no : ¬ Harness.affordable fuel (Harness.request cfg history) := fun ok => short ok.2
  rw [Harness.core]
  simp only [no,↓reduceIte]

theorem Budget.less (b : Budget cfg turn fuel history) : turn < fuel := by
  have paid := b.paid
  rw [b.left]
  unfold Harness.requestCost at paid ⊢
  omega

theorem Budget.available (b : Budget cfg turn fuel history) :
    turn < 2^32 ∧ (Harness.prior history).length + 8 ≤ Harness.callCapacity := by
  have lt := b.less
  have room := b.room
  unfold Harness.callCapacity
  unfold Harness.requestAllowance at room
  omega

theorem Budget.table (b : Budget cfg turn fuel history)
    (valid : Harness.ValidBatch (Harness.prior history) items) :
    (Harness.prior history ++ Harness.ids items).length ≤ 4096 := by
  have len : (Harness.prior history).length + 8 ≤ 4096 := b.available.2
  have cnt : items.length ≤ 8 := valid.1.2
  have bound := Parsing.idCount items
  rw [List.length_append]; omega

private theorem callSize (c : Harness.Call) (f : Harness.Frame) :
    78 ≤ (Harness.Record.call c f).json.length := by
  have first : (Harness.literal r#",{"type":"function_call","call_id":"#).length = 35 := by decide
  have second : (Harness.literal r#"},{"type":"function_call_output","call_id":"#).length = 43 := by decide
  simp only [Harness.Record.json,List.length_append,first,second]
  omega

private theorem historySize (h : List Harness.Record) :
    78 * (Harness.prior h).length ≤ (h.flatMap Harness.Record.json).length := by
  induction h with
  | nil => exact Nat.zero_le _
  | cons r rs ih =>
    rw [List.flatMap_cons,List.length_append]
    cases r with
    | message msg =>
      have same : Harness.prior (.message msg :: rs) = Harness.prior rs := rfl
      rw [same]
      omega
    | call c f =>
      have same : Harness.prior (.call c f :: rs) = c.id :: Harness.prior rs := rfl
      rw [same,List.length_cons]
      have size := callSize c f
      omega

theorem Budget.next (b : Budget cfg turn fuel history)
    (valid : Harness.ValidBatch (Harness.prior history) items)
    (order : items = additions.map Harness.Record.item)
    (paid : Harness.requestCost (Harness.request cfg (history ++ additions)) ≤ turn) :
    Budget cfg (turn - Harness.requestCost (Harness.request cfg (history ++ additions)))
      turn (history ++ additions) := by
  refine ⟨paid,rfl,?_,?_⟩
  · rw [Harness.prior_append,← order]; exact valid.2.2.1
  · rw [Harness.prior_append,← order,List.length_append]
    have cnt : items.length ≤ 8 := valid.1.2
    have bound := Parsing.idCount items
    have fit := b.room
    have spent := b.paid
    have eq := b.left
    have size : 78 * (Harness.prior history).length ≤
        Harness.requestCost (Harness.request cfg history) := by
      have lower := historySize history
      simp only [Harness.requestCost,Harness.request,List.length_append]
      omega
    -- Once an eight-item batch crosses the threshold, the request that
    -- authorized it already included at least 2033 prior call records.
    by_cases early : (Harness.prior history).length + (Harness.ids items).length ≤ 2040
    · rw [Nat.sub_eq_zero_of_le early]; omega
    · omega

end

theorem Sending.requestSize (p : Sending img ed cfg origin s keys turn (transcript cfg history)) :
    JobChannel.fits requestMax (Harness.request cfg history).length := by
  refine ⟨?_,p.ready.buf.size⟩
  rw [Harness.request,List.length_append,p.context.prompt.lastLen]
  unfold suffixLength; omega

end Dispatch

end JobChannel.Controller
