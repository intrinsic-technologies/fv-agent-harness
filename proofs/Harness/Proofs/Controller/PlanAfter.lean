import Harness.Proofs.Controller.PlanGate
import Harness.Proofs.Controller.DriveRefresh
import Harness.Proofs.Controller.ParserEntry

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
variable {cnt turn before current num : Nat} {args extra prior history : Bytes}
  {batch todo xs : List Harness.Item} {records : List Harness.Record} {entry : Harness.Record}
  {k1 k2 : List Bytes} {rc : Word}

open Writing

structure Context (s origin : X86.State σ) (ed : Edition) (cfg : Harness.Config)
    (keys : List Bytes) : Prop where
  saved : Saved s origin
  prompt : Prompt s ed cfg
  constants : Constants s ed
  known : Parsing.Known s keys

theorem Context.move (p : Context s origin ed cfg keys) (m : Delta s t (upper driveSP)) :
    Context t origin ed cfg keys :=
  ⟨p.saved.move m,p.prompt.later m.change (by decide),p.constants.move m,keysMove m p.known⟩

structure Prepared (img : ByteArray) (ed : Edition) (cfg : Harness.Config)
    (origin s t : X86.State σ) (turn : Nat) (d : Bytes) (keys : List Bytes)
    (items : List Harness.Item) : Prop where
  gate : Decision img s t turn d items
  admitted : (Harness.commands items).isEmpty = false → 5 ≤ turn → fitsBatch d items →
    Admitted img s t turn d items ∧ Pending t 0 items ∧
    Context t origin ed cfg (keys ++ Harness.ids items)

variable [Separate σ] [StackModel σ]

theorem afterParse (f : Driver img ed) (src : Listening img root d)
    (number : gpr root 3 = word turn) (limit : turn < 2^32)
    (old : Saved root origin) (prompt : Prompt root ed cfg) (constants : Constants root ed)
    (entry : ParserEntry img root a d data) (parsed : Parsing.Parsed img a s d keys items) :
    ∃ t, Prepared img ed cfg origin s t turn d keys items := by
  have post := parsed.returned
  have path : At img s 0x1c6 driveSP := ⟨post.point,parsed.space,post.sp⟩
  have reg : gpr s 3 = word turn := post.rbx.trans ((entry.saved 3 (by decide)).trans number)
  have bp := post.rbp.trans (entry.saved 5 (by decide))
  have frame : gpr s 5 = mainBP := mainBase _ (by rw [bp,src.bp,src.sp])
  have batch : Batch s items.length turn := ⟨countOfReply parsed.body,parsed.valid.1,frame,reg⟩
  have m : Binary.Change root s seenAddr.toNat (upper driveSP) :=
    (entry.change.expand (by decide) (by decide)).then
      (parsed.change.expand (Nat.le_refl _) (by decide))
  have ctx : Context s origin ed cfg (keys ++ Harness.ids items) :=
    ⟨Upper.move old m (by decide),prompt.later m (Nat.le_refl _),constants.later m (Nat.le_refl _),
      parsed.table⟩
  have rows := pending parsed.items parsed.valid.2.1
    (by rw [Nat.zero_add]; exact batch.size.2) parsed.table
  obtain ⟨t,gate⟩ := preflight path f ctx.constants ctx.saved batch limit rows
    (post.r14.trans entry.items) (post.r15.trans entry.size) parsed.buf post.result
  refine ⟨t,gate,?_⟩
  intro more later fit
  rw [Decision,more,ite_eq_left (And.intro later fit)] at gate
  have accept : Admitted img s t turn d items := gate
  exact ⟨accept,moveRows rows accept.flow.delta,ctx.move accept.flow.delta⟩

end Dispatch

end JobChannel.Controller
