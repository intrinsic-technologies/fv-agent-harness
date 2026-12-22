import Harness.Proofs.Controller.DispatchTable
import Harness.Proofs.Controller.CallReturn
import Harness.Proofs.Controller.Envelope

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
variable {pipe : Harness.Pipe} {signals : List Signal} {stop mid : Stop σ}
  {entryPc returnPc' : Nat} {stream : Bytes} {outcome : Harness.Transfer}
  {caller copy other : X86.State σ}

open Parsing

variable [Separate σ]

theorem scratchSession (run : CoreTransfer.Checked origin pipe x s d data signals outcome)
    (caller : CoreTransfer.Caller origin) (room : Bank origin 1 vs)
    (lower : key 4096 ≤ (pushAddr origin).toNat) (top : (stackPtr origin).toNat ≤ upper driveSP)
    (buf : pipe.writes = false → resultAddr.toNat ≤ x.toNat ∧
      x.toNat + d.length + data.length ≤ headerEnd)
    (e : Session origin pipe x s d data signals stop) : Scratch s stop.state := by
  induction run with
  | @user s t _ _ _ _ _ block _ ih =>
    have first : Scratch s t := by
      rcases block.effect with eq | ⟨rfl,mem⟩
      · exact .still eq
      · exact .stack (spillChange room mem) lower top
    exact first.join (ih buf (block.path.consume caller e))
  | complete exit _ | failed exit _ =>
    rw [e.exit caller exit.rip]
    exact .still rfl
  | waiting call =>
    rw [e.idle caller call.trap.pc_is_call]
    exact .still rfl
  | park call _ ih => exact ih buf (e.parked caller call.trap.pc_is_call)
  | reply call amount _ ih =>
    obtain ⟨t,kernel,tail⟩ := e.resumed caller call.trap
    rw [← amount] at kernel tail
    refine Scratch.join (.io (lo := resultAddr.toNat) (hi := headerEnd) (kernel.effect ?_))
      (ih t kernel.reply ?_ tail)
    · intro h
      obtain ⟨left,right⟩ := buf h
      rw [List.length_take]
      omega
    · intro h
      obtain ⟨left,right⟩ := buf h
      rw [List.length_append,List.length_take,List.length_drop]
      omega

theorem scratchCall (p : At img s i driveSP) (h : Invocation img s a i j [] pipe x data)
    (e : Session a pipe x a [] data signals stop)
    (io : pipe.writes = false → resultAddr.toNat ≤ x.toNat ∧ x.toNat + data.length ≤ headerEnd) :
    Scratch s stop.state := by
  have sp : stackPtr a = driveSP-8 := by rw [h.call.sp,pushAddr,p.depth]
  have push := (down h.start h.call).2
  have first := Scratch.stack push (by rw [sp]; decide) (by rw [p.depth]; decide)
  exact first.join (scratchSession (h.checked signals) h.caller h.enter.bank
    (by rw [pushAddr,sp]; decide) (by rw [sp]; decide) io e)

end Dispatch

end JobChannel.Controller
