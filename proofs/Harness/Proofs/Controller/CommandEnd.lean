import Harness.Proofs.Controller.DispatchFail
import Harness.Proofs.Controller.SendFrame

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
  {batch todo xs : List Harness.Item} {records : List Harness.Record}
  {k1 k2 : List Bytes} {rc : Word}

open Writing
variable {pipe : Harness.Pipe} {signals : List Signal} {stop mid : Stop σ}
  {entryPc returnPc' : Nat} {stream : Bytes} {outcome : Harness.Transfer}
  {caller copy other : X86.State σ}

open Parsing

structure ReadStart (img : ByteArray) (s t : X86.State σ) (n turn idx : Nat) : Prop where
  point : At img t 0x391 driveSP
  memory : Scratch s t
  index : Index t n turn idx
  size : gpr t 12 = word (16*idx)

structure Delivery (img : ByteArray) (s a : X86.State σ) (n turn idx : Nat) (x : Word)
    (left right : Bytes) (stop : Stop σ) (out : Harness.Transfer) : Prop where
  sent : left ++ stop.sent = out.sent
  pending : stop.pending ++ right = out.pending
  rest : stop.unused.map Signal.outcome = out.rest
  endState : match out.status with
    | .waiting => stop.returned = false ∧ Request a .command x stop.state stop.sent stop.pending
    | .failed => stop.returned = true ∧ ∃ t, Exit img stop.state t 2
    | .complete => stop.returned = true ∧ ∃ t, Travel stop.state t ∧ ReadStart img s t n turn idx

theorem afterArguments (p : At img s 0x385 driveSP) (f : Driver img ed)
    (q : Index s n turn idx) (h : gpr s 12 = word (16*idx)) (m : Scratch origin s)
    (ret : gpr s 0 = 0) :
    ∃ t, CheckedTravel s t ∧ ReadStart img origin t n turn idx := by
  obtain ⟨a,pa,ea⟩ := at385 (p.start f.writers.drive)
  have path := p.read pa (by rw [ea]; rfl)
  obtain ⟨t,pt,go,mt,et,_⟩ := afterWrite path.last f false (by rw [ea]; exact ret) (by rw [ea]; rfl)
  have change := Scratch.still (mt.trans pa.mem)
  have qi := change.index q (by rw [et,ea]; rfl) (by rw [et,ea]; rfl) (by rw [et,ea]; rfl)
  exact ⟨t,path.route.join go,pt,m.join change,qi,by rw [et,ea]; exact h⟩

variable [StackModel σ]

theorem failedArguments (p : At img s 0x385 driveSP) (f : Driver img ed)
    (old : Saved s origin) (ret : gpr s 0 = 2) : ∃ t, Exit img s t 2 := by
  obtain ⟨a,pa,ea⟩ := at385 (p.start f.writers.drive)
  have path := p.read pa (by rw [ea]; rfl)
  obtain ⟨t,exit⟩ := writeFail path.last f (old.move path.delta) (by rw [ea]; exact ret)
    (by rw [ea]; rfl)
  exact ⟨t,exit.prepend path.route⟩

theorem failedHeader (p : At img s 0x35a driveSP) (f : Program img ed)
    (old : Saved s origin) (ret : gpr s 0 = 2) : ∃ t, Exit img s t 2 := by
  obtain ⟨a,pa,path,mem,_,ea,ca⟩ := afterHeader p f true ret
  obtain ⟨t,exit⟩ := writeFail pa f.toDriver ((Scratch.still mem).saved old) ea ca
  exact ⟨t,exit.prepend path⟩

end Dispatch

end JobChannel.Controller
