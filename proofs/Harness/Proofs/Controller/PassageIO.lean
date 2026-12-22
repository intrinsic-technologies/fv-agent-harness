import Harness.Proofs.Controller.PassageCycle
import Harness.Proofs.Controller.WholeCommand
import Harness.Proofs.Controller.JobTrace

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 950000
namespace JobChannel.Controller.Slot2
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Kernel.Spec.Layout
open JobChannel.Startup.RingThree JobChannel.Startup.Window JobChannel.Startup.Virtual
open X86.Machine.Bindings.PhysicalAccess
open scoped JobChannel.Broker.Linked.Binary.Slot3
variable {a : Home} {live : Present} {m : Slot a live}
  {s t u origin : Cpu a live} {img : ByteArray} {i j n : Nat} {x v : Word} {b d : Bytes}

open JobChannel.Broker
open _root_.JobChannel.Harness.Traffic.Atomic
open Dispatch Writing Parsing
variable {p q w y r : Cpu a pages} {k turn idx pos seen : Nat} {ed : Edition}
  {call : Harness.Call} {data sent : Bytes} {rs extra : List Signal}
  {c c' : Harness.Traffic.Channel} {z : Stop (Slot a pages)}
variable {seed : Ram} {net results : Bytes} {last : Ports}
variable {p₀ p₁ p₂ p₃ p₄ : Cpu a pages} {r₀ r₁ r₂ final : Ports} {requests commands : Bytes}
  {cfg : Harness.Config} {stream rest unread : Bytes} {keys : List Bytes}
  {items : List Harness.Item} {history records : List Harness.Record} {frame : Harness.Frame}
  {pipe : Harness.Pipe} {f : Harness.Isolation.Flow} {slot fuel : Nat} {plan : Harness.Plan}
  {work : Harness.Work} {record : Harness.Record}

def Queued (raw : Bytes) (q : Harness.Traffic.Channel) : Prop :=
  ∃ r seen, Vacant r ∧ q = state r raw seen

structure AvailableIO (r : Ports) (requests commands net results : Bytes) : Prop where
  request : Outbox.Drainable .request r.request requests
  command : Outbox.Drainable .command r.command commands
  ready : Outbox.Ready commands r.command
  reply : Queued net r.reply
  result : Queued results r.result

theorem availableIO (net results : Bytes) :
    AvailableIO (Ports.initial net results []) [] [] net results :=
  ⟨Outbox.start _,Outbox.start _,Outbox.initial,⟨_,[],vacant,rfl⟩,⟨_,[],vacant,rfl⟩⟩

theorem fullTransfer (data : Bytes) :
    Harness.transfer data ((Outbox.blocksFor data).map Signal.outcome) =
      ⟨data,[],.complete,[]⟩ := by
  have h := wholeBlocks (splitRecord data) (pieces data).2
  rw [(pieces data).1] at h
  exact h

theorem fullRead (lane : Inbox.Lane pipe f slot)
    (inv : Invocation img p q i j [] pipe x data) (sp : stackPtr p = driveSP)
    (lo : 0x100002000 ≤ x.toNat) (hi : x.toNat+data.length ≤ 0x100348000)
    (input : Queued (data ++ rest) c) :
    ∃ z c', Session q pipe x q [] data (Outbox.blocksFor data) z ∧
      Inbox.Pull q pipe f q (Outbox.blocksFor data) z.state [] true c c' ∧
      CoreTransfer.Returned q z.state 0 ∧ Resident z.state.external x data ∧ Queued rest c' := by
  have stack : stackPtr q = driveSP - 8 := by rw [inv.call.sp,pushAddr,sp]
  have run := (inv.checked (Outbox.blocksFor data)).plain
  obtain ⟨z,e⟩ := session run inv.caller
    (by rw [List.length_nil,Nat.zero_add]; exact lowSpan (by omega) hi)
    (by rw [List.length_nil,Nat.zero_add]; exact fun _ => inputSeparated stack lo hi)
  have fit : Inbox.Fits q x (([] : Bytes).length + data.length) := by
    have high : 0x100348000 ≤ (driveSP - 16).toNat := by decide
    exact ⟨stack,by rw [List.length_nil,Nat.zero_add]; omega⟩
  obtain ⟨ring,past,empty,rfl⟩ := input
  obtain ⟨r,ok,pull⟩ := Inbox.supply lane run inv.caller fit e empty rest past
  have agree := inv.admits e
  rw [fullTransfer] at agree
  have done_ : z.returned = true := agree.endState.1
  have used : z.unused = [] := signalEq (extra := []) agree.unused
  have pending : z.pending = [] := agree.pending
  have sent : z.sent = data := agree.sent
  rw [done_,used,pending,List.nil_append,List.append_nil] at pull
  exact ⟨z,_,e,pull,agree.endState.2,by rw [←sent]; exact agree.bytes,_,_,ok,rfl⟩

end JobChannel.Controller.Slot2
