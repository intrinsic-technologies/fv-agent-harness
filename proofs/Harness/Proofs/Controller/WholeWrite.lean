import Harness.Proofs.Controller.ToolPipe
import Harness.Proofs.Controller.FlushPossible
import Harness.Proofs.Controller.ReadWitness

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

theorem signalEq (eq : rs.map Signal.outcome = extra.map Signal.outcome) : rs = extra := by
  induction rs generalizing extra with
  | nil => simpa using eq.symm
  | cons head rest ih =>
    cases extra with
    | nil => contradiction
    | cons x xs =>
      obtain ⟨same,more⟩ := List.cons.inj eq
      have val : head = x := by
        cases head <;> cases x <;> simp [Signal.outcome,BitVec.toInt_inj] at same ⊢
        exact same
      rw [val,ih more]

theorem blockHeader (frame : Harness.Frame) :
    Outbox.blocksFor frame.header = [.reply 5] := by
  have len : frame.header.length = 5 := rfl
  have live : frame.header ≠ [] := by simp [Harness.Frame.header]
  have count : Harness.count frame.header = 5 := by rw [Harness.count,len]; rfl
  rw [Outbox.nextBlock live,count,List.drop_of_length_le (Nat.le_of_eq len)]
  have eq : Outbox.blocksFor [] = [] := by rw [Outbox.blocksFor,splitRecord,dite_eq_left rfl]; rfl
  rw [eq]; rfl

def allWrites (frame : Harness.Frame) := Outbox.blocksFor frame.header ++ Outbox.blocksFor frame.body

theorem wholeHeader (frame : Harness.Frame) :
    Harness.transfer frame.header ((allWrites frame).map Signal.outcome) =
      ⟨frame.header,[],.complete,(Outbox.blocksFor frame.body).map Signal.outcome⟩ := by
  rw [allWrites,blockHeader]
  exact single frame.header _ (by decide : 0 < 5 ∧ 5 ≤ 4096)

theorem wholeSend (frame : Harness.Frame) :
    Harness.send frame ((allWrites frame).map Signal.outcome) =
      ⟨frame.bytes,[],.complete,[]⟩ := by
  have full := wholeBlocks (splitRecord frame.body) (pieces frame.body).2
  rw [(pieces frame.body).1] at full
  simp only [Harness.send,wholeHeader,↓reduceIte]
  rw [show Outbox.blocksFor frame.body = copyBlocks (splitRecord frame.body) from rfl,full]
  rfl

theorem writeRing {pipe : Harness.Pipe} {f : Harness.Isolation.Flow} {slot : Nat}
    (lane : Outbox.Lane pipe f slot) (inv : Invocation img p q i j [] pipe x data)
    (sp : Window.Span pages x.toNat data.length) (ok : Outbox.Drainable f c sent)
    (size : rs = Outbox.blocksFor data ++ extra) :
    ∃ z c', Session q pipe x q [] data rs z ∧ Outbox.Flush q pipe f q rs z.state z.unused
      z.returned c c' ∧ Outbox.Drainable f c' (sent ++ z.sent) := by
  have run := (inv.checked rs).plain
  obtain ⟨z,e⟩ := session run inv.caller (by rw [List.length_nil,Nat.zero_add]; exact sp)
    (by intro bad; rw [lane.writes] at bad; contradiction)
  obtain ⟨last,path,post⟩ := Outbox.possible lane run inv.caller e
    (seen := sent) (c := c) (by rw [List.append_nil]; exact ok) size
  exact ⟨z,last,e,path,post⟩

end JobChannel.Controller.Slot2
