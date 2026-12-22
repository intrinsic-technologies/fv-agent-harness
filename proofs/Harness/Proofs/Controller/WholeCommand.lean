import Harness.Proofs.Controller.WholeWrite
import Harness.Proofs.Controller.PassageCycle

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

theorem argumentSpan (h : Entry p idx pos seen (.call call)) :
    Window.Span pages (argPtr pos call).toNat call.args.length := by
  have range : InData (argPtr pos call) call.args.length := InData.reply h.record.fits
  exact lowSpan (Nat.le_trans (by decide) range.low) (Nat.le_trans range.high (by decide))

theorem toolRun (atRow : At img p 0x2c0 driveSP) (f : Program img ed)
    (q : Index p n turn idx) (h : Entry p idx pos seen (.call call))
    (ok : Outbox.Drainable .command c sent) :
    ∃ w c', ToolTrace p (allWrites call.frame) w [] true c c' ∧
      Outbox.Drainable .command c' (sent ++ call.frame.bytes) ∧
      ∀ r : Ports, r.command = c → Reaches p r w {r with command := c'} := by
  obtain ⟨t,b,offer,qt,ht⟩ := firstOffer atRow f q h
  obtain ⟨m,c₀,e,first,started⟩ := writeRing (rs := allWrites call.frame)
    (extra := Outbox.blocksFor call.args) .command offer.inv headerSpan ok rfl
  have agree := offer.inv.admits e
  have fin := agree.endState
  have rest := agree.unused
  have count := agree.sent
  rw [wholeHeader] at fin rest count
  have more : m.unused = Outbox.blocksFor call.args := signalEq rest
  have ret := offer.afterWrite e fin.2
  obtain ⟨u,y,next,_⟩ := argumentOffer ret.point f (ret.index qt) (ret.command ht) ret.rc
  obtain ⟨z,c',body,second,last⟩ := writeRing (rs := m.unused) (extra := []) .command
    next.inv (argumentSpan h) started (by rw [List.append_nil,more])
  have res := next.inv.admits body
  have full := wholeBlocks (splitRecord call.args) (pieces call.args).2
  rw [(pieces call.args).1] at full
  have val : Harness.transfer call.args (m.unused.map Signal.outcome) =
      ⟨call.args,[],.complete,[]⟩ := by rw [more]; exact full
  rw [val] at res
  have done_ : z.returned = true := res.endState.1
  have used : z.unused = [] := signalEq (extra := []) res.unused
  rw [fin.1] at first
  rw [done_,used] at second
  rw [count,res.sent,List.append_assoc] at last
  refine ⟨_,_,.body offer.boundary first ret.rc next.boundary second,last,?_⟩
  intro ports eq
  subst c
  refine ⟨allWrites call.frame,fun tail => ?_⟩
  let between := ({ports with command := c₀} : Ports).load (m.unused ++ tail)
  have header : Passage b (ports.load (allWrites call.frame ++ tail)) m.state between :=
    .cycle offer.inv.enter.rip (.command offer.inv.args.fd (appendFlush first rfl tail))
  have payload : Passage y between z.state (({ports with command := c'} : Ports).load tail) :=
    .cycle next.inv.enter.rip (.command next.inv.args.fd (appendFlush second rfl tail))
  exact ((Passage.cpu offer.route).join header).join ((Passage.cpu next.route).join payload)

end JobChannel.Controller.Slot2
