import Harness.Proofs.Controller.TurnLoop
import Harness.Proofs.Controller.BadTotal
import Harness.Proofs.Controller.ParseSource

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

theorem controllerCode (ed : Edition) : ControllerCode (Built.image ed) ed :=
  ⟨Built.text ed,driver ed,Built.parser ed,Built.utf ed⟩

theorem firstSending (main : Main (Built.image ed) (start a (Built.image ed) ed seed) p ed (owner ed))
    (send : FirstSend (Built.image ed) p q ed (owner ed) [returnPc]) :
    Sending (Built.image ed) ed (owner ed) p q (Harness.prior []) (Dispatch.initialLeft (owner ed))
      (Dispatch.transcript (owner ed) []) := by
  have file := Built.file ed
  have all := installed a seed file
  have init : Storage (start a (Built.image ed) ed seed) :=
    ⟨fun _ _ lo hi => all.dataAt lo hi,all.arena⟩
  have sp : stackPtr q = driveSP := by
    apply BitVec.eq_of_toNat_eq
    have depth := send.depth
    rw [main.sp] at depth
    have val : driveSP.toNat + 72 = mainSP.toNat := by decide
    omega
  have old := send.saved
  rw [sp] at old
  have constants := ((literals a ed seed).later main.change (by decide)).later send.delta
    (Nat.le_refl _)
  refine ⟨send.ready,⟨old,send.prompt,constants,.empty send.seen⟩,
    (init.move main.change).move send.delta,sp,mainBase _ (send.bp.trans sp),send.turn,?_⟩
  rw [Dispatch.transcript,List.flatMap_nil,List.append_nil]; exact send.keep

end JobChannel.Controller.Slot2
