import Kernel.Proofs.RunGuardPhysicalTeardownAfter
import Kernel.Proofs.RunGuardPhysicalTeardownRegister
import Kernel.Proofs.RunServiceTrigger

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardPhysicalTeardown
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Proofs.Checked.Ena
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open EgressRun RunService
open SlotModel.NetRun
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y : PlatformState} {k j h r p : Nat} {o : StepObs}
  {f : ByteArray} {live : List RxCompletion}

theorem After.poll (a : After w e sig b k x) (hb : Booted pin w e b)
    (path : Span e sig (Admin.X.PollTick w e sig) k x j y) : After w e sig b j y :=
  a.guarded hb (path.map fun _ _ _ _ edge s => pollGuard hb.1 edge s)

open Direct.NetRun.DenialVisit (AdminCut)
variable {A : Prop} {cmd : DestroyCommand} {l : Nat}

theorem Track.afterBell (old : Track A w e sig b j p f k x)
    (previous : cmd = .cq → PastSq e sig b j k)
    (cut : AdminCut w e sig b cmd r live k x)
    (data : Direct.NetRun.Destroy.Bytes cmd x.cpu.external)
    (tail : (NicBar.Source.reg 0).value (view x) = BitVec.ofNat 32 (cmd.index+1))
    (result : NicBar.KernelResult w e sig 0x209e16 Reg.aqDb 0 k x l y)
    (command : ∃ i, k ≤ i ∧ l = i+1 ∧ Tx.destroyCommand KernelLinkMap.pinned
      (traceWith e sig b) (obsWith e sig b) i cmd.index)
    (hist : DmaRun.History (traceWith e sig b) (obsWith e sig b) l)
    (head : x.nic.dev.adminHead ≤ y.nic.dev.adminHead)
    (active : Active e sig b r live l y) : After w e sig b l y := by
  obtain ⟨next,down,past⟩ := old.issued previous cut.boot cut.idle cut.pending data tail result command
  have bound : 11 ≤ x.nic.dev.adminHead := by rw [← old.actual]; exact cut.idle.head
  obtain ⟨_,receiver⟩ := next.receiver
  exact ⟨⟨active.scheduled.offline down receiver,hist,Nat.le_trans bound head⟩,
    down,j,p,f,next,past⟩

end Kernel.Proofs.Direct.RunGuardPhysicalTeardown
