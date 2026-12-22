import Kernel.Proofs.DmaRunDestroy
import Kernel.Proofs.NicBarSlotPlan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.DmaRun
open X86 X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Proofs.Checked.Ena
open NetRun.Destroy (Pending NoUserReply)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 700000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b : PlatformState}
  {k : Nat} {c : DestroyCommand} {off : Nat} {src : BitVec 3} {next : Addr}

theorem History.destroy_slot (h : History (traceWith e sig b) (obsWith e sig b) k)
    (hb : Booted pin w e b)
    (slot : NicBar.SlotRetirement w e sig 0x209e16 Reg.aqDb 0 k
      (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k))
    (ip : (traceWith e sig b k).cpu.RIP = 0x209e14)
    (tail : (NicBar.Source.reg 0).value (view (traceWith e sig b k)) = BitVec.ofNat 32 (c.index + 1))
    (down : ramReadU32 (traceWith e sig b k).cpu.external 0x62a9d8 = 0)
    (none : (traceWith e sig b k).nic.dev.ctrl.adminTail = none)
    (ready : Pending c (post (traceWith e sig b k).nic.dev c))
    (data : NetRun.Destroy.Bytes c (traceWith e sig b k).cpu.external)
    (prior : NoUserReply (traceWith e sig b) (obsWith e sig b) k)
    (current : let x := traceWith e sig b k
               LivePoll x.nic.cfg x.nic.dev x.cpu.external) :
    Tx.destroyCommand KernelLinkMap.pinned (traceWith e sig b) (obsWith e sig b) k c.index ∧
    History (traceWith e sig b) (obsWith e sig b) (k+1) ∧
    (traceWith e sig b k).nic.dev.adminHead ≤ (traceWith e sig b (k+1)).nic.dev.adminHead := by
  obtain ⟨t,issue,_⟩ := slot.bus
  have cpu := Option.some.inj (issue.step.ram.symm.trans slot.ram)
  rw [tail] at cpu
  exact h.destroy hb issue.step slot.before.live.precise.ready.events ip
    (slot.before.live.atTime (traceWith e sig b k).tsc).priv down none ready data cpu prior current

end Kernel.Proofs.Direct.DmaRun
