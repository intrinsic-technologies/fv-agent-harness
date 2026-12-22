import Kernel.Proofs.FlowCertTransportEarlyDrain

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun.Early
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Registry
open EntryRestore.Handoff (StringStep)
open Kernel.Proofs.Checked.Ena NicBar NicBar.Drain
open EntryRestore.Nic.Link (counter)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 600000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y z d c a b₀ : PlatformState} {i j k l t u h n : Nat}

variable {p pc more stop : Addr} {op : UInt8} {up : Bool} {start : Nat}

variable {down next exit test : Addr} {old : Fin 32} {dst : BitVec 3}

theorem drainAfterKept (code : Drain.Loop p stop down next op old)
    (sites : Ack.Code stop exit old (counter op) dst) (check : AckCheck exit test down next)
    (he : EnvValid c6iMetalLayout e)
    (pre : Drain.Start w e sig b start p op old h up i x) (bound : h+32 < 0xffffffff)
    (scan : Finished w e sig b start stop op 16 h i x k z) :
    Resume.Plan e sig (Kept (NicAdmin.ReadCheck w e sig)) k z
      (Drain.Round w e sig b start down next op h i x) := by
  obtain ⟨q,level,lo,hi,count,saved,same⟩ := scan.head
  have prev : z.cpu.GPR[old].toNat = h :=
    (congrArg BitVec.toNat (scan.keep _ old.isLt code.keep)).trans pre.oldHead
  have bar := (scan.keep 14 (by decide) (by rcases code.which with rfl|rfl <;> decide)).trans pre.bar
  have room : q+16 < 0xffffffff := by omega
  apply (ackPlanKept sites (sig := sig) (i := k) he scan.ready scan.pc prev count scan.status lo room bar).bind
  intro l a sent
  have active : z.nic.dev.resetting = false :=
    (congrArg Ena.Device.resetting scan.same).trans pre.active
  have group : z.nic.dev.ctrl.groups = x.nic.dev.ctrl.groups :=
    congrArg (fun dev => dev.ctrl.groups) scan.same
  have off : z.nic.dev.ctrl.disabled = x.nic.dev.ctrl.disabled :=
    congrArg (fun dev => dev.ctrl.disabled) scan.same
  have out := sent.complete sites saved active (by rw [group,off]; exact pre.groups)
    (scan.credits.trans pre.settled.paid) room
  have free : 5 ∉ [(Ack.srcReg dst).val] := by
    have := sites.dstReg
    simp
    omega
  have bp := (out.keep 5 (by decide) free).trans
    ((scan.keep 5 (by decide) (by rcases code.which with rfl|rfl <;> decide)).trans pre.bp)
  have st : a.cpu.GPR[2] = 1 ∨ a.cpu.GPR[2] = 2 := by rw [out.status]; exact scan.status
  apply (ackDecisionKept check (i := l) (sig := sig) he out.ready out.pc bp st).weaken
  intro j y jump
  exact code.finish pre scan.toScan lo hi count saved same sites out jump

theorem drainRoundKept (code : Drain.Loop p stop down next op old)
    (sites : Ack.Code stop exit old (counter op) dst) (check : AckCheck exit test down next)
    (he : EnvValid c6iMetalLayout e)
    (pre : Drain.Start w e sig b start p op old h up i x) (bound : h+32 < 0xffffffff) :
    Resume.Plan e sig (Kept (NicAdmin.ReadCheck w e sig)) i x
      (Drain.Round w e sig b start down next op h i x) := by
  obtain ⟨_,_,body,budget⟩ := code.scan
  apply (drainPlanKept body budget he 16 (by decide) (by decide) (by omega) pre.entry).bind
  intro k z scan
  exact drainAfterKept code sites check he pre bound scan

end Kernel.Proofs.Direct.NetRun.Early
