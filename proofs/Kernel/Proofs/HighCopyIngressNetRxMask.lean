import Kernel.Proofs.HighCopyIngressNetRxReplay
import Kernel.Proofs.HighCopyIngressNetRxFilterPlan
import Kernel.Proofs.HighCopyIngressNetRxAccept
import Kernel.Proofs.SysCallTxCompleteReady
import Kernel.Proofs.PlanHistory

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NetRow
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Proofs.Checked.Ena
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.PacketFilter
open Kernel.Proofs.Direct.IngressFilter (Installed callCost ScheduledExit maskAt)
open Kernel.Proofs.Direct.RunService (Reading Payload Held)
open Kernel.Proofs.Direct.SlotModel.NetRun.Rx (FilterStart Masked again)
open Kernel.Proofs.Direct.NetRun.DenialVisit (Widen)
open Kernel.Proofs.Registry.PC.PhysicalJournal.Checked.SlotModel.NetRun.Rx (mask discard)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c : PlatformState} {i j h n : Nat} {x y z : View} {Q : View → Prop}
  {pkt : RxCompletion} {live : List RxCompletion} {f : ByteArray}

abbrev RxLeaf := Direct.NetRun.DenialVisit.Leaf Registry.PC.Journal.kept

structure RxLeafExit (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (h : Nat) (pkt : RxCompletion) (live : List RxCompletion)
    (a : PlatformState) (Q : View → Prop) (j : Nat) (c : PlatformState) : Prop where
  ready : HighCert.Ready w e c
  kernel : KernelState c
  kept : Kept a c
  data : DataKept a c
  reading : Reading e sig b h pkt live j c
  held : Frame (Held pkt) a.cpu.external c.cpu.external
  result : ∃ z, Q z ∧ Matches z (view c)

theorem rxFollowReading (handler : KernelHandler w e sig) (ready : HighCert.Ready w e a)
    (state : KernelState a) (inv : Reading e sig b h pkt live i a)
    (cert : Registry.PC.PhysicalJournal.Cert n x Q) (mt : Matches x (view a)) :
    Resume.PlanCost e sig (RxLeaf w e sig) n i a
      (RxLeafExit w e sig b h pkt live a Q) := by
  have plan := Registry.PC.Avoid.followOther (i := i)
    (Widen.input (fun _ hp => Registry.PC.Journal.kept_input hp))
    handler ready.toReady state cert mt
  refine plan.history.weaken ?_
  rintro j c ⟨path,_,rd,kd,kp,dk,_,result⟩
  have after := NetRun.TxComplete.readyAfter ready rd kp
    (path.map fun _ _ _ _ _ s => s.1.1.kernel)
  obtain ⟨head,held⟩ := inv.through (path.map fun _ _ _ _ _ s =>
    let cpu := (Direct.NetRun.DenialVisit.Leaf.checked (b := b) ready.world s).2
    cpu.cpu.preserves cpu.empty cpu.register)
  exact ⟨after,kd,kp,dk,head,held pkt List.mem_cons_self,result⟩

def RxDecisionTick (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (i : Nat) (a : PlatformState) (h : Nat)
    (pkt : RxCompletion) (live : List RxCompletion) (f : ByteArray) : Check :=
  fun k u v o => RxFilterTick w e sig b i a h pkt live f k u v o ∨ RxLeaf w e sig k u v o

theorem rxFilterMaskPlan (handler : KernelHandler w e sig)
    (start : FilterStart pkt x y) (mt : Matches y (view a))
    (ready : HighCert.Ready w e a) (state : KernelState a)
    (config : Installed a.cpu.external (effectiveCfg pin w.deviceMac))
    (inv : Reading e sig b h pkt live i a)
    (pay : Payload a.cpu.external pkt.id pkt.metadata.offset.toNat f) (size : f.size = pkt.len) :
    Resume.PlanCost e sig (RxDecisionTick w e sig b i a h pkt live f) (callCost f.size + 3) i a
      (fun l d => ∃ j c, Reading e sig b h pkt live j c ∧
        Frame (Held pkt) a.cpu.external c.cpu.external ∧
        ScheduledExit (effectiveCfg pin w.deviceMac) f w e a c ∧
        RxLeafExit w e sig b h pkt live c (Masked (view c)) l d) := by
  have run := rxFilterPlan handler start mt ready state config inv pay size
  refine (run.map (Q := RxDecisionTick w e sig b i a h pkt live f)
    fun _ _ _ _ _ s => .inl s).bind (m := 3) ?_
  rintro j c ⟨head,held,out⟩
  have test := rxFollowReading handler out.ready out.state head (mask out.result.pc) (.refl _)
  exact (test.map (Q := RxDecisionTick w e sig b i a h pkt live f)
    fun _ _ _ _ _ s => .inr s).weaken fun post => ⟨j,c,head,held,out,post⟩

theorem rxDiscardPlan (handler : KernelHandler w e sig) (ready : HighCert.Ready w e c)
    (state : KernelState c) (inv : Reading e sig b h pkt live j c)
    (test : Masked x y) (mt : Matches y (view c)) (drop : maskAt x = 0) :
    Resume.PlanCost e sig (RxLeaf w e sig) 1 j c
      (RxLeafExit w e sig b h pkt live c (fun z => z.pc = 0x209817 ∧ z.regs[0] = again ∧
        z.regs[15] = 0 ∧ KeepsRegs [0,15] x.regs z.regs ∧ z.ram = x.ram)) :=
  rxFollowReading handler ready state inv (discard test drop) mt

end Kernel.Proofs.Direct.SlotModel.NetRow
