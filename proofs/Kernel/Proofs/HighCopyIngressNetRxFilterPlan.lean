import Kernel.Proofs.HighCopyIngressNetRxFilterTick
import Kernel.Proofs.HighCopyIngressNetRxFilterCall

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NetRow
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Proofs.Checked.Ena
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.PacketFilter
open Kernel.Proofs.Direct.IngressFilter (Installed callPCs callCost callSize ScheduledExit)
open Kernel.Proofs.Direct.IngressFilter.Timed (Cursor fullCall)
open Kernel.Proofs.Direct.RunService (Reading Payload Held)
open Kernel.Proofs.Direct.SlotModel.NetRun.Rx (FilterStart)
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 450000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a : PlatformState} {i h : Nat} {u v : View}
  {pkt : RxCompletion} {live : List RxCompletion} {f : ByteArray}

theorem rxFilterPlan (handler : KernelHandler w e sig)
    (start : FilterStart pkt u v) (mt : Matches v (view a))
    (ready : HighCert.Ready w e a) (state : KernelState a)
    (config : Installed a.cpu.external (effectiveCfg pin w.deviceMac))
    (inv : Reading e sig b h pkt live i a)
    (pay : Payload a.cpu.external pkt.id pkt.metadata.offset.toNat f) (size : f.size = pkt.len) :
    Resume.PlanCost e sig (RxFilterTick w e sig b i a h pkt live f) (callCost f.size) i a
      (fun j c => Reading e sig b h pkt live j c ∧ Frame (Held pkt) a.cpu.external c.cpu.external ∧
        ScheduledExit (effectiveCfg pin w.deviceMac) f w e a c) := by
  have entry := start.actual mt ready state config inv
  have packet : RunService.Packet (RunService.Origin e sig b i) a.cpu.external pkt := by
    obtain ⟨_,run⟩ := inv
    exact run.ring.current.2
  have fit := packet.fits
  have data : (view a).regs[6] = RunService.source pkt := by rw [mt.regs,start.data]
  have len : (view a).regs[2].toNat = f.size := by
    rw [mt.regs,start.len,size]
    exact addr_nat (by omega)
  rw [← size] at fit
  have code := Direct.IngressFilter.Timed.fullCall (x := view a) pay packet.small fit config ready.present
    entry.ip data entry.config len entry.stack entry.ret
  have init : RxFilterCursor w e sig b i a h pkt live f (callPCs f.size) i a :=
    ⟨entry,⟨[],rfl⟩,Direct.IngressFilter.Timed.Cursor.beginCall ready state inv code,
      .initial inv pay size⟩
  rw [← callSize]
  refine .segment (Inv := RxFilterCursor w e sig b i a h pkt live f)
    (G := Resume.Eligible sig) (Next := RxFilterNext) (Done := fun ps => ps = [])
    init rxFilterNormal (rxFilterPauses handler) List.length ?_ ?_ ?_
  · rintro _ _ ⟨_,rfl⟩
    rfl
  · rintro _ rfl
    rfl
  · rintro _ _ _ rfl cur
    exact ⟨cur.run.inv,cur.run.held,cur.run.erase.finish⟩

end Kernel.Proofs.Direct.SlotModel.NetRow
