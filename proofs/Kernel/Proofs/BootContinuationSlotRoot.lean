import Kernel.Proofs.BootContinuationHigh
import Kernel.Proofs.BootContinuationSlotDoorbell
import Kernel.Proofs.NicBarSlotPlan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1050000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k : Nat}
  {b c : PlatformState} {o : StepObs} {op : Form} {pc next : Addr}
  {D : Addr → Prop} {off : Nat} {src : BitVec 3}

theorem BootPair.ModelReplay.slotHighRoot (ready : SlotModel.Ready w e b)
    (clear : ¬ Resume.Pending (raiseSignal (sig k) b))
    (hm : restricted w b.cpu.external) (root : SlotModel.HighRoot b.cpu.external b.cpu.CR3)
    (site : SlotModel.HighCert.Site D pc op) (locality : HighCert.LocalPresent op)
    (ip : b.cpu.RIP = pc) (guard : op.guard (view b)) : BootPair.ModelReplay w e sig k b := by
  intro s source start model J x ctx
  let a := raiseSignal (sig k) b
  letI : Bindings := bindAt e a
  have pre := ready.raise (sig k)
  obtain ⟨_,_,_,_,mem,rip,_,cr3,_⟩ := raised_fields (sig k) b
  have mapped : SlotModel.HighRoot a.cpu.external a.cpu.CR3 := by
    rw [show a.cpu.external = b.cpu.external from mem,show a.cpu.CR3 = b.cpu.CR3 from cr3]
    exact root
  have cpu : SlotModel.HighCert.Input (input e a) :=
    ⟨pre.cpuInput clear,mapped,pre.core.mapping.boot⟩
  obtain ⟨_,_,xs⟩ := BootPair.slotHighReexec ready.world (mem.symm ▸ hm) cpu pre.vmx site locality
    (rip.trans ip) (by rw [view_raise]; exact guard)
  exact BootPair.ModelReplay.reexec xs ctx

theorem NicBar.SlotRetirement.modelReplay
    (h : NicBar.SlotRetirement w e sig next off src k b c o) :
    BootPair.ModelReplay w e sig k b := by
  obtain ⟨_,_,site,ip,base⟩ := h.site
  exact BootPair.ModelReplay.slotDoorbell h.before.live h.clear h.before.maps h.before.mem
    site ip base

end Kernel.Proofs.Direct
