import Kernel.Proofs.BootContinuationBar
import Kernel.Proofs.BootContinuationDma
import Kernel.Proofs.BootContinuationNic
import Kernel.Proofs.NicBarInit
import Kernel.Proofs.NicAdminLoadPlan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.Checked.Ena
open scoped X86.Machine.Hardware Kernel.Proofs.Direct.Service
openEnaInternals

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k : Nat}
  {b c model : PlatformState} {o : StepObs} {op : Form} {pc : Addr}

namespace BootPair

theorem DeviceIssue.dmaLoad (ready : CpuBoundary w e b) (clear : ¬ Resume.Pending b)
    (back : FlowCert.DmaBacked b.cpu.external) (site : NicAdmin.LoadSite pc op)
    (ip : b.cpu.RIP = pc) (guard : op.guard (view b)) :
    DeviceIssue w b (record op.bytes.length .load (fun _ => false)) := by
  intro _
  let sample := sampleAt (input e b) op.bytes.length b.tsc
  have noWrite : (op.eval (view b) sample).write = .none := by
    letI : Bindings := bindAt e b
    exact (site.checked (input e b) (ready.cpuInput clear) back (ip.symm ▸ site.bytes) guard sample).1
  refine ⟨op.eval (view b) sample,?_,?_⟩
  · rw [noWrite]
    trivial
  intro inst q h _
  obtain ⟨g,eq⟩ := site.stable h.viewEq guard
  have rip : q.RIP = pc := h.viewEq.pc.trans ip
  rw [← eq (h.dma ready.world) sample sample]
  exact (site.checked q h.cpu (h.dmaBacked back) (rip.symm ▸ site.bytes) g sample).2

theorem ModelReplay.dmaLoad (ready : CpuBoundary w e b)
    (clear : ¬ Resume.Pending (raiseSignal (sig k) b))
    (back : FlowCert.DmaBacked b.cpu.external) (site : NicAdmin.LoadSite pc op)
    (ip : b.cpu.RIP = pc) (guard : op.guard (view b)) : ModelReplay w e sig k b := by
  obtain ⟨_,_,_,_,mem,rip,_⟩ := raised_fields (sig k) b
  exact recorded (ready.raise _) clear (DeviceIssue.dmaLoad (ready.raise _) clear
    (mem.symm ▸ back) site (rip.trans ip) (by rw [view_raise]; exact guard))

end BootPair

theorem NicAdmin.LoadWitness.modelReplay (h : NicAdmin.LoadWitness w e sig pc op k b c o) :
    BootPair.ModelReplay w e sig k b :=
  BootPair.ModelReplay.dmaLoad h.before.cpu h.clear h.backed h.site h.ip h.guard

theorem NicAdmin.LoadCheck.modelReplay (h : NicAdmin.LoadCheck w e sig k b c o) :
    BootPair.ModelReplay w e sig k b := by
  rcases h with paused | ⟨_,_,step⟩
  · exact paused.quiet.modelReplay
  · exact step.modelReplay

theorem NicBar.Retirement.modelReplay {next : Addr} {off : Nat} {src : NicBar.Source}
    (h : NicBar.Retirement w e sig next off src k b c o) : BootPair.ModelReplay w e sig k b := by
  obtain ⟨_,_,_,site,ip,base⟩ := h.site
  exact BootPair.ModelReplay.barStore h.before.cpu h.clear h.before.root h.before.boot
    h.before.slots h.before.backed site ip base

theorem NicBar.Checked.modelReplay (h : NicBar.Checked w e sig k b c o) :
    BootPair.ModelReplay w e sig k b := by
  rcases h with paused | ⟨_,_,_,step⟩
  · exact paused.quiet.modelReplay
  · exact step.modelReplay

end Kernel.Proofs.Direct
