import Kernel.Proofs.HighCertKernel
import Kernel.Proofs.NetRunProtection

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.HighCert
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b a c : PlatformState} {k : Nat} {o : StepObs} {D : Addr → Prop} {J : Addr → UInt8 → Prop}

theorem Witness.protectedDirect {x : View} {pc : Addr} {op : Form}
    (hb : Booted pin w e b) (atK : traceWith e sig b k = a) (edge : Edge e sig k a c o)
    (wit : Witness D J w e sig k a c o x pc op) (site : SlotModel.Site pc op) :
    Kernel.Proofs.Checked.Transport.protectedStep e (raiseSignal (sig k) a) := by
  have rip : a.cpu.RIP = pc := wit.same.pc.trans wit.ip
  have here : SlotModel.Site a.cpu.RIP op := by rw [rip]; exact site
  have guard := (site.stable wit.same.direct wit.guard).1
  obtain ⟨_,_,edge',tracked,_,_,_,bus⟩ :=
    SlotModel.ordinary (sig := sig) (i := k) wit.ready.toReady wit.clear here guard
  obtain ⟨rfl,rfl⟩ := PlatformStepResult.next.inj (edge'.symm.trans edge)
  exact (Direct.NetRun.kernel_guard hb atK edge
    (.inr ⟨op,wit.ready.toReady,wit.segments,wit.clear,here,guard,tracked,bus⟩)).1

end Kernel.Proofs.Direct.SlotModel.HighCert
