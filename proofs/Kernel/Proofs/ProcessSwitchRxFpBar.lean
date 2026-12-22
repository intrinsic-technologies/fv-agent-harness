import Kernel.Proofs.NicBarSlotKernel
import Kernel.Proofs.ProcessSwitchStepFp

namespace Kernel.Proofs.Direct.NicBar
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Machine.Hardware Kernel.Proofs.Direct.Schedule.SlotMem SlotModel.LeafMem
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 650000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k : Nat}
  {a c : PlatformState} {o : StepObs}

private theorem storeFields {signal : Option AsyncSignal} {len : Nat}
    (book : residue c.cpu = record len .store (fun _ => false)
      (eraseBus (input e (raiseSignal signal a)))) : VectorFpRegsEq c.cpu a.cpu := by
  have fp := record_fp len .store (fun _ => false)
    (eraseBus (input e (raiseSignal signal a))) a.cpu.external
  rw [← book] at fp
  rcases signal with _ | (_ | _) <;> exact fp

variable [Kernel.Proofs.NetworkConfig]

theorem KernelChecked.simd (h : KernelChecked w e sig k a c o) : ProcessSwitch.Simd a c := by
  rcases h with irq | ⟨next,_,_,done⟩
  · exact .ofVectorFp irq.vectorFp
  let x := raiseSignal (sig k) a
  letI : Bindings := bindAt e x
  have ready := done.before.raise (sig k)
  obtain ⟨pc,r,site,ip,reg⟩ := done.site
  obtain ⟨v,hv,bk,_⟩ := site.raw (ready.live.cpuInput done.clear) ready.maps.mapping ready.mem
    ((raised_fields (sig k) a).2.2.2.2.2.1.trans ip) (by
      change (view (raiseSignal (sig k) a)).reg r = _
      rw [view_raise]
      exact reg)
  obtain ⟨t,issue,rfl,_⟩ := done.bus
  have eq := RunSecurity.bus_unique issue.step (show BusStep e x v from hv)
  subst v
  apply ProcessSwitch.Simd.ofVectorFp
  apply storeFields (e := e) (signal := sig k) (len := next.toNat - pc.toNat)
  exact bk

end Kernel.Proofs.Direct.NicBar
