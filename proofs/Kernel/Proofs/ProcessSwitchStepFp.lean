import Kernel.Proofs.ProcessSwitchInteger
import Kernel.Proofs.ProcessSwitchPeerFx
import Kernel.Proofs.ProcessSwitchControlFp
import Kernel.Proofs.HighCertKernel
import Kernel.Proofs.HighCertTrapSecure

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open ProcessSwitch (Simd)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 440000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k l : Nat}
  {a b c x : PlatformState} {o : StepObs} {i : Fin 16}
  {D : Addr → Prop} {J : Addr → UInt8 → Prop}

namespace SlotModel

theorem KernelChecked.simd (h : KernelChecked w e sig k b c o) : Simd b c := by
  rcases h with p | ⟨_,r⟩
  · exact .ofVectorFp p.vectorFp
  exact .ofVectorFp r.vectorFp

theorem Trap.Checked.simd (h : Trap.Checked w e sig k b c o) : Simd b c := by
  rcases h with p | ⟨_,r⟩
  · exact .ofVectorFp p.vectorFp
  exact .ofVectorFp r.vectorFp

theorem HighCert.KernelTrace.simd (h : HighCert.KernelTrace D J w e sig k b c o) : Simd b c := by
  cases h with
  | issue step => exact .ofVectorFp step.vectorFp
  | pause step => exact .ofVectorFp step.slot.vectorFp

theorem HighCert.TrapSecure.simd (h : HighCert.TrapSecure D J w e sig k b c o) : Simd b c := by
  cases h with
  | issue step _ => exact .ofVectorFp step.vectorFp
  | pause step => exact .ofVectorFp step.vectorFp

end SlotModel

namespace ProcessSwitch

theorem AfterFx.StartDetail.simd (h : AfterFx.StartDetail w e sig k b c o)
    (edge : Edge e sig k b c o) : Simd b c := by
  cases h.instruction with
  | kernel step => exact step.simd
  | base step loc => exact .ofVectorFp (step.baseVectorFp loc edge)
  | null step loc => exact .ofVectorFp (step.nullVectorFp loc edge)
  | switched step => exact .ofVectorFp (step.vectorFp edge)

theorem SavedFrom.saved {m : Ram} (h : SavedFrom w e sig i k b m) (prev : Simd x b) :
    SavedSimd i x m := by
  obtain ⟨j,z,path,save⟩ := h
  have atSave := path.fold (fun _ t => Simd x t) prev
    fun _ _ _ _ old _ tick => old.trans tick.simd
  exact ⟨fun g => (save.xmm g).trans (atSave.xmm g),save.mxcsr.trans atSave.mxcsr⟩

theorem LoadedSimd.restored (h : LoadedSimd w e sig i b l c)
    (old : SavedSimd i x b.cpu.external) : Simd x c := by
  obtain ⟨_,_,restored,tail⟩ := h
  exact tail.fold (fun _ t => Simd x t) (restored x old)
    fun _ _ _ _ prev edge tick => prev.trans (tick.simd edge)

end ProcessSwitch
end Kernel.Proofs.Direct
