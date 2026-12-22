import Kernel.Proofs.UserCopyBoundedTrack
import Kernel.Proofs.HighCertKernelPlan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.Bounded.HighCert
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Direct.HighCert (Policy)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i n : Nat}
variable {b : PlatformState} {x : View}
variable {W D : Addr → Prop} {J : Addr → UInt8 → Prop} {Q : View → Prop} {I : Resume.Post}

def Stores (W : Addr → Prop) (J : Addr → UInt8 → Prop) (e : PlatformEnv)
    (sig : SignalSchedule) : Check :=
  fun k a _ _ => ∀ p v, (p,v) ∈ storesAt e (raiseSignal (sig k) a) →
    W p ∨ NmiFrameBytes awsInterruptProfile p ∨ J p v

def Trace (W D : Addr → Prop) (J : Addr → UInt8 → Prop) (w : InitialWorld)
    (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun k a c o => SlotModel.HighCert.Trace D J w e sig k a c o ∧ Stores W J e sig k a c o

theorem Track.kernelCode (proof : Track W D J n x Q) :
    SlotModel.HighCert.KernelCode D J w e sig (Stores W J e sig) n x Q := by
  induction proof with
  | done ok => exact .done ok
  | step site ip guard recorded _ ih =>
    refine .step site ?_ ip guard (fun sample _ => ih sample)
    intro k a c o step p v hit
    obtain ⟨_,issued,_⟩ := step.bus
    rw [issued.log] at hit
    by_cases inStack : W p
    · exact .inl inStack
    · exact .inr (.inr (recorded _ p v hit inStack))

theorem Track.followWith (proof : Track W D J n x Q) (handler : KernelHandler w e sig)
    (ready : SlotModel.HighCert.Ready w e b) (state : KernelState b)
    (same : Direct.HighCert.Matches D x (view b))
    (fr : Frame (Resume.StableByte w) x.ram b.cpu.external)
    (policy : Policy e sig (SlotModel.HighCert.Trace D J w e sig) D I) (inv : I i b) :
    Resume.PlanCost e sig (Trace W D J w e sig) n i b
      (fun j c => I j c ∧ KernelState c ∧ DataKept b c ∧ SlotModel.HighCert.Result D w e b Q c) := by
  have path := proof.kernelCode.followKernel handler ready state same fr policy inv
    (fun pause p v hit => .inr (.inl (pause.high.stores p v hit)))
  refine (path.map (Q := Trace W D J w e sig)
    fun _ _ _ _ _ tick => ⟨tick.1.trace,tick.2⟩).weaken ?_
  rintro _ _ ⟨post,result⟩
  exact ⟨post,result.2.1,result.2.2.2.1,result.result⟩

end Kernel.Proofs.Direct.SlotModel.Bounded.HighCert
