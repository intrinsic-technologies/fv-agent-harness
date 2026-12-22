import Kernel.Proofs.VisitRandomCallAnswer
import Kernel.Proofs.FamilyVmGrowLoop
import Kernel.Proofs.RoleLoaderDebugProtected

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.RandomRow
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.Assembly Kernel.Proofs.Direct.Assembly.Slice
open Kernel.Proofs.Direct.NetRun.DenialVisit
open Kernel.Proofs.Direct.SlotModel.SysTransition (IssuedCall CodeCheck)
open Kernel.Proofs.Direct.SlotModel.SysTransition.Driver.Framed (Prefix)
open Kernel.Proofs.Direct.RunGuardCold.Fresh (FreshKeep Pick)
open RunGuardCold (StrongParkTick)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {i : Fin 16} {ip : Addr} {j n : Nat}

def CallTick (i : Fin 16) (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) : Check := fun t x y o => Prefix w e sig t x y o ∨
  ((RootTick i w e sig t x y o ∧ StrongParkTick w e sig b t x y o) ∧ UserRun.TrapBacked x.cpu.external)

theorem callRequest (hb : Booted pin w e b) {k number : Nat}
    (req : Transport.request FsRun.lm pin (traceWith e sig b) j (j+1) number)
    (cv : CoveredPrefix e sig b (j+1))
    (span : Span e sig (CallTick i w e sig b) (j+1) (traceWith e sig b (j+1)) k
      (traceWith e sig b k)) :
    Transport.request FsRun.lm pin (traceWith e sig b) j k number := by
  let I := fun t x => CoveredPrefix e sig b t ∧ traceWith e sig b t = x ∧
    Transport.request FsRun.lm pin (traceWith e sig b) j t number
  suffices h : I k (traceWith e sig b k) from h.2.2
  refine span.fold I ⟨cv,rfl,req⟩ ?_
  rintro t x y o ⟨cov,atT,live⟩ edge tick
  obtain ⟨next,atC,atO⟩ := edge.actual atT cov
  subst x y o
  rcases tick with pre | ⟨⟨rt,_⟩,_⟩
  · obtain ⟨_,_,_,_,guard,root,kernel⟩ := Prefix.passive (b := b) hb.1 pre
    exact ⟨next,rfl,SysTransition.request_next live guard root kernel⟩
  · have chk := rt.1.widen rt.2
    have step := (SysTransition.CodeCheck.control chk).1
    have fr := SysTransition.PipeEffects.frame hb.1 step
      (fun p v mem hp => (SysTransition.CodeCheck.check chk).1.1 p v mem (.inr hp))
    exact ⟨next,rfl,SysTransition.request_next live (fr.mono fun _ hp => .inl hp)
      step.kept.root step.priv.2⟩

end Kernel.Proofs.Direct.SlotModel.RandomRow
