import Kernel.Proofs.FamilyFilesChmodBody

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.FsRun.VisitChmod
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.RunGuardCold.Fresh (HistKept SegEnd EndAt)
open Kernel.Proofs.Direct.SlotModel.SysTransition (IssuedCall AtDispatchEntry PidStep)
open Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles (AllowedEntry ChmodCall ResolveInputs)
open Direct.LoaderBoundary (AvoidCert)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b a h c : PlatformState} {j k l t n : Nat} {i : Fin 16} {ip : Addr} {x y : View}
    {Q : View → Prop} {Rz : Check}

def BodyStep (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (Rz : Check) : Check :=
  fun t u v o => NetRun.DenialVisit.Leaf HistKept w e sig t u v o ∨ Rz t u v o

theorem followLeafV (base : PlatformState) (handler : KernelHandler w e sig)
    (rd : SlotModel.Ready w e a) (kc : SlotModel.KernelState a)
    (proof : SysTransition.Driver.Framed.Safe.Proof n (view a) Q) :
    Resume.PlanCost e sig (NetRun.DenialVisit.Leaf HistKept w e sig) n k a (fun l c =>
      Span e sig (SlotModel.KernelChecked w e sig) k a l c ∧ SegEnd w e sig base k a l c ∧
      ∃ z, Q z ∧ Matches z (view c)) := by
  have path := Kernel.Proofs.Registry.PC.Avoid.followOther (i := k)
    (NetRun.DenialVisit.Widen.input SysTransition.History.protectedInput) handler rd kc
    (FamilyFiles.fileLeaf proof) (.refl _)
  refine path.history.weaken ?_
  rintro l c ⟨span,_,post,seg,keep,data,_,result⟩
  have hist := span.map (Q := Kernel.Proofs.Registry.PC.Avoid.Step HistKept w e sig)
    fun _ _ _ _ _ hit => FamilyFiles.leafHistory hit
  exact ⟨hist.map fun _ _ _ _ _ hit => hit.1.kernel,
    SegEnd.ofHistory hist rd post seg keep data,result⟩

end Kernel.Proofs.Direct.SlotModel.FsRun.VisitChmod
