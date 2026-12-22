import Kernel.Proofs.ProcessFilesListFrame

variable [Kernel.Proofs.NetworkConfig]

set_option autoImplicit false
namespace Kernel.Proofs.Direct.ProcessFiles.Listing
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Guarantees Kernel.Spec.Execution
open SlotModel (KernelHandler KernelState)
open SlotModel.FsRun.FamilyFiles
open RunGuardCold.Fresh (SegEnd HistKept)
open NetRun.DenialVisit (Widen)
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a h : PlatformState} {k j l cost : Nat} {n : BitVec 16} {Q : View → Prop}
  {slot : Fin 16}

abbrev Plan (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState) :=
  Ordinary.Cost e sig (DentsVisit w e sig b)

theorem followFrom {x : View} (handler : KernelHandler w e sig)
    (rd : SlotModel.Ready w e a) (kc : KernelState a)
    (proof : SlotModel.SysTransition.Driver.Framed.FilePC.Proof cost x Q) (mt : Matches x (view a)) :
    Plan w e sig b cost k a fun t c =>
      SegEnd w e sig b k a t c ∧ ∃ y, Q y ∧ Matches y (view c) := by
  have path := Ordinary.follow (i := k)
    (Widen.input SlotModel.SysTransition.History.protectedInput)
    handler rd kc (Ordinary.fileLeaf proof) mt
  refine (CopyGuard.Caller.PlanCost.map (Q := DentsVisit w e sig b)
    (CopyGuard.Caller.PlanCost.history path)
    (fun _ _ _ _ _ hit => dentsOrdinary rd.world hit)).weaken ?_
  rintro t c ⟨span,_,post,seg,keep,data,_,result⟩
  have hist := span.map (Q := Registry.PC.Avoid.Step HistKept w e sig)
    fun _ _ _ _ _ hit => leafHistory hit
  exact ⟨SegEnd.ofHistory hist rd post seg keep data,result⟩

theorem follow (handler : KernelHandler w e sig)
    (rd : SlotModel.Ready w e a) (kc : KernelState a)
    (proof : SlotModel.SysTransition.Driver.Framed.FilePC.Proof cost (view a) Q) :
    Plan w e sig b cost k a fun t c =>
      SegEnd w e sig b k a t c ∧ ∃ y, Q y ∧ Matches y (view c) :=
  followFrom handler rd kc proof (.refl _)

theorem continueWith {P Q : Resume.Post} (steps : Plan w e sig b cost k a P)
    (next : ∀ {t c}, P t c → ∃ len, Plan w e sig b len t c Q) :
    ∃ len, Plan w e sig b len k a Q := by
  obtain ⟨len,plan⟩ := RunGuardCold.Cost.bindVariable steps next
  exact ⟨cost+len,plan⟩

end Kernel.Proofs.Direct.ProcessFiles.Listing
