import Kernel.Proofs.ProcessOutsideDentsCert

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessOutside.Dents
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open NetRun.DenialVisit (Leaf LeafCert Widen)
open RunGuardCold.Fresh (HistKept SegEnd)
open SlotModel.SysTransition.Driver.Framed (fromGuard)
open SlotModel.FsRun.FamilyFiles.VisitStatPath (VTick)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

def Extra (P : Addr → Prop) (p : Addr) : Prop := P p ∨ FsRun.Metadata p

abbrev MetadataLeaf (P : Addr → Prop) := Leaf (Extra P)

variable {B : Check} {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {base a c : PlatformState} {k n : Nat} {x : View} {Q : View → Prop} {o : StepObs}

omit [Kernel.Proofs.NetworkConfig] in
theorem input (p : Addr) (hp : Extra HistKept p) : Inputs p :=
  hp.elim (SlotModel.SysTransition.History.protectedInput p)
    (fun metaBytes => FsRun.Records.input (FsRun.TableBytes.records (.inl metaBytes)))

omit [Kernel.Proofs.NetworkConfig] in
theorem cert (proof : Save.Safe.Proof n x Q) : LeafCert (Extra HistKept) n x Q := by
  have sub : ∀ p, Widen (Extra HistKept) p → Save.Protected p := by
    rintro p ((hist|metaBytes)|passive)
    · exact .inl (.inl (.inl hist))
    · exact .inr metaBytes
    left
    rcases fromGuard passive with guard | words
    · exact .inl (.inl (.inl (.inl guard)))
    exact .inr words
  exact SlotModel.FsRun.Fcntl.Quiet.sites (fun _ _ site =>
    ⟨⟨⟨site.1.original,site.1.mxcsr⟩,site.1.skip⟩,site.2⟩) (proof.mono sub)

omit [Kernel.Proofs.NetworkConfig] in
theorem history [Kernel.Proofs.NetworkConfig] (hit : MetadataLeaf HistKept w e sig k a c o) :
    Registry.PC.Avoid.Step HistKept w e sig k a c o := by
  obtain ⟨⟨log,skip⟩,_⟩ := hit
  exact ⟨log.mono fun _ h => .inl (.inl h),skip⟩

theorem followLeafV (base : PlatformState) (handler : SlotModel.KernelHandler w e sig)
    (rd : SlotModel.Ready w e a) (kc : SlotModel.KernelState a)
    (proof : Save.Safe.Proof n (view a) Q) :
    Resume.PlanCost e sig (MetadataLeaf HistKept w e sig) n k a (fun l c =>
      Span e sig (SlotModel.KernelChecked w e sig) k a l c ∧ SegEnd w e sig base k a l c ∧
      ∃ z, Q z ∧ Matches z (view c)) := by
  have path := Registry.PC.Avoid.followOther (i := k)
    (Widen.input input) handler rd kc (cert proof) (.refl _)
  refine path.history.weaken ?_
  rintro l c ⟨span,_,post,seg,keep,data,_,result⟩
  have hist := span.map (Q := Registry.PC.Avoid.Step HistKept w e sig)
    fun _ _ _ _ _ hit => history hit
  exact ⟨hist.map fun _ _ _ _ _ hit => hit.1.kernel,
    SegEnd.ofHistory hist rd post seg keep data,result⟩

theorem vFollowLeaf (handler : SlotModel.KernelHandler w e sig)
    (rd : SlotModel.Ready w e a) (kc : SlotModel.KernelState a)
    (sub : ∀ {t u v obs}, MetadataLeaf HistKept w e sig t u v obs → B t u v obs)
    (proof : Save.Safe.Proof n (view a) Q) :
    Resume.PlanCost e sig (VTick B w e sig base) n k a (fun l c =>
      Span e sig (SlotModel.KernelChecked w e sig) k a l c ∧ SegEnd w e sig base k a l c ∧
      ∃ z, Q z ∧ Matches z (view c)) := by
  apply (followLeafV (k := k) base handler rd kc proof).map
  intro t u v obs _ hit
  have tick : RunGuardCold.Fresh.Tick w e sig base t u v obs := .inr (.inl (history hit))
  exact ⟨sub hit,tick.park rd.world,tick.strong.2⟩

end Kernel.Proofs.Direct.ProcessOutside.Dents

set_option maxRecDepth 32000
set_option maxHeartbeats 6000000
copy_replay Kernel.Proofs.OutsideDents [
  Kernel.Proofs.Direct.SlotModel.SysTransition.Driver.Framed.Protected =>
    Kernel.Proofs.Direct.ProcessOutside.Save.Protected,
  Kernel.Proofs.Direct.NetRun.DenialVisit.Leaf =>
    Kernel.Proofs.Direct.ProcessOutside.Dents.MetadataLeaf,
  Kernel.Proofs.Direct.SlotModel.FsRun.VisitChmod.followLeafV =>
    Kernel.Proofs.Direct.ProcessOutside.Dents.followLeafV
] in Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.DentsLoop.findV
     Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.DentsCleared.recordV
     Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.dentsEarlyF
