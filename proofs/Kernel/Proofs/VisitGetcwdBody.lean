import Kernel.Proofs.VisitGetcwdStages
import Kernel.Proofs.VisitGetcwdCopy
import Kernel.Proofs.VisitReadFreshAccess

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.VisitGetcwd
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.RunGuardCold.Fresh
open Kernel.Proofs.Direct.NetRun.DenialVisit
open Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
  (AllowedEntry CopyContext ResolveInputs resolveInputs allowedEntry fileLeaf)
open Kernel.Proofs.Direct.SlotModel.SysTransition (AtDispatchEntry IssuedCall PidStep CodeCheck)
open Kernel.Proofs.Direct.SlotModel.ProcessRun (GetcwdCopyAt copiedAt GetcwdCopied lenNat)
open Kernel.Proofs.Direct.ProcessRun (entryAddr fieldAddr)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a h c : PlatformState} {j k l t n : Nat} {i : Fin 16} {ip np : Addr}
  {x y : View} {Q : View → Prop} {rs : Direct.ProcessRun.Regs}

def BodyTick (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (i : Fin 16) : Check :=
  fun t a c o => Direct.NetRun.DenialVisit.Leaf HistKept w e sig t a c o ∨
    (CopyTick w e sig i t a c o ∧ RunGuardCold.StrongParkTick w e sig b t a c o) ∧
      UserRun.TrapBacked a.cpu.external

theorem follow (base : PlatformState) (slot : Fin 16) (he : EnvValid c6iMetalLayout e)
    (rd : Ready w e a) (kc : KernelState a)
    (cert : SysTransition.Driver.Framed.Safe.Proof n x Q) (mt : Matches x (view a)) :
    Resume.PlanCost e sig (BodyTick w e sig base slot) n k a (fun t c =>
      SegEnd w e sig base k a t c ∧ ∃ y, Q y ∧ Matches y (view c)) := by
  have path := Registry.PC.Avoid.followOther (i := k) (sig := sig)
    (Widen.input SysTransition.History.protectedInput) (kernelHandler he) rd kc (fileLeaf cert) mt
  refine (path.history.map (Q := BodyTick w e sig base slot) fun _ _ _ _ _ s => .inl s).weaken ?_
  rintro t c ⟨span,_,rd',kc',kp,dk,_,out⟩
  exact ⟨SegEnd.ofHistory (span.map fun _ _ _ _ _ s => Leaf.original s) rd rd' kc' kp dk,out⟩

theorem copySegment (base : PlatformState) (he : EnvValid c6iMetalLayout e)
    (ctx : CopyContext w e i a) (kc : KernelState a) (slot : i ≠ 0)
    (hm : restricted w a.cpu.external) (back : UserRun.TrapBacked a.cpu.external)
    (copy : GetcwdCopyAt rs np (view a)) (proc : rs[7] = entryAddr i) :
    ∃ m, Resume.PlanCost e sig (BodyTick w e sig base i) m k a (fun t c =>
      SegEnd w e sig base k a t c ∧ ∃ z, CopyPost i rs np (view a) z ∧
        Frame Inputs z.ram (view c).ram ∧ (view c).pc = z.pc ∧ (view c).regs = z.regs) := by
  obtain ⟨n,plan⟩ := copyPlan (k := k) (sig := sig) he ctx kc slot copy proc
  have hw := ctx.ready.world
  have paired := SysTransition.PipeEffects.pairedPlan (J := UserCopy.Bulk.slotStores true i)
    base plan (fun s => CodeCheck.dropRx (CodeCheck.dropSlot s)) hm hw
    SysTransition.slotStores_dma (SysTransition.slotStores_nic hw)
  have carried := SysTransition.costCarry (H := Span e sig (CopyTick w e sig i) k a)
    (X := fun _ u _ _ => UserRun.TrapBacked u.cpu.external) paired (.zero _ _)
    (fun edge hit prev => ⟨SysTransition.spanBacked (fun s => (CodeCheck.control s).1) prev back,
      prev.snoc edge hit.1⟩)
  refine ⟨_,(carried.history.map (Q := BodyTick w e sig base i) fun _ _ _ _ _ s => .inr s).weaken ?_⟩
  rintro t c ⟨body,_,⟨⟨raw,_,res,code⟩,_⟩,_⟩
  exact SegEnd.ofTrap kc (body.map fun _ _ _ _ _ hit => .inr (.inr hit.1.2))
    (raw.map fun _ _ _ _ _ hit => (CodeCheck.control hit).1)
    (RunGuardCold.mxcsrSpan raw fun hit => (CodeCheck.check hit).1.1.1.2) res code

theorem Back.finish (seg : SegEnd w e sig b l h t c) (out : Back (view h) (view c)) :
    EndAt w e sig b l h t c ∧ Result (view c).regs[0] :=
  ⟨EndAt.ofSeg seg out.pc out.sp out.bx out.r15 out.keep,out.result⟩

end Kernel.Proofs.Direct.SlotModel.VisitGetcwd
