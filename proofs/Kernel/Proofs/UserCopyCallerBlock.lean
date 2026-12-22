import Kernel.Proofs.VisitWriteQueue
import Kernel.Proofs.UserCopyNoEntryQueue

namespace Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitWrite
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Direct.LoaderBoundary (AvoidCert Avoids)
open SlotModel.SysTransition (stateCell raxCell AtPark Reply Testing Unwind BlockedAt)
open Kernel.Proofs.Direct.SlotModel.SysTransition.Driver
open SlotModel.SysTransition.Driver.Framed (Words)
open Blocked (roleInput fileInput)
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable [Kernel.Proofs.NetworkConfig]

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b d a c : PlatformState} {k l : Nat} {i : Fin 16} {o : StepObs}

omit [Kernel.Proofs.NetworkConfig] in
theorem parkStoreChecked {z : View} {i : Fin 16} {m : Ram} (h : AtPark i m z) :
    Registry.PC.Avoid.Cert (fun _ => False) 1 z (Unwind (memStore m (stateCell i) 2#32)) ∧
    CopyGuard.NoEntry z.pc := by
  refine ⟨SlotModel.SysTransition.parkStore h,?_⟩
  rw [h.pc]
  exact ⟨by decide, by decide, by decide⟩

theorem storeTickChecked {x : View} {Q : View → Prop} (he : EnvValid c6iMetalLayout e)
    (h : SlotModel.Ready w e b) (seg : SlotModel.KernelState b)
    (cert : Registry.PC.Avoid.Cert (fun _ => False) 1 x Q ∧ CopyGuard.NoEntry x.pc)
    (mt : Direct.Matches x (view b))
    (other : x.pc ≠ FsRun.lm.rxCopyEntryPc) (noHead : x.pc ≠ 0x20265b)
    (roles : ∀ y, Q y → ∀ a c : PlatformState, Frame Inputs x.ram a.cpu.external →
      Frame Inputs y.ram c.cpu.external → ProcessRun.RoleStep a c ∧
        Frame Registry.fileBytes a.cpu.external c.cpu.external ∧
        Frame Words a.cpu.external c.cpu.external ∧
        ∃ i, SlotModel.Schedule.stateWord a.cpu.external i = 1 ∧ ProcessRun.ProcStore a c i 688 2#32) :
    CopyGuard.NoPlan e sig (BlockTick w e sig) 1 k b (fun _ c =>
      SlotModel.Ready w e c ∧ SlotModel.KernelState c ∧ SlotModel.Kept b c ∧
      SlotModel.DataKept b c ∧ c.cpu.MXCSR = b.cpu.MXCSR ∧
      ∃ y, Q y ∧ Direct.Matches y (view c)) := by
  have hw : valid w := h.world
  obtain ⟨cert,noCopy⟩ := cert
  cases cert with
  | @issue _ x Q pc op site hpc guard safe cont =>
    have post : ∀ q, Q ((op.eval x q).apply x) := fun q => by
      cases cont q with
      | done hq => exact hq
    have text : inText pc := site.original.site.bytes.1
    refine Live.single (G := Resume.Eligible sig)
      (I := fun _ a => SlotModel.Ready w e a ∧ SlotModel.KernelState a ∧ SlotModel.Kept b a ∧
        SlotModel.DataKept b a ∧ a.cpu.MXCSR = b.cpu.MXCSR ∧ Direct.Matches x (view a))
      ⟨h,seg,.refl _,.refl _,rfl,mt⟩ ?_ ?_
    · rintro j a _ _ ⟨ha,sa,kept,data,mx,ma⟩ blocked
      have raised := ha.raise (sig j)
      have clear : ¬ Resume.Pending (raiseSignal (sig j) a) :=
        fun q => blocked ⟨q,raised.free,raised.run.movss⟩
      have atSite : a.cpu.RIP = pc := ma.pc.trans hpc
      obtain ⟨guard',eq⟩ := site.original.site.stable ma guard
      obtain ⟨c,o,edge,tracked,ready,res,carry,t,issue,svc⟩ :=
        SlotModel.ordinary (op := op) ha clear (atSite.symm ▸ site.original.site) guard'
      have ret : SlotModel.Retirement w e sig j a c o op :=
        ⟨ha,sa.segments,clear,atSite.symm ▸ site.original.site,guard',tracked,t,issue,svc⟩
      rw [eq] at res
      rw [eq] at issue
      have mc := (ma.apply _).trans res
      obtain ⟨rs,fs,fr,ch⟩ := roles _ (post _) a c ma.mem mc.mem
      have sk : Registry.PC.skip a := fun e2 => site.skip (atSite.symm.trans e2)
      exact ⟨c,o,edge,⟨⟨.inr ⟨.inr ⟨op,ret⟩,⟨fun _ => atSite.symm ▸ text,ha.masked⟩,
        issue.log.symm ▸ (safe _).1,rs,fs,ret.mxcsrOf site.original.stable,sk⟩,
        fun hit => other (ma.pc.symm.trans hit),fr,
        ⟨fs.mono (fun _ hp => NetRun.DenialVisit.rowFileBytes hp),
          fun _ pc _ _ => noHead (ma.pc.symm.trans pc)⟩,.inr ch⟩,
        by rw [show a.cpu.RIP = x.pc from ma.pc]; exact noCopy⟩,
        ⟨ready,ret.kernel sa,kept.trans ret.kept,data.trans ret.data,
          (ret.mxcsrOf site.original.stable).trans mx,_,post _,mc⟩,carry⟩
    · rintro j a _ _ ⟨ha,sa,kept,data,mx,ma⟩ go
      have atSite : a.cpu.RIP = pc := ma.pc.trans hpc
      have sk : Registry.PC.skip a := fun e2 => site.skip (atSite.symm.trans e2)
      obtain ⟨d,c,o,r,p⟩ := SlotModel.kernelHandler he ha sa.segments (atSite.symm ▸ text) go
      obtain ⟨keep,res⟩ := SlotModel.Kept.resume ha p.ready p.trip p.mx
      have leaveSkip : Registry.PC.skip d := by
        unfold Registry.PC.skip
        rw [p.trip.delivery.rip]
        decide
      exact ⟨_,c,p.trip.detour
        ⟨BlockTick.pause hw (.enter p) ⟨fun _ => atSite.symm ▸ text,ha.masked⟩
          (NicExec.SafeJournal.enter p.trip.delivery) sk (fun hit => other (ma.pc.symm.trans hit)),
          by rw [show a.cpu.RIP = x.pc from ma.pc]; exact noCopy⟩
        ⟨BlockTick.pause hw (.leave p) (Registry.PC.Journal.entered p)
          (NicExec.SafeJournal.leave p.trip.restore) leaveSkip (by rw [p.trip.delivery.rip]; decide),
          by rw [p.trip.delivery.rip]; exact ⟨by decide,by decide,by decide⟩⟩,
        ⟨p.ready,p.kernel sa,kept.trans keep,data.trans p.data,
          (Direct.Schedule.pauses_mxcsr p.kernelDetour.span).trans mx,ma.trans res⟩,p.consumes⟩

set_option maxHeartbeats 4000000
copy_row_replay [
  Kernel.Proofs.Direct.SlotModel.SysTransition.parkStore =>
    Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitWrite.parkStoreChecked,
  Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitWrite.storeTick =>
    Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitWrite.storeTickChecked
] in
  Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitWrite.blockPlan
  Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitWrite.parkQueue

end Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitWrite
