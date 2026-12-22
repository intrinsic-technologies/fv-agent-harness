import Kernel.Proofs.UserCopyReplay
import Kernel.Proofs.ProcessExecCommit

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Execution (SignalSchedule)
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Direct.ProcessRun (entryAddr)
open Kernel.Proofs.Registry.PC
open Direct.ProcessFiles.Ordinary (Cost)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {i : Fin 16} {k : Nat}
  {U : Fin 4 → Prop} {x : View} {Q : View → Prop}

private def SweepBefore (i : Fin 16) (U : Fin 4 → Prop) (w : InitialWorld)
    (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun k a c o => ExecSweepTickS i U w e sig k a c o ∧ a.cpu.RIP ≠ 0x200cae

private theorem pushNormal :
    Resume.Normal e sig (SweepBefore i U w e sig) (Resume.Eligible sig)
      (ExecPushCursorS i w e b Q) (fun n m => n = m+1) (fun n => n = 0) := by
  intro n t a inv more blocked
  obtain ⟨m,c,o,step,edge,log,post,carry⟩ := execPushNormalS (U := U) inv more blocked
  exact ⟨m,c,o,step,edge,⟨log,by rw [(inv.2.2 more).2]; decide⟩,post,carry⟩

private theorem pushPauses (handler : KernelHandler w e sig) :
    Resume.Pauses e sig (SweepBefore i U w e sig) (Resume.Eligible sig)
      (ExecPushCursorS i w e b Q) (fun n => n = 0) := by
  rintro n t a ⟨⟨h,seg,kept,data,mx,x,proof,mt⟩,le,arg⟩ more go
  have ip : inText a.cpu.RIP := by
    cases proof with
    | done => exact (more rfl).elim
    | @issue _ _ _ pc _ site hpc _ _ _ =>
      have atSite : a.cpu.RIP = pc := mt.pc.trans hpc
      rw [atSite]
      exact site.site.bytes.1
  obtain ⟨d,c,o,r,p⟩ := handler h seg.segments ip go
  obtain ⟨keep,res⟩ := Kept.resume h p.ready p.trip p.mx
  have at0 := arg more
  have skip : d.cpu.RIP ≠ KernelLinkMap.pinned.execCloexecPc := by
    rw [p.trip.delivery.rip]
    decide
  have rx : d.cpu.RIP ≠ FsRun.lm.rxCopyEntryPc := by
    rw [p.trip.delivery.rip]
    decide
  have prior : d.cpu.RIP ≠ 0x200cae := by
    rw [p.trip.delivery.rip]
    decide
  refine ⟨_,c,p.trip.detour
    ⟨ExecSweepTickS.ofPush (Avoid.pause pushInput (.enter p) ⟨fun _ => ip,h.masked⟩)
      (by rw [at0.2]; decide) (fun _ => at0.1),
      by rw [at0.2]; decide⟩
    ⟨ExecSweepTickS.ofPush (Avoid.pause pushInput (.leave p) (Journal.entered p))
      rx (fun eq => (skip eq).elim),prior⟩,
    ⟨⟨p.ready,p.kernel seg,kept.trans keep,data.trans p.data,
      (Direct.Schedule.pauses_mxcsr p.kernelDetour.span).trans mx,x,proof,mt.trans res⟩,le,?_⟩,
    p.consumes⟩
  intro nz
  constructor
  · change (view c).regs[7] = _
    rw [res.regs]
    exact (arg nz).1
  · change (view c).pc = _
    rw [res.pc]
    exact (arg nz).2

theorem execPushBefore (handler : KernelHandler w e sig) (h : Ready w e b)
    (seg : KernelState b) (arg : regRdi b.cpu = entryAddr i)
    (pc : b.cpu.RIP = KernelLinkMap.pinned.execCloexecPc)
    (proof : Avoid.Bare FsRecovery.Close.Reap.ReleaseAll 1 x Q) (mt : Matches x (view b)) :
    Cost e sig (ExecSweepTickS i U w e sig) 1 k b
      (fun _ c => Ready w e c ∧ KernelState c ∧ Kept b c ∧ DataKept b c ∧
        c.cpu.MXCSR = b.cpu.MXCSR ∧ ∃ y, Q y ∧ Matches y (view c)) := by
  have start : ExecPushCursorS i w e b Q 1 k b :=
    ⟨⟨h,seg,.refl _,.refl _,rfl,x,proof,mt⟩,by decide,fun _ => ⟨arg,pc⟩⟩
  refine Resume.PlanCost.segment (Inv := ExecPushCursorS i w e b Q) (G := Resume.Eligible sig)
    (Next := fun n m => n = m+1) (Done := fun n => n = 0) start (pushNormal (U := U))
    (pushPauses (U := U) handler) id (fun step => step) (fun done => done) ?_
  rintro _ _ _ rfl ⟨⟨post,sc,kept,data,mx,y,fin,my⟩,_,_⟩
  cases fin with
  | done result => exact ⟨post,sc,kept,data,mx,y,result,my⟩

end Kernel.Proofs.Direct.SlotModel.ProcessRun.Family

namespace Kernel.Proofs.Direct.ProcessFiles.Exec
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open Direct.SlotModel
set_option autoImplicit false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i n : Nat}
  {b : PlatformState} {P : Addr → Prop} {x : View} {Q : View → Prop}

theorem followSweep (inp : ∀ p, P p → Inputs p) (handler : KernelHandler w e sig)
    (h : Ready w e b) (seg : KernelState b)
    (proof : ProcessRings.Release.Code P Ordinary.OtherSite n x Q) (mt : Direct.Matches x (view b)) :
    Ordinary.Cost e sig (ProcessRings.Release.Step P w e sig) n i b
      (fun _ c => Ready w e c ∧ KernelState c ∧ SlotModel.Kept b c ∧ DataKept b c ∧
        c.cpu.MXCSR = b.cpu.MXCSR ∧ ∃ y, Q y ∧ Direct.Matches y (view c)) :=
  (ProcessRings.Release.followWith (i := i) (A := Before)
    inp handler (fun _ h => h.1) (by unfold Before; decide) h seg proof mt).map
    fun _ _ _ _ _ hit => ⟨hit.1,hit.2.2⟩

end Kernel.Proofs.Direct.ProcessFiles.Exec

set_option maxRecDepth 24000
set_option maxHeartbeats 12000000

copy_replay Kernel.Proofs.ExecCommitSweep [
  Kernel.Proofs.Registry.PC.Avoid.OtherSite => Kernel.Proofs.Direct.ProcessFiles.Ordinary.OtherSite,
  Kernel.Proofs.Registry.PC.Avoid.markOther => Kernel.Proofs.Direct.ProcessFiles.Ordinary.markOther,
  Kernel.Proofs.Registry.PC.Avoid.OtherCert => Kernel.Proofs.Direct.ProcessFiles.Ordinary.OtherCert,
  Kernel.Proofs.Registry.PC.Avoid.followOther => Kernel.Proofs.Direct.ProcessFiles.Ordinary.follow,
  Kernel.Proofs.Direct.NetRun.DenialVisit.LeafCert => Kernel.Proofs.Direct.ProcessFiles.Ordinary.LeafCert,
  Kernel.Proofs.Registry.PC.PhysicalJournal.Cert => Kernel.Proofs.Direct.ProcessFiles.Ordinary.JournalCert,
  Kernel.Proofs.Registry.PC.ReapJournal.Cert => Kernel.Proofs.Direct.ProcessFiles.Ordinary.JournalCert,
  Kernel.Proofs.Direct.ProcessRings.Release.follow => Kernel.Proofs.Direct.ProcessFiles.Exec.followSweep,
  Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.execPushPlanS =>
    Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.execPushBefore,
  Kernel.Proofs.Direct.Resume.PlanCost => Kernel.Proofs.Direct.ProcessFiles.Ordinary.Cost,
  Kernel.Proofs.Direct.Resume.PlanCost.bind => Kernel.Proofs.Direct.ProcessFiles.Ordinary.Cost.bind,
  Kernel.Proofs.Direct.Resume.PlanCost.map => Kernel.Proofs.Direct.ProcessFiles.Ordinary.Cost.map,
  Kernel.Proofs.Direct.Resume.PlanCost.weaken => Kernel.Proofs.Direct.ProcessFiles.Ordinary.Cost.weaken,
  Kernel.Proofs.Direct.Resume.PlanCost.recount => Kernel.Proofs.Direct.ProcessFiles.Ordinary.Cost.recount,
  Kernel.Proofs.Direct.Resume.PlanCost.history => Kernel.Proofs.Direct.ProcessFiles.Ordinary.Cost.history
] in
  Kernel.Proofs.Direct.SlotModel.FsRecovery.Close.closeExecSplitW
  Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.SweepAt.planS
  Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.CommitInput.imageRouteS
