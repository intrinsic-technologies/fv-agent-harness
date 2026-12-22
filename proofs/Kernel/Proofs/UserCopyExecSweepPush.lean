import Kernel.Proofs.UserCopyExecSweepSites
import Kernel.Proofs.UserCopyOtherSites

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Direct.ProcessRun (entryAddr)
open Direct.FsRun (poolWords RuntimeTables pool_size)
open SlotModel.FsRecovery.Close (Exit ReleaseP UsedAt)
open Kernel.Proofs.Registry.PC
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {a b c : PlatformState} {i : Fin 16} {k l : Nat} {o : StepObs}
  {U : Fin 4 → Prop} {x y : View} {Q : View → Prop}

theorem execPushNormalChecked :
    Resume.Normal e sig (CopyGuard.WithSite e sig i (ExecSweepTickS i U w e sig)) (Resume.Eligible sig)
      (ExecPushCursorS i w e b Q) (fun n m => n = m+1) (fun n => n = 0) := by
  rintro n k a ⟨inv,le,arg⟩ more blocked
  obtain ⟨m,c,o,step,edge,log,post,carry⟩ := Avoid.bareNormal pushInput inv more blocked
  have zero : m = 0 := by omega
  have at0 := arg more
  have away : CopyGuard.Away a.cpu.RIP := by rw [at0.2]; unfold CopyGuard.Away; decide
  exact ⟨m,c,o,step,edge,⟨ExecSweepTickS.ofPush log away.1 (fun _ => at0.1),away.2.1,away.site⟩,
    ⟨post,by omega,fun nz => (nz zero).elim⟩,carry⟩

theorem execPushPausesChecked (handler : KernelHandler w e sig) :
    Resume.Pauses e sig (CopyGuard.WithSite e sig i (ExecSweepTickS i U w e sig)) (Resume.Eligible sig)
      (ExecPushCursorS i w e b Q) (fun n => n = 0) := by
  rintro n k a ⟨⟨h,seg,kept,data,mx,x,proof,mt⟩,le,arg⟩ more go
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
  have away : CopyGuard.Away a.cpu.RIP := by rw [at0.2]; unfold CopyGuard.Away; decide
  have ret : CopyGuard.Away d.cpu.RIP := by
    rw [p.trip.delivery.rip]
    unfold CopyGuard.Away
    decide
  refine ⟨_,c,p.trip.detour
    ⟨ExecSweepTickS.ofPush (Avoid.pause pushInput (.enter p) ⟨fun _ => ip,h.masked⟩)
      away.1 (fun _ => at0.1),away.2.1,away.site⟩
    ⟨ExecSweepTickS.ofPush (Avoid.pause pushInput (.leave p) (Journal.entered p)) ret.1 ?_,
      ret.2.1,ret.site⟩,
    ⟨⟨p.ready,p.kernel seg,kept.trans keep,data.trans p.data,
      (Direct.Schedule.pauses_mxcsr p.kernelDetour.span).trans mx,x,proof,mt.trans res⟩,le,?_⟩,
    p.consumes⟩
  · have skip : d.cpu.RIP ≠ KernelLinkMap.pinned.execCloexecPc := by
      rw [p.trip.delivery.rip]
      decide
    exact fun eq => (skip eq).elim
  · intro nz
    refine ⟨?_,?_⟩
    · change (view c).regs[7] = entryAddr i
      rw [res.regs]
      exact (arg nz).1
    · change (view c).pc = _
      rw [res.pc]
      exact (arg nz).2

theorem execPushPlanChecked (handler : KernelHandler w e sig) (h : Ready w e b)
    (seg : KernelState b) (arg : regRdi b.cpu = entryAddr i)
    (pc : b.cpu.RIP = KernelLinkMap.pinned.execCloexecPc)
    (proof : Avoid.Bare FsRecovery.Close.Reap.ReleaseAll 1 x Q) (mt : Matches x (view b)) :
    Resume.PlanCost e sig (CopyGuard.WithSite e sig i (ExecSweepTickS i U w e sig)) 1 k b
      (fun _ c => Ready w e c ∧ KernelState c ∧ Kept b c ∧ DataKept b c ∧
        c.cpu.MXCSR = b.cpu.MXCSR ∧ ∃ y, Q y ∧ Matches y (view c)) := by
  have start : ExecPushCursorS i w e b Q 1 k b :=
    ⟨⟨h,seg,.refl _,.refl _,rfl,x,proof,mt⟩,by decide,fun _ => ⟨arg,pc⟩⟩
  refine .segment (Inv := ExecPushCursorS i w e b Q) (G := Resume.Eligible sig)
    (Next := fun n m => n = m+1) (Done := fun n => n = 0) start execPushNormalChecked
    (execPushPausesChecked handler) id (fun step => step) (fun done => done) ?_
  rintro _ _ _ rfl ⟨⟨post,sc,kept,data,mx,y,fin,my⟩,_,_⟩
  cases fin with
  | done result => exact ⟨post,sc,kept,data,mx,y,result,my⟩

theorem SweepAt.planChecked (call : SweepAt i x y) (tables : RuntimeTables w x.ram)
    (handler : KernelHandler w e sig) (h : Ready w e b) (seg : KernelState b)
    (mt : Matches y (view b)) :
    Resume.PlanCost e sig
      (CopyGuard.WithSite e sig i
        (ExecSweepTickS i (UsedAt (FsRecovery.Close.output y true 0x123fe98 i)) w e sig))
      (FsRecovery.Close.cost y true 0x123fe98 i) k b
      (fun _ c => Ready w e c ∧ KernelState c ∧ Kept b c ∧ DataKept b c ∧
        c.cpu.MXCSR = b.cpu.MXCSR ∧ ∃ z, Exit y true 0x123fe98 0x201c26 i poolWords z ∧
          Matches z (view c)) := by
  let pipes := UsedAt (FsRecovery.Close.output y true 0x123fe98 i)
  have split := Kernel.Proofs.CopyExecSweep.Kernel.Proofs.Direct.SlotModel.FsRecovery.Close.closeExecSplitW (U := pipes) (dest := 0x201c26)
    (FsRecovery.Close.runtime_valid (call.tables tables)) (Nat.le_of_lt pool_size.2.2)
    execSweepRoom (by decide) call.pc call.sp call.arg
    (by rw [call.ram]; exact word64_at _ _ _) (fun _ u => u)
  have arg : regRdi b.cpu = entryAddr i := by
    change (view b).regs[7] = entryAddr i
    rw [mt.regs]
    exact call.arg
  have pcB : b.cpu.RIP = KernelLinkMap.pinned.execCloexecPc := by
    change (view b).pc = _
    rw [mt.pc,call.pc]
    decide
  have cost : 1 + FsRecovery.Close.afterExecPush y 0x123fe98 i =
      FsRecovery.Close.cost y true 0x123fe98 i := by
    unfold FsRecovery.Close.afterExecPush FsRecovery.Close.cost
    rw [← Nat.add_assoc]
  rw [← cost]
  apply (execPushPlanChecked (U := pipes) handler h seg arg pcB split mt).bind
  rintro j d ⟨ready,kernel,kept,data,mx,v,rest,mv⟩
  have tail := ProcessRings.Release.followWith (i := j) (A := CopyGuard.Away) (inpS (U := pipes))
    handler (fun _ h => h.1) (by unfold CopyGuard.Away; decide) ready kernel rest mv
  apply (tail.map (Q := CopyGuard.WithSite e sig i (ExecSweepTickS i pipes w e sig))
    (fun _ _ _ _ _ tick =>
      ⟨ExecSweepTickS.ofRelease tick.1,tick.2.2.1,tick.2.site⟩)).weaken
  rintro _ _ ⟨post,sc,kept',data',mx',fin⟩
  exact ⟨post,sc,kept.trans kept',data.trans data',mx'.trans mx,fin⟩

end Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
