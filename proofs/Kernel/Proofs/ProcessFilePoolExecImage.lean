import Kernel.Proofs.ProcessFilePoolExecSweep

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFilePool.ExecSweep
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.KernelObjects.Ramfs
open Kernel.Proofs.Registry (ChannelState)
open Kernel.Proofs.Registry.PC
open SlotModel (KernelHandler kernelHandler KernelChecked Selected)
open SlotModel.ProcessRun.Family
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Fin 16}
  {a b c : PlatformState} {k j n : Nat} {ip : Addr} {o : StepObs}

open SlotModel.FsRecovery.Close (Exit UsedAt)
open SlotModel (Ready Kept DataKept KernelState)
open Direct.FsRun (RuntimeTables poolWords)

open ProcessOutside.Exec (WithRam retained imageMemory sweepMemory_eq liveNeeded)
open ProcessOutside.Release.Live (area needed Needed)
open ProcessFiles (inodeInput poolOutside)
section
variable {R : Ram → Ram → Prop}
    (stack : ∀ {m r}, Frame ProcessOutside.Exec.Stack.kept m r → R m r)
include stack

private theorem stackProof (h : Avoid.OtherStep ProcessOutside.Exec.Stack.kept w e sig k a c o) :
    WithRam R (ExecLeafTick w e sig) k a c o := by
  obtain ⟨⟨log,skip⟩,rx⟩ := h
  exact ⟨⟨⟨log.mono fun _ hp => .inl hp,skip⟩,rx⟩,
    stack log.frame⟩

private theorem throughCall (sweeps : FileSweeps w e sig i (view a) R)
    (cut : CommitInput w e sig b k i ip j a) (other : i ≠ 0) :
    Resume.PlanCost e sig (WithRam R (ExecImageTick i w e sig)) (execImageCost i (view a)) j a
      (AtImageCall w e sig b i a) := by
  obtain ⟨_,_,_,here,_,_,_⟩ := cut.history
  have handler : KernelHandler w e sig := kernelHandler here.boot.2.1
  obtain ⟨owner,channels⟩ := cut.common.channels
  have ch : ChannelState (traceWith e sig b) j owner :=
    ⟨cut.seen,cut.common.roles,channels⟩
  obtain ⟨_,_,start⟩ := cut.ready
  have lead := (Avoid.followOther (i := j) ProcessOutside.Exec.Stack.input handler cut.selected.ready cut.selected.kernel
    (ProcessOutside.Exec.Stack.callSweep start) (.refl _)).map (Q := WithRam R (ExecLeafTick w e sig))
      (fun _ _ _ _ _ h => stackProof stack h)
  unfold execImageCost
  apply (lead.history.map (Q := WithRam R (ExecImageTick i w e sig)) (fun _ _ _ _ _ h => ⟨.inl (execLeafJournal h.1),h.2⟩)).bind
  rintro j₁ d ⟨beforeL,_,rd,sd,kd,dd,md,y,call,my⟩
  have before := beforeL.map (Q := Journal.Step w e sig) fun _ _ _ _ _ h => execLeafJournal h.1
  obtain ⟨covD,stateD,_⟩ := before.traced cut.state cut.covered
  have chD := ch.journal cut.state cut.covered before
  have fixD := ProcessDescriptors.Fixed.journal cut.common.fixed cut.seen cut.state cut.covered before
  have sweep := (sweeps (k := j₁) call cut.resources.tables handler rd sd my).recount call.cost
  apply (sweep.history.map (Q := WithRam R (ExecImageTick i w e sig))
    (fun _ _ _ _ _ h => ⟨.inr ⟨_,h.1⟩,h.2⟩)).bind
  rintro j₂ f ⟨middleS,_,rf,sf,kf,df,mf,z,out,mz⟩
  have middle := middleS.map fun _ _ _ _ _ h => h.1
  obtain ⟨covF,stateF,_⟩ := middle.traced stateD covD
  have chF := execSweepChannels middle stateD covD other chD my (call.tables cut.resources.tables)
    out mz
  have leJ := SlotModel.FaultDispatch.RolesCut.span_le before
  have leF := SlotModel.FaultDispatch.RolesCut.span_le middle
  have caller := cut.caller.extend leJ
    (BlockFrame.KernelSpan.span cut.state cut.covered before (fun hit => hit.1.kernel.priv.1))
  have fixF := ProcessDescriptors.Fixed.execSweep middle stateD covD fixD chD.seen caller my
    (call.tables cut.resources.tables) out mz
    (fun f hist => cut.excluded f (fun u lt c => hist u (by omega) c))
  have last := (Avoid.followOther (i := j₂) ProcessOutside.Exec.Stack.input handler rf sf
    (ProcessOutside.Exec.Stack.callImage call out) mz).map (Q := WithRam R (ExecLeafTick w e sig))
      (fun _ _ _ _ _ h => stackProof stack h)
  apply (last.history.map (Q := WithRam R (ExecImageTick i w e sig)) (fun _ _ _ _ _ h => ⟨.inl (execLeafJournal h.1),h.2⟩)).weaken
  rintro l c ⟨tailL,_,rc,sc,kc,dc,mc,t,img,mt⟩
  have tail := tailL.map (Q := Journal.Step w e sig) fun _ _ _ _ _ h => execLeafJournal h.1
  exact ⟨rc,sc,(kd.trans kf).trans kc,(dd.trans df).trans dc,mc.trans (mf.trans md),
    ⟨owner,chF.journal stateF covF tail⟩,
    ProcessDescriptors.Fixed.journal fixF chF.seen stateF covF tail,y,z,t,call,out,img,mt⟩

private theorem throughImage (sweeps : FileSweeps w e sig i (view a) R)
    (cut : CommitInput w e sig b k i ip j a)
    (other : i ≠ 0) (src : SlotModel.ProcessRun.ExecPre.InodeSource a.cpu.external n) (ordinary : n ≠ 2) :
    Resume.PlanCost e sig (WithRam R (ExecImageTick i w e sig)) (execImageCost i (view a)) j a
      (fun l c => ExecImageVisit w e sig b k i j a n l c ∧ AtImageCall w e sig b i a l c) := by
  apply (throughCall stack sweeps cut other).history.weaken
  rintro l c ⟨pathS,elapsed,h⟩
  have path := pathS.map (Q := ExecImageTick i w e sig) fun _ _ _ _ _ s => s.1
  obtain ⟨_,_,_,here,_,_,_⟩ := cut.history
  have hb := here.boot
  obtain ⟨rs,m,start⟩ := cut.ready
  obtain ⟨call,saved,load,surv⟩ :=
    h.payload (.ofReady start) (.ofReady start src ordinary)
  obtain ⟨cov,eq,_⟩ := path.traced cut.state cut.covered
  have steps := path.map (Q := KernelChecked w e sig) fun _ _ _ _ _ s =>
    (ExecImageTick.logged s).kernel
  have guarded := path.map (Q := RunService.GuardedCpu w e sig) fun _ _ _ _ _ s =>
    RunService.GuardedCpu.kernel hb.1 (ExecImageTick.logged s).kernel (ExecImageTick.logged s).safe
  have fr := h.callerFrame
  have sel := cut.selected
  have pt : Frame BootPT.area a.cpu.external c.cpu.external :=
    fr.mono fun _ hp => .inr (.inr (.inr (.inl hp)))
  have selected : Selected w e i c :=
    ⟨h.ready,h.kernel,sel.system.transfer h.kept.regs,h.ready.image sel.image pt,
      h.kept.root.trans sel.root,KernelChecked.memory steps sel.ready h.ready h.kept sel.memory,
      by rw [h.data.debugctl]; exact sel.off⟩
  have desc := UserRun.TableFrame.block steps
  have cond : UserRun.Conditions w sig l c :=
    ⟨⟨h.ready.present,h.ready.precise⟩,⟨by rw [h.kernel.ss]; rfl,by rw [h.kernel.ss]; rfl,
      by rw [h.mx]; exact cut.conditions.mxcsr⟩,cut.conditions.prior.block steps,
      desc.gdt cut.conditions.gdt⟩
  obtain ⟨dev,reg⟩ := cut.common.device.guarded hb cut.covered guarded
    (fr.mono fun _ hp => .inr (.inr (.inl hp))) cut.registered
  obtain ⟨owner,ch⟩ := h.channels
  have rt := h.tables cut.resources.tables
  have res := cut.resources.keep (y := c) rt
    (SlotModel.Schedule.resourceKernel hb.1 cut.resources.io cut.resources.dma steps)
    (fr.mono fun _ hp => execResourceBytes hp)
  exact ⟨⟨path,elapsed,cov,eq,call,⟨rs,m,saved⟩,load,fr,cut.peerFrame.trans surv,selected,
    h.data.ordinary cut.data,cond,⟨ch.roles,⟨owner,ch.channels⟩,rt.files,rt.balanced,rt.ends,
      cut.common.tables.trans desc,selected.memory,dev,h.fixed⟩,reg,res,ch.seen⟩,h⟩

end

theorem image (peer : i ≠ 1) (sweep : ProcessOutside.Release.Live.ExecSweep)
    (put : ProcessOutside.Release.Live.Put) (cut : CommitInput w e sig b k i ip j a)
    (other : i ≠ 0) (src : SlotModel.ProcessRun.ExecPre.InodeSource a.cpu.external n) (ordinary : n ≠ 2) :
    Resume.PlanCost e sig (ExecImageTick i w e sig) (execImageCost i (view a)) j a
      (fun l c => ExecImageVisit w e sig b k i j a n l c ∧ AtImageCall w e sig b i a l c ∧
        ReleasePath (traceWith e sig b) j l ∧ ProcessOutside.Release.Along (traceWith e sig b) j l) := by
  have run := throughImage (R := fun m r => ReleaseStep m r ∧ Frame (retained (imageMemory i (view a))) m r)
    (fun fr => ⟨ReleaseStep.files (fr.mono fun _ h => .inl (.inl (.inr h))),
      fr.mono fun _ h => .inr h.area⟩) (sweeps peer sweep put) cut other src ordinary
  apply (run.history.map (Q := ExecImageTick i w e sig) (fun _ _ _ _ _ tick => tick.1)).weaken
  rintro l c ⟨path,_,visit,call⟩
  obtain ⟨_,actual,ticks⟩ := path.traced cut.state cut.covered
  refine ⟨visit,call,ReleaseStep.path (fun t lo hi => (ticks t lo hi).2.1),?_⟩
  intro u live t lo hi
  rw [actual] at live
  obtain ⟨y,z,r,first,out,last,mt⟩ := call.route
  have needR : Needed r.ram u :=
    needed (mt.mem.mono fun _ hp => inodeInput (area hp)) (liveNeeded live)
  have needZ : Needed z.ram u := by
    rw [last.ram] at needR
    refine needed ((execCallFrame _ _).mono ?_) needR
    intro p hp
    have h := area hp
    unfold Window at h
    unfold Direct.FsRun.Records
    omega
  have final : Needed (imageMemory i (view a)) u := by
    rw [← sweepMemory_eq first,← out.ram]
    exact needZ
  have hit := ticks t lo hi
  rintro p (slot | pool)
  · exact hit.2.2 p ⟨u,final,slot⟩
  · exact SlotModel.ClockRow.checkedOutside (ExecImageTick.logged hit.1).kernel p
      (poolOutside cut.selected.ready.world pool)

end Kernel.Proofs.Direct.ProcessFilePool.ExecSweep
