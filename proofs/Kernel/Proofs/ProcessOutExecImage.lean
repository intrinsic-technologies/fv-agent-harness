import Kernel.Proofs.ProcessOutExecSweep
import Kernel.Proofs.AssemblyExecImage

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessOutside.Exec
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

omit [Kernel.Proofs.NetworkConfig] in
theorem inodeUpdate {m r : Ram} (fr : Frame (Window 0x222ae0 0x206800) m r) :
    ProcessFiles.Update m r := by
  have fields (q : Nat) (hq : q < 256) : ProcessFiles.Fields m r q := by
    apply ProcessFiles.Fields.of_slot hq
    apply fr.mono
    intro p hp
    have := inodeAddr_bounds hq
    unfold Window at hp ⊢
    omega
  refine ⟨fun q hq => fields q (by omega),?_⟩
  intro old
  have work := fields 3 (by decide)
  refine ⟨(work 24 32 (by decide)).symm.trans old.workParent,
    (work 40 40 (by decide)).symm.trans old.workName,?_⟩
  intro q lo hi used link
  have h := fields q hi
  have eq : inoParent m q = inoParent r q := h 24 32 (by decide)
  rw [← eq]
  exact old.linked q lo hi (fun z => used (h.id.symm.trans z)) (h.links.trans link)

def WithRam (R : Ram → Ram → Prop) (P : Check) : Check :=
  fun k x y o => P k x y o ∧ R x.cpu.external y.cpu.external

open SlotModel.FsRecovery.Close (Exit UsedAt)
open SlotModel (Ready DataKept KernelState)
open Direct.FsRun (RuntimeTables poolWords)

def Sweeps (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (i : Fin 16)
    (x : View) (R : Ram → Ram → Prop) : Prop :=
  ∀ {k b y}, SweepAt i x y → RuntimeTables w x.ram →
    KernelHandler w e sig → Ready w e b → KernelState b → Matches y (view b) →
    Resume.PlanCost e sig
      (WithRam R (ExecSweepTickS i (UsedAt (SlotModel.FsRecovery.Close.output y true 0x123fe98 i)) w e sig))
      (SlotModel.FsRecovery.Close.cost y true 0x123fe98 i) k b
      (fun _ c => Ready w e c ∧ KernelState c ∧ SlotModel.Kept b c ∧ DataKept b c ∧
        c.cpu.MXCSR = b.cpu.MXCSR ∧ ∃ z, Exit y true 0x123fe98 0x201c26 i poolWords z ∧
          Matches z (view c))

section
variable {R : Ram → Ram → Prop}
    (stack : ∀ {m r}, Frame (Window 0x222ae0 0x206800) m r → R m r)
include stack

theorem stackTick (h : Avoid.OtherStep Stack.kept w e sig k a c o) :
    WithRam R (ExecLeafTick w e sig) k a c o := by
  obtain ⟨⟨log,skip⟩,rx⟩ := h
  exact ⟨⟨⟨log.mono (fun _ hp => .inl hp),skip⟩,rx⟩,
    stack (log.frame.mono fun _ hp => .inr hp)⟩

theorem imageCallBy (sweeps : Sweeps w e sig i (view a) R)
    (cut : CommitInput w e sig b k i ip j a) (other : i ≠ 0) :
    Resume.PlanCost e sig (WithRam R (ExecImageTickS i w e sig)) (execImageCost i (view a)) j a
      (AtImageCall w e sig b i a) := by
  obtain ⟨_,_,_,here,_,_,_⟩ := cut.history
  have handler : KernelHandler w e sig := kernelHandler here.boot.2.1
  obtain ⟨owner,channels⟩ := cut.common.channels
  have ch : ChannelState (traceWith e sig b) j owner :=
    ⟨cut.seen,cut.common.roles,channels⟩
  obtain ⟨_,_,start⟩ := cut.ready
  have lead := (Avoid.followOther (i := j) Stack.input handler cut.selected.ready cut.selected.kernel
    (Stack.callSweep start) (.refl _)).map (Q := WithRam R (ExecLeafTick w e sig))
      (fun _ _ _ _ _ h => stackTick stack h)
  unfold execImageCost
  apply (lead.history.map (Q := WithRam R (ExecImageTickS i w e sig)) (fun _ _ _ _ _ h => ⟨.inl h.1,h.2⟩)).bind
  rintro j₁ d ⟨beforeL,_,rd,sd,kd,dd,md,y,call,my⟩
  have before := beforeL.map (Q := Journal.Step w e sig) fun _ _ _ _ _ h => execLeafJournal h.1
  obtain ⟨covD,stateD,_⟩ := before.traced cut.state cut.covered
  have chD := ch.journal cut.state cut.covered before
  have fixD := ProcessDescriptors.Fixed.journal cut.common.fixed cut.seen cut.state cut.covered before
  have sweep := (sweeps (k := j₁) call cut.resources.tables handler rd sd my).recount call.cost
  apply (sweep.history.map (Q := WithRam R (ExecImageTickS i w e sig))
    (fun _ _ _ _ _ h => ⟨.inr ⟨_,h.1⟩,h.2⟩)).bind
  rintro j₂ f ⟨middleS,_,rf,sf,kf,df,mf,z,out,mz⟩
  have middle := middleS.map fun _ _ _ _ _ h => ExecSweepTickS.old h.1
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
  have last := (Avoid.followOther (i := j₂) Stack.input handler rf sf
    (Stack.callImage call out) mz).map (Q := WithRam R (ExecLeafTick w e sig))
      (fun _ _ _ _ _ h => stackTick stack h)
  apply (last.history.map (Q := WithRam R (ExecImageTickS i w e sig)) (fun _ _ _ _ _ h => ⟨.inl h.1,h.2⟩)).weaken
  rintro l c ⟨tailL,_,rc,sc,kc,dc,mc,t,img,mt⟩
  have tail := tailL.map (Q := Journal.Step w e sig) fun _ _ _ _ _ h => execLeafJournal h.1
  exact ⟨rc,sc,(kd.trans kf).trans kc,(dd.trans df).trans dc,mc.trans (mf.trans md),
    ⟨owner,chF.journal stateF covF tail⟩,
    ProcessDescriptors.Fixed.journal fixF chF.seen stateF covF tail,y,z,t,call,out,img,mt⟩

theorem imageRouteBy (sweeps : Sweeps w e sig i (view a) R)
    (cut : CommitInput w e sig b k i ip j a)
    (other : i ≠ 0) (src : SlotModel.ProcessRun.ExecPre.InodeSource a.cpu.external n) (ordinary : n ≠ 2) :
    Resume.PlanCost e sig (WithRam R (ExecImageTickS i w e sig)) (execImageCost i (view a)) j a
      (fun l c => ExecImageVisit w e sig b k i j a n l c ∧ AtImageCall w e sig b i a l c) := by
  apply (imageCallBy stack sweeps cut other).history.weaken
  rintro l c ⟨pathS,elapsed,h⟩
  have path := pathS.map (Q := ExecImageTick i w e sig) fun _ _ _ _ _ s => ExecImageTickS.old s.1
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

theorem imageRoute (cert : Release.ExecSweep) (put : InodePut) (cut : CommitInput w e sig b k i ip j a)
    (other : i ≠ 0) (src : SlotModel.ProcessRun.ExecPre.InodeSource a.cpu.external n) (ordinary : n ≠ 2) :
    Resume.PlanCost e sig (WithUpdate (ExecImageTickS i w e sig)) (execImageCost i (view a)) j a
      (fun l c => ExecImageVisit w e sig b k i j a n l c ∧ AtImageCall w e sig b i a l c) := by
  refine imageRouteBy (R := ProcessFiles.Update) inodeUpdate ?_ cut other src ordinary
  intro k b y call tables handler ready seg mt
  exact sweepPlan cert put call tables handler ready seg mt

end Kernel.Proofs.Direct.ProcessOutside.Exec
