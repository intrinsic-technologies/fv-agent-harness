import Kernel.Proofs.AssemblyDriverFramedOrigin
import Kernel.Proofs.AssemblyPhysicalSeek

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.SysTransition.Driver.Framed
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
open Kernel.Proofs.Direct.SlotModel.SysTransition
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {a b c : PlatformState} {i : Fin 16} {k l n j : Nat} {ip : Addr} {o : StepObs}
  {x : View} {Q : View → Prop}

open NetRun.DenialVisit
open TrapLanding.Debug

def Step (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun k a c o => Checked.Step w e sig k a c o ∧ Frame Words a.cpu.external c.cpu.external ∧
    (KernelInterruption w e sig k a c o ∨
      Direct.LoaderBoundary.Avoids BootRows (storesAt e (raiseSignal (sig k) a)))

omit [Kernel.Proofs.NetworkConfig] in
theorem protectedRows {xs : List (Addr × UInt8)} (log : Direct.LoaderBoundary.Avoids Protected xs) :
    Direct.LoaderBoundary.Avoids BootRows xs := by
  apply log.mono
  intro q row
  have := row.bounds
  exact .inl (.inl (.inr (.inr ⟨by omega,by omega⟩)))

theorem Step.guarded (h : Step w e sig k a c o) (hw : valid w) :
    RunService.GuardedCpu w e sig k a c o := h.1.guarded hw

theorem Step.path (path : Span e sig (Step w e sig) k a l c) :
    Span e sig (History.Step w e sig) k a l c :=
  Checked.Step.path (path.map fun _ _ _ _ _ s => s.1)

theorem Step.interrupt (h : SlotModel.KernelInterruption w e sig k a c o)
    (hw : valid w) (skip : Registry.PC.skip a) (control : RunControl a)
    (other : a.cpu.RIP ≠ FsRun.lm.rxCopyEntryPc) : Step w e sig k a c o :=
  ⟨Checked.Step.interrupt h hw skip control other,
    h.stable.mono (fun p hp => Inputs.stable hw (Words.input p hp)),.inl h⟩

theorem Step.passiveFrame (h : Step w e sig k a c o) :
    Frame PassiveBytes a.cpu.external c.cpu.external := by
  intro p hp
  rcases fromGuard hp with guard | words
  · exact h.1.1.1.request.guards p guard
  · exact h.2.1 p words

theorem Step.configFrame (h : Step w e sig k a c o) :
    Frame (Window 0x62a9c0 22) a.cpu.external c.cpu.external :=
  h.2.1.mono fun _ hp => .inr (.inr (.inr (.inr (.inr hp))))

theorem entryFrame (h : Visits.DriverPC.Guard e sig (Logged.Checked w e sig) k a c o) :
    Frame Inputs a.cpu.external c.cpu.external := by
  have phy : Physical w e sig k a c o := h.1.1.1.1.1
  exact phy.passage.inputs

def Cursor (w : InitialWorld) (e : PlatformEnv) (a : PlatformState)
    (Q : View → Prop) : Resume.Assertion Nat :=
  fun n _ b => SlotModel.Ready w e b ∧ SlotModel.KernelState b ∧
    SlotModel.Kept a b ∧ SlotModel.DataKept a b ∧
    ∃ x, Safe.Proof n x Q ∧ Matches x (view b)

theorem normal :
    Resume.Normal e sig (Step w e sig) (Resume.Eligible sig) (Cursor w e a Q)
      (fun n m => n = m+1) (fun n => n = 0) := by
  rintro n k b ⟨h,seg,keep,data,x,proof,mt⟩ more blocked
  cases proof with
  | done => exact (more rfl).elim
  | @issue n x _ pc op site hpc guard safe cont =>
    have raised := h.raise (sig k)
    have clear : ¬ Resume.Pending (raiseSignal (sig k) b) :=
      fun p => blocked ⟨p,raised.free,raised.run.movss⟩
    have atSite : b.cpu.RIP = pc := mt.pc.trans hpc
    obtain ⟨guard',eq⟩ := site.1.original.stable mt guard
    obtain ⟨c,o,edge,tracked,post,res,carry,t,issue,svc⟩ :=
      SlotModel.ordinary (op := op) h clear (atSite.symm ▸ site.1.original) guard'
    have ret : SlotModel.Retirement w e sig k b c o op :=
      ⟨h,seg.segments,clear,atSite.symm ▸ site.1.original,guard',tracked,t,issue,svc⟩
    rw [eq] at issue res
    have log := safe (reading e sig op k b)
    have miss : StoresAvoid Driver.Miss e sig k b := by
      intro q v mem bad
      rw [issue.log] at mem
      exact log.2 q v mem (.inl (.inr bad))
    have fr := issueFrame issue h.world svc History.protectedInput
      (log.mono (fun _ hp => .inl (.inl hp))).2
    have words := issueFrame issue h.world svc Words.input (log.mono (fun _ hp => .inr hp)).2
    have chk : RequestStep w e sig k b c o :=
      ⟨⟨.inr ⟨op,ret⟩,SlotModel.LoaderBoundary.beforeStore issue log.1⟩,
        fr.mono fun _ hp => .inl hp⟩
    have hist : History.Step w e sig k b c o :=
      ⟨chk,fun hit => site.1.skip (atSite.symm.trans hit),ret.mxcsrOf site.1.mxcsr,
        fr.mono (fun _ hp => .inr hp),⟨fun _ => ret.site.bytes.1,h.masked⟩⟩
    exact ⟨n,c,o,rfl,edge,
      ⟨⟨⟨hist,miss⟩,fun hit => site.2 (atSite.symm.trans hit)⟩,words,
        .inr (by rw [issue.log]; exact protectedRows log)⟩,
      ⟨post,ret.kernel seg,keep.trans ret.kept,data.trans ret.data,_,cont _,(mt.apply _).trans res⟩,carry⟩

theorem pauses (he : EnvValid c6iMetalLayout e) :
    Resume.Pauses e sig (Step w e sig) (Resume.Eligible sig) (Cursor w e a Q)
      (fun n => n = 0) := by
  rintro n k b ⟨h,seg,keep,data,x,proof,mt⟩ more go
  have ip : inText b.cpu.RIP ∧ Registry.PC.skip b ∧ b.cpu.RIP ≠ FsRun.lm.rxCopyEntryPc := by
    cases proof with
    | done => exact (more rfl).elim
    | @issue _ _ _ pc _ site hpc _ _ _ =>
      have eq : b.cpu.RIP = pc := mt.pc.trans hpc
      unfold Registry.PC.skip
      rw [eq]
      exact ⟨site.1.original.bytes.1,site.1.skip,site.2⟩
  obtain ⟨d,c,o,r,p⟩ := SlotModel.kernelHandler he h seg.segments ip.1 go
  obtain ⟨same,res⟩ := SlotModel.Kept.resume h p.ready p.trip p.mx
  have no : Registry.PC.skip d ∧ d.cpu.RIP ≠ FsRun.lm.rxCopyEntryPc := by
    unfold Registry.PC.skip
    rw [p.trip.delivery.rip]
    decide
  have entered : RunControl d := by
    refine ⟨?_,?_⟩
    · intro _
      rw [p.trip.delivery.rip]
      exact ⟨by decide,by decide⟩
    · have eq := SlotModel.stepCpu p.trip.enter (RunNmi.uniform_enter p.prepared).1
      exact (congrArg interruptFlag eq).trans (RunNmi.enter_masked e _)
  exact ⟨_,c,p.trip.detour
    (Step.interrupt (.enter p) h.world ip.2.1 ⟨fun _ => ip.1,h.masked⟩ ip.2.2)
    (Step.interrupt (.leave p) h.world no.1 entered no.2),
    ⟨p.ready,p.kernel seg,keep.trans same,data.trans p.data,x,proof,mt.trans res⟩,p.consumes⟩

theorem follow (he : EnvValid c6iMetalLayout e) (sel : SlotModel.Selected w e i a)
    (proof : Safe.Proof n x Q) (mt : Matches x (view a)) :
    Resume.PlanCost e sig (Step w e sig) n k a (fun _ c =>
      SlotModel.Selected w e i c ∧ SlotModel.Kept a c ∧ SlotModel.DataKept a c ∧
      ∃ y, Q y ∧ Matches y (view c)) := by
  have init : Cursor w e a Q n k a := ⟨sel.ready,sel.kernel,.refl _,.refl _,x,proof,mt⟩
  have run : Resume.PlanCost e sig (Step w e sig) n k a (fun _ c =>
      SlotModel.Ready w e c ∧ SlotModel.KernelState c ∧ SlotModel.Kept a c ∧
      SlotModel.DataKept a c ∧ ∃ y, Q y ∧ Matches y (view c)) := by
    refine .segment (Inv := Cursor w e a Q) (G := Resume.Eligible sig)
      (Next := fun n m => n = m+1) (Done := fun n => n = 0) init normal (pauses he)
      id (fun step => step) (fun done => done) ?_
    rintro _ _ _ rfl ⟨post,sc,kept,data,y,fin,my⟩
    cases fin with
    | done out => exact ⟨post,sc,kept,data,y,out,my⟩
  apply run.history.weaken
  rintro _ c ⟨path,_,post,sc,kept,data,out⟩
  have steps := History.Step.path (Step.path path)
  have image := post.image sel.image (RequestStep.tables steps)
  have mem := SlotModel.KernelChecked.memory (RequestStep.path steps) sel.ready post kept sel.memory
  exact ⟨⟨post,sc,sel.system.transfer kept.regs,image,kept.root.trans sel.root,mem,
    by rw [data.debugctl]; exact sel.off⟩,kept,data,out⟩

end Kernel.Proofs.Direct.SlotModel.SysTransition.Driver.Framed
