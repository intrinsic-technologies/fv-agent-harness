import Kernel.Proofs.AssemblyDriverFramedPlan
import Kernel.Proofs.ProcessFilesEntry
import Kernel.Proofs.UserCopyDispatchOrdinary
import Kernel.Proofs.UserCopyDispatchOrigin

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.SysTransition.Driver.Framed.FilePC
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

open Kernel.Proofs.Direct.ProcessFiles (Before WithBefore)

def Mark (pc : Addr) (op : Form) : Prop := NetRun.Pid.Checked pc op ∧ Before pc

omit [Kernel.Proofs.NetworkConfig] in
theorem stamp (pc : Addr) (op : Form) (site : SlotModel.Site pc op)
    (ok : (pc == 0x202310) = false) (mx : ∀ s, (op.book s).MXCSR = s.MXCSR)
    (other : (pc == 0x205b90 || pc == 0x200cae) = false) :
    Mark pc op := by
  have miss : Before pc := by
    refine ⟨?_,?_⟩ <;> intro hit <;> subst pc <;> revert other <;> decide
  exact ⟨⟨History.stamp pc op site ok mx,miss.1⟩,miss⟩

abbrev Proof := Direct.LoaderBoundary.AvoidCert Framed.Protected Mark

def Cursor (w : InitialWorld) (e : PlatformEnv) (a : PlatformState)
    (Q : View → Prop) : Resume.Assertion Nat :=
  fun n _ b => SlotModel.Ready w e b ∧ SlotModel.KernelState b ∧
    SlotModel.Kept a b ∧ SlotModel.DataKept a b ∧
    ∃ x, Proof n x Q ∧ Matches x (view b)

theorem normal :
    Resume.Normal e sig (WithBefore (Step w e sig)) (Resume.Eligible sig) (Cursor w e a Q)
      (fun n m => n = m+1) (fun n => n = 0) := by
  rintro n k b ⟨h,seg,keep,data,x,proof,mt⟩ more blocked
  cases proof with
  | done => exact (more rfl).elim
  | @issue n x _ pc op site hpc guard safe cont =>
    have raised := h.raise (sig k)
    have clear : ¬ Resume.Pending (raiseSignal (sig k) b) :=
      fun p => blocked ⟨p,raised.free,raised.run.movss⟩
    have atSite : b.cpu.RIP = pc := mt.pc.trans hpc
    obtain ⟨guard',eq⟩ := site.1.1.original.stable mt guard
    obtain ⟨c,o,edge,tracked,post,res,carry,t,issue,svc⟩ :=
      SlotModel.ordinary (op := op) h clear (atSite.symm ▸ site.1.1.original) guard'
    have ret : SlotModel.Retirement w e sig k b c o op :=
      ⟨h,seg.segments,clear,atSite.symm ▸ site.1.1.original,guard',tracked,t,issue,svc⟩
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
      ⟨chk,fun hit => site.1.1.skip (atSite.symm.trans hit),ret.mxcsrOf site.1.1.mxcsr,
        fr.mono (fun _ hp => .inr hp),⟨fun _ => ret.site.bytes.1,h.masked⟩⟩
    exact ⟨n,c,o,rfl,edge,
      ⟨⟨⟨⟨hist,miss⟩,fun hit => site.1.2 (atSite.symm.trans hit)⟩,words,
        .inr (by rw [issue.log]; exact protectedRows log)⟩,atSite.symm ▸ site.2⟩,
      ⟨post,ret.kernel seg,keep.trans ret.kept,data.trans ret.data,_,cont _,(mt.apply _).trans res⟩,carry⟩

theorem pauses (he : EnvValid c6iMetalLayout e) :
    Resume.Pauses e sig (WithBefore (Step w e sig)) (Resume.Eligible sig) (Cursor w e a Q)
      (fun n => n = 0) := by
  rintro n k b ⟨h,seg,keep,data,x,proof,mt⟩ more go
  have ip : inText b.cpu.RIP ∧ Registry.PC.skip b ∧ Before b.cpu.RIP := by
    cases proof with
    | done => exact (more rfl).elim
    | @issue _ _ _ pc _ site hpc _ _ _ =>
      have eq : b.cpu.RIP = pc := mt.pc.trans hpc
      unfold Registry.PC.skip
      rw [eq]
      exact ⟨site.1.1.original.bytes.1,site.1.1.skip,site.2⟩
  obtain ⟨d,c,o,r,p⟩ := SlotModel.kernelHandler he h seg.segments ip.1 go
  obtain ⟨same,res⟩ := SlotModel.Kept.resume h p.ready p.trip p.mx
  have no : Registry.PC.skip d ∧ Before d.cpu.RIP := by
    unfold Registry.PC.skip
    rw [p.trip.delivery.rip]
    unfold Before
    decide
  have entered : RunControl d := by
    refine ⟨?_,?_⟩
    · intro _
      rw [p.trip.delivery.rip]
      exact ⟨by decide,by decide⟩
    · have eq := SlotModel.stepCpu p.trip.enter (RunNmi.uniform_enter p.prepared).1
      exact (congrArg interruptFlag eq).trans (RunNmi.enter_masked e _)
  exact ⟨_,c,p.trip.detour
    ⟨Step.interrupt (.enter p) h.world ip.2.1 ⟨fun _ => ip.1,h.masked⟩ ip.2.2.1,ip.2.2⟩
    ⟨Step.interrupt (.leave p) h.world no.1 entered no.2.1,no.2⟩,
    ⟨p.ready,p.kernel seg,keep.trans same,data.trans p.data,x,proof,mt.trans res⟩,p.consumes⟩

theorem follow (he : EnvValid c6iMetalLayout e) (sel : SlotModel.Selected w e i a)
    (proof : Proof n x Q) (mt : Matches x (view a)) :
    Resume.PlanCost e sig (WithBefore (Step w e sig)) n k a (fun _ c =>
      SlotModel.Selected w e i c ∧ SlotModel.Kept a c ∧ SlotModel.DataKept a c ∧
      ∃ y, Q y ∧ Matches y (view c)) := by
  have init : Cursor w e a Q n k a := ⟨sel.ready,sel.kernel,.refl _,.refl _,x,proof,mt⟩
  have run : Resume.PlanCost e sig (WithBefore (Step w e sig)) n k a (fun _ c =>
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
  have steps := History.Step.path (Step.path (path.map fun _ _ _ _ _ t => t.1))
  have image := post.image sel.image (RequestStep.tables steps)
  have mem := SlotModel.KernelChecked.memory (RequestStep.path steps) sel.ready post kept sel.memory
  exact ⟨⟨post,sc,sel.system.transfer kept.regs,image,kept.root.trans sel.root,mem,
    by rw [data.debugctl]; exact sel.off⟩,kept,data,out⟩

end Kernel.Proofs.Direct.SlotModel.SysTransition.Driver.Framed.FilePC

namespace Kernel.Proofs.Direct.SlotModel.SysTransition.Driver.Framed.FilePC
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open Direct.LoaderBoundary (AvoidCert)
open Direct.CopyGuard.Dispatch (cost freshCost protectedFramed sameMx)
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

omit [Kernel.Proofs.NetworkConfig] in
theorem check {pc : Addr} {op : Form} (site : SlotModel.Site pc op)
    (ok : (pc == 0x202310 || pc == 0x205b90 || pc == 0x200cae) = false)
    (mx : ∀ s, (op.book s).MXCSR = s.MXCSR) : Mark pc op := by
  refine stamp _ _ site ?_ mx ?_
  · by_cases hit : pc = 0x202310
    · subst pc; revert ok; decide
    simpa using hit
  · by_cases hit : pc = 0x205b90
    · subst pc; revert ok; decide
    by_cases ret : pc = 0x200cae
    · subst pc; revert ok; decide
    simp
    exact ⟨hit,ret⟩

copy_replay Kernel.Proofs.FileDriver [
  Kernel.Proofs.Direct.NetRun.Pid.Checked =>
    Kernel.Proofs.Direct.SlotModel.SysTransition.Driver.Framed.FilePC.Mark,
  Kernel.Proofs.Direct.NetRun.Pid.stamp =>
    Kernel.Proofs.Direct.SlotModel.SysTransition.Driver.Framed.FilePC.stamp
] in Kernel.Proofs.Direct.SlotModel.SysTransition.Driver.Framed.LoaderBoundary.protectedOrigin

copy_replay Kernel.Proofs.FileRoutes [
  Kernel.Proofs.Direct.CopyGuard.Dispatch.BodySite =>
    Kernel.Proofs.Direct.SlotModel.SysTransition.Driver.Framed.FilePC.Mark,
  Kernel.Proofs.Direct.CopyGuard.Dispatch.BodySite.mk =>
    Kernel.Proofs.Direct.SlotModel.SysTransition.Driver.Framed.FilePC.check
] in Kernel.Proofs.Direct.CopyGuard.Dispatch.ordinary

theorem dispatch {s : TraceStates} {j : Nat} {i : Fin 16} {ip : Addr} {x : View}
    (src : Origin s j i ip x) (small : (regRax (s j).cpu).toNat < 34) :
    Proof (freshCost (regRax (s j).cpu).toNat) x (fun z =>
      ∃ y, Fresh i x y ∧ SysTransition.Handler y (regRax (s j).cpu).toNat 0x200cae z) := by
  unfold freshCost
  apply AvoidCert.bind
    (Kernel.Proofs.FileDriver.Kernel.Proofs.Direct.SlotModel.SysTransition.Driver.Framed.LoaderBoundary.protectedOrigin src)
  intro y fresh
  have saved := (fresh.user _ src.regs).1
  have route := Kernel.Proofs.FileRoutes.Kernel.Proofs.Direct.CopyGuard.Dispatch.ordinary
    fresh.toCaller (by rw [saved]; exact small)
  rw [saved] at route
  obtain ⟨m,eq,F,one,tail⟩ := route
  rw [eq,Nat.add_comm 1]
  cases one with
  | issue site pc guard avoid cont =>
    obtain ⟨rfl,rfl⟩ := site
    refine .issue (check ip208280 rfl sameMx) pc guard
      (fun q => (avoid q).mono protectedFramed) ?_
    intro q
    cases cont q with
    | done h =>
      exact ((tail _ h).mono protectedFramed).weaken (fun _ result => ⟨y,fresh,result⟩)

end Kernel.Proofs.Direct.SlotModel.SysTransition.Driver.Framed.FilePC
