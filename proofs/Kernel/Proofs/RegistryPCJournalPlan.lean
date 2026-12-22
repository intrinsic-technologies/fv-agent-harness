import Kernel.Proofs.RegistryPCJournal
import Kernel.Proofs.SlotModelTables
import Kernel.Proofs.FsRunEdges
import Kernel.Proofs.RegistryPCSpan
import Kernel.Proofs.ScheduleRunNmi

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Registry.PC.Journal
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Direct
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Nat}
variable {a b c d : PlatformState} {o r : StepObs} {n : Nat} {x : View} {Q : View → Prop}

open Direct.SlotModel
open Direct.LoaderBoundary (Avoids)

structure Logged (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (k : Nat) (a c : PlatformState) (o : StepObs) : Prop where
  kernel : KernelChecked w e sig k a c o
  safe : NicExec.SafeJournal (storesAt e (raiseSignal (sig k) a))
  roles : Frame roleBytes a.cpu.external c.cpu.external
  files : Frame fileBytes a.cpu.external c.cpu.external
  mxcsr : c.cpu.MXCSR = a.cpu.MXCSR
  control : RunControl a

abbrev Step (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  protect (Logged w e sig)

theorem entered (p : KernelPause w e sig i a d c o r) : RunControl d := by
  refine ⟨?_,?_⟩
  · intro _
    rw [p.trip.delivery.rip]
    exact ⟨by decide,by decide⟩
  · have eq := SlotModel.stepCpu p.trip.enter (RunNmi.uniform_enter p.prepared).1
    exact (congrArg interruptFlag eq).trans (RunNmi.enter_masked e _)

theorem pause (p : KernelInterruption w e sig i a c o) (control : RunControl a) :
    Logged w e sig i a c o := by
  have hw : valid w := by
    cases p with
    | enter hit => exact hit.before.world
    | leave hit => exact hit.before.world
  have fr : Frame kept a.cpu.external c.cpu.external :=
    p.stable.mono fun _ hp => Inputs.stable hw (kept_input hp)
  refine ⟨.inl p,?_,fr.mono (fun _ hp => .inl hp),fr.mono (fun _ hp => .inr hp),p.mxcsr,control⟩
  cases p with
  | enter hit => exact .enter hit.trip.delivery
  | leave hit => exact .leave hit.trip.restore

theorem logged {op : Form} {eff : Direct.Effect} {t : BusCpu}
    (ret : Retirement w e sig i a c o op)
    (issue : Issued e (raiseSignal (sig i) a) t eff)
    (svc : Nmi.LiveServiced w e (raiseSignal (sig i) a) t c o)
    (safe : Avoids kept eff.write.journal)
    (mx : ∀ s : X86.State Unit, (op.book s).MXCSR = s.MXCSR) :
    Logged w e sig i a c o := by
  have fr := SlotModel.SysTransition.issueFrame (P := kept) issue ret.before.world svc
    (fun _ hp => kept_input hp) safe.2
  exact ⟨.inr ⟨op,ret⟩,issue.log.symm ▸ safe.1,
    fr.mono (fun _ hp => .inl hp),fr.mono (fun _ hp => .inr hp),ret.mxcsrOf mx,
    ⟨fun _ => ret.site.bytes.1,ret.before.masked⟩⟩

def KernelCursor (w : InitialWorld) (e : PlatformEnv) (b : PlatformState)
    (Q : View → Prop) : Resume.Assertion Nat :=
  fun n _ c => Ready w e c ∧ KernelState c ∧ Kept b c ∧ DataKept b c ∧
      c.cpu.MXCSR = b.cpu.MXCSR ∧ ∃ x, Journal.Cert n x Q ∧ Matches x (view c)

theorem kernelNormal :
    Resume.Normal e sig (Step w e sig) (Resume.Eligible sig) (KernelCursor w e b Q)
      (fun n m => n = m+1) (fun n => n = 0) := by
  rintro n k a ⟨h,seg,kept,data,mx,x,proof,mt⟩ more blocked
  cases proof with
  | done => exact (more rfl).elim
  | @issue n x _ pc op site hpc guard safe cont =>
    have raised := h.raise (sig k)
    have clear : ¬ Resume.Pending (raiseSignal (sig k) a) :=
      fun p => blocked ⟨p,raised.free,raised.run.movss⟩
    have atSite : a.cpu.RIP = pc := mt.pc.trans hpc
    obtain ⟨guard',eq⟩ := site.original.site.stable mt guard
    obtain ⟨c,o,edge,tracked,post,res,carry,t,issue,svc⟩ :=
      ordinary (op := op) h clear (atSite.symm ▸ site.original.site) guard'
    rw [eq] at res
    have ret : Retirement w e sig k a c o op :=
      ⟨h,seg.segments,clear,atSite.symm ▸ site.original.site,guard',tracked,t,issue,svc⟩
    rw [eq] at issue
    exact ⟨n,c,o,rfl,edge,⟨logged ret issue svc (safe _) site.original.stable,fun eq => site.skip (atSite.symm.trans eq)⟩,
      ⟨post,ret.kernel seg,kept.trans ret.kept,
        data.trans ret.data,(ret.mxcsrOf site.original.stable).trans mx,_,cont _,(mt.apply _).trans res⟩,carry⟩

theorem kernelPauses (handler : KernelHandler w e sig) :
    Resume.Pauses e sig (Step w e sig) (Resume.Eligible sig) (KernelCursor w e b Q)
      (fun n => n = 0) := by
  rintro n k a ⟨h,seg,kept,data,mx,x,proof,mt⟩ more go
  have no : skip a := fun eq => (Journal.Cert.mx proof).next more (mt.pc.symm.trans eq)
  have ip : inText a.cpu.RIP := by
    cases proof with
    | done => exact (more rfl).elim
    | @issue _ _ _ pc _ site hpc _ _ _ =>
      have atSite : a.cpu.RIP = pc := mt.pc.trans hpc
      rw [atSite]
      exact site.original.site.bytes.1
  obtain ⟨d,c,o,r,p⟩ := handler h seg.segments ip go
  obtain ⟨keep,res⟩ := Kept.resume h p.ready p.trip p.mx
  exact ⟨_,c,detour p.trip no (pause (.enter p) ⟨fun _ => ip,h.masked⟩)
    (pause (.leave p) (entered p)),
    ⟨p.ready,p.kernel seg,kept.trans keep,data.trans p.data,
      (Direct.Schedule.pauses_mxcsr p.kernelDetour.span).trans mx,x,proof,mt.trans res⟩,p.consumes⟩

theorem follow (handler : KernelHandler w e sig) (h : Ready w e b) (seg : KernelState b)
    (proof : Journal.Cert n x Q) (mt : Matches x (view b)) :
    Resume.PlanCost e sig (Step w e sig) n i b
      (fun _ c => Ready w e c ∧ KernelState c ∧ Kept b c ∧ DataKept b c ∧
      c.cpu.MXCSR = b.cpu.MXCSR ∧ ∃ y, Q y ∧ Matches y (view c)) := by
  have start : KernelCursor w e b Q n i b := ⟨h,seg,.refl _,.refl _,rfl,x,proof,mt⟩
  refine .segment (Inv := KernelCursor w e b Q) (G := Resume.Eligible sig) (Next := fun n m => n = m+1)
    (Done := fun n => n = 0) start kernelNormal (kernelPauses handler) id (fun step => step) (fun done => done) ?_
  rintro _ _ _ rfl ⟨post,sc,kept,data,mx,y,fin,my⟩
  cases fin with
  | done result => exact ⟨post,sc,kept,data,mx,y,result,my⟩

end Kernel.Proofs.Registry.PC.Journal
