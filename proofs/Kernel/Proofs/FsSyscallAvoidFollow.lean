import Kernel.Proofs.RegistryPCJournalPlan
import Kernel.Proofs.ProcessRingsRows

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Registry.PC.Avoid
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Direct
open Direct.LoaderBoundary (Avoids AvoidCert)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

open Direct.SlotModel

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Nat}
variable {a b c d : PlatformState} {o r : StepObs} {n : Nat} {x : View} {Q : View → Prop}
  {P : Addr → Prop}

abbrev Cert (P : Addr → Prop) := AvoidCert P (PC.Site Mx.Fixed)

structure Logged (P : Addr → Prop) (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (k : Nat) (a c : PlatformState) (o : StepObs) : Prop where
  kernel : KernelChecked w e sig k a c o
  safe : NicExec.SafeJournal (storesAt e (raiseSignal (sig k) a))
  frame : Frame P a.cpu.external c.cpu.external
  mxcsr : c.cpu.MXCSR = a.cpu.MXCSR
  control : RunControl a
  rowStores : KernelInterruption w e sig k a c o ∨
    Avoids (fun q => P q ∧ BootRows q) (storesAt e (raiseSignal (sig k) a))

theorem Logged.mono {T : Addr → Prop} (h : Logged P w e sig i a c o)
    (sub : ∀ q, T q → P q) : Logged T w e sig i a c o :=
  ⟨h.kernel,h.safe,h.frame.mono sub,h.mxcsr,h.control,
    h.rowStores.imp_right fun log => log.mono fun q hq => ⟨sub q hq.1,hq.2⟩⟩

abbrev Step (P : Addr → Prop) (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  protect (Logged P w e sig)

theorem pause (inp : ∀ p, P p → Inputs p) (p : KernelInterruption w e sig i a c o)
    (control : RunControl a) : Logged P w e sig i a c o := by
  have hw : valid w := by
    cases p with
    | enter hit => exact hit.before.world
    | leave hit => exact hit.before.world
  have fr : Frame P a.cpu.external c.cpu.external :=
    p.stable.mono fun _ hp => Inputs.stable hw (inp _ hp)
  refine ⟨.inl p,?_,fr,p.mxcsr,control,.inl p⟩
  cases p with
  | enter hit => exact .enter hit.trip.delivery
  | leave hit => exact .leave hit.trip.restore

theorem logged (inp : ∀ p, P p → Inputs p) {op : Form} {eff : Direct.Effect} {t : BusCpu}
    (ret : Retirement w e sig i a c o op)
    (issue : Issued e (raiseSignal (sig i) a) t eff)
    (svc : Nmi.LiveServiced w e (raiseSignal (sig i) a) t c o)
    (safe : Avoids P eff.write.journal)
    (mx : ∀ s : X86.State Unit, (op.book s).MXCSR = s.MXCSR) :
    Logged P w e sig i a c o := by
  have fr := SlotModel.SysTransition.issueFrame (P := P) issue ret.before.world svc
    (fun _ hp => inp _ hp) safe.2
  exact ⟨.inr ⟨op,ret⟩,issue.log.symm ▸ safe.1,fr,ret.mxcsrOf mx,
    ⟨fun _ => ret.site.bytes.1,ret.before.masked⟩,
    .inr (by rw [issue.log]; exact safe.mono fun _ h => h.1)⟩

def KernelCursor (P : Addr → Prop) (w : InitialWorld) (e : PlatformEnv) (b : PlatformState)
    (Q : View → Prop) : Resume.Assertion Nat :=
  fun n _ c => Ready w e c ∧ KernelState c ∧ Kept b c ∧ DataKept b c ∧
      c.cpu.MXCSR = b.cpu.MXCSR ∧ ∃ x, Cert P n x Q ∧ Matches x (view c)

theorem kernelNormal (inp : ∀ p, P p → Inputs p) :
    Resume.Normal e sig (Step P w e sig) (Resume.Eligible sig) (KernelCursor P w e b Q)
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
    exact ⟨n,c,o,rfl,edge,⟨logged inp ret issue svc (safe _) site.original.stable,
        fun eq => site.skip (atSite.symm.trans eq)⟩,
      ⟨post,ret.kernel seg,kept.trans ret.kept,
        data.trans ret.data,(ret.mxcsrOf site.original.stable).trans mx,_,cont _,(mt.apply _).trans res⟩,
      carry⟩

theorem kernelPauses (inp : ∀ p, P p → Inputs p) (handler : KernelHandler w e sig) :
    Resume.Pauses e sig (Step P w e sig) (Resume.Eligible sig) (KernelCursor P w e b Q)
      (fun n => n = 0) := by
  rintro n k a ⟨h,seg,kept,data,mx,x,proof,mt⟩ more go
  have both : inText a.cpu.RIP ∧ skip a := by
    cases proof with
    | done => exact (more rfl).elim
    | @issue _ _ _ pc _ site hpc _ _ _ =>
      have atSite : a.cpu.RIP = pc := mt.pc.trans hpc
      refine ⟨?_,fun eq => site.skip (atSite.symm.trans eq)⟩
      rw [atSite]
      exact site.original.site.bytes.1
  obtain ⟨ip,no⟩ := both
  obtain ⟨d,c,o,r,p⟩ := handler h seg.segments ip go
  obtain ⟨keep,res⟩ := Kept.resume h p.ready p.trip p.mx
  exact ⟨_,c,detour p.trip no (pause inp (.enter p) ⟨fun _ => ip,h.masked⟩)
    (pause inp (.leave p) (Journal.entered p)),
    ⟨p.ready,p.kernel seg,kept.trans keep,data.trans p.data,
      (Direct.Schedule.pauses_mxcsr p.kernelDetour.span).trans mx,x,proof,mt.trans res⟩,p.consumes⟩

theorem follow (inp : ∀ p, P p → Inputs p) (handler : KernelHandler w e sig)
    (h : Ready w e b) (seg : KernelState b) (proof : Cert P n x Q) (mt : Matches x (view b)) :
    Resume.PlanCost e sig (Step P w e sig) n i b
      (fun _ c => Ready w e c ∧ KernelState c ∧ Kept b c ∧ DataKept b c ∧
      c.cpu.MXCSR = b.cpu.MXCSR ∧ ∃ y, Q y ∧ Matches y (view c)) := by
  have start : KernelCursor P w e b Q n i b := ⟨h,seg,.refl _,.refl _,rfl,x,proof,mt⟩
  refine .segment (Inv := KernelCursor P w e b Q) (G := Resume.Eligible sig)
    (Next := fun n m => n = m+1) (Done := fun n => n = 0) start (kernelNormal inp)
    (kernelPauses inp handler) id (fun step => step) (fun done => done) ?_
  rintro _ _ _ rfl ⟨post,sc,kept,data,mx,y,fin,my⟩
  cases fin with
  | done result => exact ⟨post,sc,kept,data,mx,y,result,my⟩

end Kernel.Proofs.Registry.PC.Avoid
