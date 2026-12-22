import Kernel.Proofs.AssemblyDriverCheckedAvoid

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.CopyGuard
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Direct
open Direct.LoaderBoundary (Avoids AvoidCert)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

open Kernel.Proofs.Registry Kernel.Proofs.Registry.PC
open Direct.SlotModel

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Nat}
variable {a b c d : PlatformState} {o r : StepObs} {n : Nat} {x : View} {Q : View → Prop}
  {P : Addr → Prop}

def Away (pc : Addr) : Prop :=
  pc ≠ FsRun.lm.rxCopyEntryPc ∧ pc ≠ FsRun.lm.blockedRetryPc ∧
  pc ≠ FsRun.lm.copyFromUserPc ∧ pc ≠ FsRun.lm.copyStrFromUserPc

omit [Kernel.Proofs.NetworkConfig] in
theorem away_of_test {pc : Addr}
    (h : (pc == 0x205b90 || pc == 0x208280 || pc == 0x205970 || pc == 0x205db0) = false) :
    Away pc := by
  refine ⟨?_,?_,?_,?_⟩ <;> intro eq <;> subst pc <;> revert h <;> decide

def OtherSite (pc : Addr) (op : Form) : Prop :=
  PC.Site Mx.Fixed pc op ∧ Away pc

omit [Kernel.Proofs.NetworkConfig] in
theorem markOther (pc : Addr) (op : Form) (site : SlotModel.Site pc op)
    (ok : (pc == 0x202310) = false)
    (stable : ∀ s : X86.State Unit, (op.book s).MXCSR = s.MXCSR)
    (other : (pc == 0x205b90 || pc == 0x208280 || pc == 0x205970 || pc == 0x205db0) = false) :
    OtherSite pc op := ⟨Mx.mark pc op site ok stable,away_of_test other⟩

abbrev OtherCert (P : Addr → Prop) := AvoidCert P OtherSite

def OtherStep (P : Addr → Prop) (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) :
    Check := fun k a c o => Avoid.Step P w e sig k a c o ∧ Away a.cpu.RIP

theorem OtherStep.original (s : OtherStep P w e sig i a c o) : Avoid.OtherStep P w e sig i a c o :=
  ⟨s.1,s.2.1⟩

def OtherCursor (P : Addr → Prop) (w : InitialWorld) (e : PlatformEnv) (b : PlatformState)
    (Q : View → Prop) : Resume.Assertion Nat :=
  fun n _ c => Ready w e c ∧ KernelState c ∧ SlotModel.Kept b c ∧ DataKept b c ∧
      c.cpu.MXCSR = b.cpu.MXCSR ∧ ∃ x, OtherCert P n x Q ∧ Matches x (view c)

theorem otherNormal (inp : ∀ p, P p → Inputs p) :
    Resume.Normal e sig (OtherStep P w e sig) (Resume.Eligible sig) (OtherCursor P w e b Q)
      (fun n m => n = m+1) (fun n => n = 0) := by
  rintro n k a ⟨h,seg,kept,data,mx,x,proof,mt⟩ more blocked
  cases proof with
  | done => exact (more rfl).elim
  | @issue n x _ pc op site hpc guard safe cont =>
    have raised := h.raise (sig k)
    have clear : ¬ Resume.Pending (raiseSignal (sig k) a) :=
      fun p => blocked ⟨p,raised.free,raised.run.movss⟩
    have atSite : a.cpu.RIP = pc := mt.pc.trans hpc
    obtain ⟨guard',eq⟩ := site.1.original.site.stable mt guard
    obtain ⟨c,o,edge,tracked,post,res,carry,t,issue,svc⟩ :=
      ordinary (op := op) h clear (atSite.symm ▸ site.1.original.site) guard'
    rw [eq] at res
    have ret : Retirement w e sig k a c o op :=
      ⟨h,seg.segments,clear,atSite.symm ▸ site.1.original.site,guard',tracked,t,issue,svc⟩
    rw [eq] at issue
    exact ⟨n,c,o,rfl,edge,⟨⟨Avoid.logged inp ret issue svc (safe _) site.1.original.stable,
        fun eq => site.1.skip (atSite.symm.trans eq)⟩,atSite.symm ▸ site.2⟩,
      ⟨post,ret.kernel seg,kept.trans ret.kept,
        data.trans ret.data,(ret.mxcsrOf site.1.original.stable).trans mx,_,cont _,(mt.apply _).trans res⟩,
      carry⟩

theorem otherPauses (inp : ∀ p, P p → Inputs p) (handler : KernelHandler w e sig) :
    Resume.Pauses e sig (OtherStep P w e sig) (Resume.Eligible sig) (OtherCursor P w e b Q)
      (fun n => n = 0) := by
  rintro n k a ⟨h,seg,kept,data,mx,x,proof,mt⟩ more go
  have both : inText a.cpu.RIP ∧ skip a ∧ Away a.cpu.RIP := by
    cases proof with
    | done => exact (more rfl).elim
    | @issue _ _ _ pc _ site hpc _ _ _ =>
      have atSite : a.cpu.RIP = pc := mt.pc.trans hpc
      refine ⟨?_,fun eq => site.1.skip (atSite.symm.trans eq),atSite.symm ▸ site.2⟩
      rw [atSite]
      exact site.1.original.site.bytes.1
  obtain ⟨ip,no,other⟩ := both
  obtain ⟨d,c,o,r,p⟩ := handler h seg.segments ip go
  obtain ⟨keep,res⟩ := SlotModel.Kept.resume h p.ready p.trip p.mx
  have leave : skip d ∧ Away d.cpu.RIP := by
    unfold skip Away
    rw [p.trip.delivery.rip]
    decide
  exact ⟨_,c,p.trip.detour
    ⟨⟨Avoid.pause inp (.enter p) ⟨fun _ => ip,h.masked⟩,no⟩,other⟩
    ⟨⟨Avoid.pause inp (.leave p) (Journal.entered p),leave.1⟩,leave.2⟩,
    ⟨p.ready,p.kernel seg,kept.trans keep,data.trans p.data,
      (Direct.Schedule.pauses_mxcsr p.kernelDetour.span).trans mx,x,proof,mt.trans res⟩,p.consumes⟩

theorem followOther (inp : ∀ p, P p → Inputs p) (handler : KernelHandler w e sig)
    (h : Ready w e b) (seg : KernelState b) (proof : OtherCert P n x Q) (mt : Matches x (view b)) :
    Resume.PlanCost e sig (OtherStep P w e sig) n i b
      (fun _ c => Ready w e c ∧ KernelState c ∧ SlotModel.Kept b c ∧ DataKept b c ∧
      c.cpu.MXCSR = b.cpu.MXCSR ∧ ∃ y, Q y ∧ Matches y (view c)) := by
  have start : OtherCursor P w e b Q n i b := ⟨h,seg,.refl _,.refl _,rfl,x,proof,mt⟩
  refine .segment (Inv := OtherCursor P w e b Q) (G := Resume.Eligible sig)
    (Next := fun n m => n = m+1) (Done := fun n => n = 0) start (otherNormal inp)
    (otherPauses inp handler) id (fun step => step) (fun done => done) ?_
  rintro _ _ _ rfl ⟨post,sc,kept,data,mx,y,fin,my⟩
  cases fin with
  | done result => exact ⟨post,sc,kept,data,mx,y,result,my⟩

end Kernel.Proofs.Direct.CopyGuard
