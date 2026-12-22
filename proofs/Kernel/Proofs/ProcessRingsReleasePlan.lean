import Kernel.Proofs.ProcessRingsReleaseCode
import Kernel.Proofs.ProcessRingsUsed

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessRings.Release
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Registry.PC
open Kernel.Proofs.Direct.SlotModel
open SlotModel.FsRecovery.Close (UsedAt UsedBytes NoAllocationOn)
open SlotModel.SysTransition (ReleaseRows RowsAt)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i n : Nat}
  {a b c : PlatformState} {o : StepObs} {P : Addr → Prop} {x : View} {Q : View → Prop}

omit [Kernel.Proofs.NetworkConfig] in
theorem rowInput (q : Addr) (row : BootRows q) : Inputs q := by
  obtain ⟨r,h⟩ := row
  exact UsedBytes.input (U := fun _ => True) ⟨r,trivial,.inr h⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem protectedInput {m : Ram} (inp : ∀ p, P p → Inputs p) :
    ∀ p, Protected P m p → Inputs p := by
  rintro p (hp | ⟨r,_,row⟩)
  · exact inp p hp
  · exact rowInput p ⟨r,row⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem usedAtView (mt : Direct.Matches x (view a)) {p : Fin 4}
    (used : UsedAt a.cpu.external p) : UsedAt x.ram p :=
  NoAllocationOn.ofFrame (U := fun _ => True)
    (mt.mem.mono fun _ hp => UsedBytes.input hp) p trivial used

theorem loggedRows (log : Avoid.Logged (Protected P x.ram) w e sig i a c o)
    (mt : Direct.Matches x (view a)) : ReleaseRows e sig i a c := by
  rintro b rfl rfl
  apply RowsAt.ofRelease log.kernel
  intro p used
  have sub : ∀ q, BootRow p q → Protected P x.ram q :=
    fun _ row => .inr ⟨p,usedAtView mt used,row⟩
  exact ⟨log.frame.mono sub,log.rowStores.imp_right fun safe q v mem row =>
    safe.2 q v mem ⟨sub q row,p,row⟩⟩

theorem pauseRows (pause : KernelInterruption w e sig i a c o) :
    ReleaseRows e sig i a c ∧
      ∀ p, UsedAt a.cpu.external p → Frame (BootRow p) a.cpu.external c.cpu.external := by
  have hw : valid w := by
    cases pause with
    | enter h => exact h.before.world
    | leave h => exact h.before.world
  have fr (p : Fin 4) : Frame (BootRow p) a.cpu.external c.cpu.external :=
    pause.stable.mono fun q h => Inputs.stable hw (rowInput q ⟨p,h⟩)
  refine ⟨?_,fun p _ => fr p⟩
  rintro b rfl rfl
  exact RowsAt.ofRelease (.inl pause) fun p _ => ⟨fr p,.inl pause⟩

def Step (P : Addr → Prop) (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun i a c o => Avoid.OtherStep P w e sig i a c o ∧ ReleaseRows e sig i a c ∧
    ∀ p, UsedAt a.cpu.external p → Frame (BootRow p) a.cpu.external c.cpu.external

def Site (A : Addr → Prop) (pc : Addr) (op : Form) : Prop :=
  Registry.PC.Site Registry.PC.Mx.Fixed pc op ∧ A pc

def CheckedStep (A P : Addr → Prop) (w : InitialWorld) (e : PlatformEnv)
    (sig : SignalSchedule) : Check :=
  fun i a c o => Step P w e sig i a c o ∧ A a.cpu.RIP

variable {A : Addr → Prop}

def Cursor (A P : Addr → Prop) (w : InitialWorld) (e : PlatformEnv) (b : PlatformState)
    (Q : View → Prop) : Resume.Assertion Nat :=
  fun n _ c => Ready w e c ∧ KernelState c ∧ SlotModel.Kept b c ∧ DataKept b c ∧
      c.cpu.MXCSR = b.cpu.MXCSR ∧ ∃ x, Code P (Site A) n x Q ∧ Direct.Matches x (view c)

theorem normal (inp : ∀ p, P p → Inputs p) (rx : ∀ pc, A pc → pc ≠ FsRun.lm.rxCopyEntryPc) :
    Resume.Normal e sig (CheckedStep A P w e sig) (Resume.Eligible sig) (Cursor A P w e b Q)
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
      SlotModel.ordinary (op := op) h clear (atSite.symm ▸ site.1.original.site) guard'
    rw [eq] at res
    have ret : Retirement w e sig k a c o op :=
      ⟨h,seg.segments,clear,atSite.symm ▸ site.1.original.site,guard',tracked,t,issue,svc⟩
    rw [eq] at issue
    have log := Avoid.logged (protectedInput inp) ret issue svc (safe _) site.1.original.stable
    have away : A a.cpu.RIP := atSite.symm ▸ site.2
    exact ⟨n,c,o,rfl,edge,⟨⟨⟨⟨log.mono fun _ hp => .inl hp,
        fun eq => site.1.skip (atSite.symm.trans eq)⟩,rx _ away⟩,
        loggedRows log mt,
        fun p used => log.frame.mono fun _ row => .inr ⟨p,usedAtView mt used,row⟩⟩,away⟩,
      ⟨post,ret.kernel seg,kept.trans ret.kept,
        data.trans ret.data,(ret.mxcsrOf site.1.original.stable).trans mx,_,cont _,(mt.apply _).trans res⟩,
      carry⟩

theorem pauses (inp : ∀ p, P p → Inputs p) (handler : KernelHandler w e sig)
    (rx : ∀ pc, A pc → pc ≠ FsRun.lm.rxCopyEntryPc) (mid : A KernelLinkMap.pinned.nmiIretqPc) :
    Resume.Pauses e sig (CheckedStep A P w e sig) (Resume.Eligible sig) (Cursor A P w e b Q)
      (fun n => n = 0) := by
  rintro n k a ⟨h,seg,kept,data,mx,x,proof,mt⟩ more go
  have both : inText a.cpu.RIP ∧ skip a ∧ A a.cpu.RIP := by
    cases proof with
    | done => exact (more rfl).elim
    | @issue _ _ _ pc _ site hpc _ _ _ =>
      have atSite : a.cpu.RIP = pc := mt.pc.trans hpc
      rw [atSite]
      exact ⟨site.1.original.site.bytes.1,fun eq => site.1.skip (atSite.symm.trans eq),site.2⟩
  obtain ⟨ip,no,other⟩ := both
  obtain ⟨d,c,o,r,p⟩ := handler h seg.segments ip go
  obtain ⟨keep,res⟩ := SlotModel.Kept.resume h p.ready p.trip p.mx
  have leave : skip d ∧ d.cpu.RIP ≠ FsRun.lm.rxCopyEntryPc := by
    unfold skip
    rw [p.trip.delivery.rip]
    decide
  have ret : A d.cpu.RIP := by rw [p.trip.delivery.rip]; exact mid
  exact ⟨_,c,p.trip.detour
    ⟨⟨⟨⟨Avoid.pause inp (.enter p) ⟨fun _ => ip,h.masked⟩,no⟩,rx _ other⟩,pauseRows (.enter p)⟩,other⟩
    ⟨⟨⟨⟨Avoid.pause inp (.leave p) (Journal.entered p),leave.1⟩,leave.2⟩,pauseRows (.leave p)⟩,ret⟩,
    ⟨p.ready,p.kernel seg,kept.trans keep,data.trans p.data,
      (Direct.Schedule.pauses_mxcsr p.kernelDetour.span).trans mx,x,proof,mt.trans res⟩,p.consumes⟩

theorem followWith (inp : ∀ p, P p → Inputs p) (handler : KernelHandler w e sig)
    (rx : ∀ pc, A pc → pc ≠ FsRun.lm.rxCopyEntryPc) (mid : A KernelLinkMap.pinned.nmiIretqPc)
    (h : Ready w e b) (seg : KernelState b) (proof : Code P (Site A) n x Q) (mt : Direct.Matches x (view b)) :
    Resume.PlanCost e sig (CheckedStep A P w e sig) n i b
      (fun _ c => Ready w e c ∧ KernelState c ∧ SlotModel.Kept b c ∧ DataKept b c ∧
      c.cpu.MXCSR = b.cpu.MXCSR ∧ ∃ y, Q y ∧ Direct.Matches y (view c)) := by
  have start : Cursor A P w e b Q n i b := ⟨h,seg,.refl _,.refl _,rfl,x,proof,mt⟩
  refine .segment (Inv := Cursor A P w e b Q) (G := Resume.Eligible sig)
    (Next := fun n m => n = m+1) (Done := fun n => n = 0) start (normal inp rx)
    (pauses inp handler rx mid) id (fun step => step) (fun done => done) ?_
  rintro _ _ _ rfl ⟨post,sc,kept,data,mx,y,fin,my⟩
  cases fin with
  | done result => exact ⟨post,sc,kept,data,mx,y,result,my⟩

theorem follow (inp : ∀ p, P p → Inputs p) (handler : KernelHandler w e sig)
    (h : Ready w e b) (seg : KernelState b) (proof : OtherCode P n x Q) (mt : Direct.Matches x (view b)) :
    Resume.PlanCost e sig (Step P w e sig) n i b
      (fun _ c => Ready w e c ∧ KernelState c ∧ SlotModel.Kept b c ∧ DataKept b c ∧
      c.cpu.MXCSR = b.cpu.MXCSR ∧ ∃ y, Q y ∧ Direct.Matches y (view c)) :=
  (followWith (A := fun pc => pc ≠ FsRun.lm.rxCopyEntryPc)
    inp handler (fun _ h => h) (by decide) h seg proof mt).map fun _ _ _ _ _ hit => hit.1

end Kernel.Proofs.Direct.ProcessRings.Release
