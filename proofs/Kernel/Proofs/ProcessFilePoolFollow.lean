import Kernel.Proofs.ProcessFilePoolTrack

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFilePool.Tracked

open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Registry Kernel.Proofs.Registry.PC
open Kernel.Proofs.Direct.SlotModel
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 650000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Nat}
  {b : PlatformState} {n : Nat} {x : View} {Q : View → Prop} {P : Addr → Prop}

def Step (P : Addr → Prop) (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) :
    Check := fun k a c o => Avoid.OtherStep P w e sig k a c o ∧
      ReleaseStep a.cpu.external c.cpu.external

def Cursor (P : Addr → Prop) (w : InitialWorld) (e : PlatformEnv) (b : PlatformState)
    (Q : View → Prop) : Resume.Assertion Nat :=
  fun n _ c => Ready w e c ∧ KernelState c ∧ SlotModel.Kept b c ∧ DataKept b c ∧
    c.cpu.MXCSR = b.cpu.MXCSR ∧ ∃ x, Tracked P Avoid.OtherSite n x Q ∧ Matches x (view c)

theorem normal (inp : ∀ p, P p → Inputs p) :
    Resume.Normal e sig (Step P w e sig) (Resume.Eligible sig) (Cursor P w e b Q)
      (fun n m => n = m+1) (fun n => n = 0) := by
  rintro n k a ⟨h,seg,kept,data,mx,x,proof,mt⟩ more blocked
  cases proof with
  | done => exact (more rfl).elim
  | @issue n x _ pc op site hpc guard safe files cont =>
    have raised := h.raise (sig k)
    have clear : ¬ Resume.Pending (raiseSignal (sig k) a) :=
      fun p => blocked ⟨p,raised.free,raised.run.movss⟩
    have atSite : a.cpu.RIP = pc := mt.pc.trans hpc
    obtain ⟨guard',eq⟩ := site.1.original.site.stable mt guard
    obtain ⟨c,o,edge,tracked,post,res,carry,t,issue,svc⟩ :=
      ordinary (op := op) h clear (atSite.symm ▸ site.1.original.site) guard'
    have ret : Retirement w e sig k a c o op :=
      ⟨h,seg.segments,clear,atSite.symm ▸ site.1.original.site,guard',tracked,t,issue,svc⟩
    rw [eq] at issue res
    have hit : Avoid.OtherStep P w e sig k a c o :=
      ⟨⟨Avoid.logged inp ret issue svc (safe _) site.1.original.stable,
        fun bad => site.1.skip (atSite.symm.trans bad)⟩,fun bad => site.2 (atSite.symm.trans bad)⟩
    have next := (mt.apply _).trans res
    exact ⟨n,c,o,rfl,edge,⟨hit,(files _).matched mt next⟩,
      ⟨post,ret.kernel seg,kept.trans ret.kept,data.trans ret.data,
        (ret.mxcsrOf site.1.original.stable).trans mx,_,cont _,next⟩,carry⟩

theorem pauses (inp : ∀ p, P p → Inputs p) (handler : KernelHandler w e sig) :
    Resume.Pauses e sig (Step P w e sig) (Resume.Eligible sig) (Cursor P w e b Q)
      (fun n => n = 0) := by
  rintro n k a ⟨h,seg,kept,data,mx,x,proof,mt⟩ more go
  have both : inText a.cpu.RIP ∧ skip a ∧ a.cpu.RIP ≠ FsRun.lm.rxCopyEntryPc := by
    cases proof with
    | done => exact (more rfl).elim
    | @issue _ _ _ pc _ site hpc _ _ _ _ =>
      have atSite : a.cpu.RIP = pc := mt.pc.trans hpc
      exact ⟨atSite.symm ▸ site.1.original.site.bytes.1,
        fun bad => site.1.skip (atSite.symm.trans bad),fun bad => site.2 (atSite.symm.trans bad)⟩
  obtain ⟨ip,no,other⟩ := both
  obtain ⟨d,c,o,r,p⟩ := handler h seg.segments ip go
  obtain ⟨keep,res⟩ := SlotModel.Kept.resume h p.ready p.trip p.mx
  have leave : skip d ∧ d.cpu.RIP ≠ FsRun.lm.rxCopyEntryPc := by
    unfold skip
    rw [p.trip.delivery.rip]
    decide
  have enterFrame := (Avoid.pause (P := Inputs) (fun _ hp => hp) (.enter p)
    ⟨fun _ => ip,h.masked⟩).frame
  have exitFrame := (Avoid.pause (P := Inputs) (fun _ hp => hp) (.leave p) (Journal.entered p)).frame
  exact ⟨_,c,p.trip.detour
    ⟨⟨⟨Avoid.pause inp (.enter p) ⟨fun _ => ip,h.masked⟩,no⟩,other⟩,.inputs enterFrame⟩
    ⟨⟨⟨Avoid.pause inp (.leave p) (Journal.entered p),leave.1⟩,leave.2⟩,.inputs exitFrame⟩,
    ⟨p.ready,p.kernel seg,kept.trans keep,data.trans p.data,
      (Direct.Schedule.pauses_mxcsr p.kernelDetour.span).trans mx,x,proof,mt.trans res⟩,p.consumes⟩

theorem follow (inp : ∀ p, P p → Inputs p) (handler : KernelHandler w e sig)
    (h : Ready w e b) (seg : KernelState b) (proof : Tracked P Avoid.OtherSite n x Q)
    (mt : Matches x (view b)) :
    Resume.PlanCost e sig (Step P w e sig) n i b
      (fun _ c => Ready w e c ∧ KernelState c ∧ SlotModel.Kept b c ∧ DataKept b c ∧
        c.cpu.MXCSR = b.cpu.MXCSR ∧ ∃ y, Q y ∧ Matches y (view c)) := by
  have start : Cursor P w e b Q n i b := ⟨h,seg,.refl _,.refl _,rfl,x,proof,mt⟩
  refine .segment (Inv := Cursor P w e b Q) (G := Resume.Eligible sig)
    (Next := fun n m => n = m+1) (Done := fun n => n = 0) start (normal inp)
    (pauses inp handler) id (fun step => step) (fun done => done) ?_
  rintro _ _ _ rfl ⟨post,sc,kept,data,mx,y,fin,my⟩
  cases fin with
  | done result => exact ⟨post,sc,kept,data,mx,y,result,my⟩

end Kernel.Proofs.Direct.ProcessFilePool.Tracked
