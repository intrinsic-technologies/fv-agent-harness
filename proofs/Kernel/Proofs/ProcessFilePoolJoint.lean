import Kernel.Proofs.ProcessFilePoolFollow

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFilePool.Tracked

open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Registry Kernel.Proofs.Registry.PC
open Kernel.Proofs.Direct.SlotModel
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Nat}
  {b : PlatformState} {n : Nat} {x y : View} {Q R : View → Prop} {A P : Addr → Prop}

private def Both (A P : Addr → Prop) (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) :
    Check := fun k a c o => Step A w e sig k a c o ∧ Frame P a.cpu.external c.cpu.external

private def Joint (A P : Addr → Prop) (w : InitialWorld) (e : PlatformEnv) (b : PlatformState)
    (Q R : View → Prop) : Resume.Assertion Nat :=
  fun n i c => Cursor A w e b Q n i c ∧ Avoid.OtherCursor P w e b R n i c

private theorem normalBoth (base : ∀ p, A p → Inputs p) (extra : ∀ p, P p → Inputs p) :
    Resume.Normal e sig (Both A P w e sig) (Resume.Eligible sig) (Joint A P w e b Q R)
      (fun n m => n = m+1) (fun n => n = 0) := by
  rintro n k a ⟨left,right⟩ more blocked
  obtain ⟨u,c,o,move,edge,hit,next,carry⟩ := normal base left more blocked
  obtain ⟨v,d,r,move',edge',hit',next',_⟩ := Avoid.otherNormal extra right more blocked
  have same : v = u := by omega
  subst v
  unfold Edge at edge edge'
  have eq := edge.symm.trans edge'
  injection eq with state obs
  subst d
  subst r
  exact ⟨u,c,o,move,edge,⟨hit,hit'.1.1.frame⟩,⟨next,next'⟩,carry⟩

private theorem pauseBoth (base : ∀ p, A p → Inputs p) (extra : ∀ p, P p → Inputs p)
    (handler : KernelHandler w e sig) :
    Resume.Pauses e sig (Both A P w e sig) (Resume.Eligible sig) (Joint A P w e b Q R)
      (fun n => n = 0) := by
  rintro n k a ⟨⟨h,seg,kept,data,mx,x,proof,mt⟩,_,_,_,_,_,y,otherProof,my⟩ more go
  have both : inText a.cpu.RIP ∧ skip a ∧ a.cpu.RIP ≠ FsRun.lm.rxCopyEntryPc := by
    cases proof with
    | done => exact (more rfl).elim
    | @issue _ _ _ pc _ site hpc _ _ _ _ =>
      have atSite : a.cpu.RIP = pc := mt.pc.trans hpc
      refine ⟨?_,fun z => site.1.skip (atSite.symm.trans z),fun z => site.2 (atSite.symm.trans z)⟩
      rw [atSite]
      exact site.1.original.site.bytes.1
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
  have mx' := (Direct.Schedule.pauses_mxcsr p.kernelDetour.span).trans mx
  exact ⟨_,c,p.trip.detour
    ⟨⟨⟨⟨Avoid.pause base (.enter p) ⟨fun _ => ip,h.masked⟩,no⟩,other⟩,.inputs enterFrame⟩,
      enterFrame.mono extra⟩
    ⟨⟨⟨⟨Avoid.pause base (.leave p) (Journal.entered p),leave.1⟩,leave.2⟩,.inputs exitFrame⟩,
      exitFrame.mono extra⟩,
    ⟨⟨p.ready,p.kernel seg,kept.trans keep,data.trans p.data,mx',x,proof,mt.trans res⟩,
      p.ready,p.kernel seg,kept.trans keep,data.trans p.data,mx',y,otherProof,my.trans res⟩,p.consumes⟩

theorem joint (base : ∀ p, A p → Inputs p) (extra : ∀ p, P p → Inputs p)
    (handler : KernelHandler w e sig) (h : Ready w e b) (seg : KernelState b)
    (proof : Tracked A Avoid.OtherSite n x Q) (mt : Matches x (view b))
    (more : Avoid.OtherCert P n y R) (my : Matches y (view b)) :
    Resume.PlanCost e sig (fun k a c o => Step A w e sig k a c o ∧ Frame P a.cpu.external c.cpu.external)
      n i b (fun _ c => Ready w e c ∧ KernelState c ∧ SlotModel.Kept b c ∧ DataKept b c ∧
        c.cpu.MXCSR = b.cpu.MXCSR ∧ ∃ z, Q z ∧ Matches z (view c)) := by
  have start : Joint A P w e b Q R n i b :=
    ⟨⟨h,seg,.refl _,.refl _,rfl,x,proof,mt⟩,h,seg,.refl _,.refl _,rfl,y,more,my⟩
  refine .segment (Inv := Joint A P w e b Q R) (G := Resume.Eligible sig)
    (Next := fun n m => n = m+1) (Done := fun n => n = 0) start (normalBoth base extra)
    (pauseBoth base extra handler) id (fun step => step) (fun done => done) ?_
  rintro _ _ _ rfl ⟨⟨post,sc,kept,data,mx,z,fin,mz⟩,_⟩
  cases fin with
  | done result => exact ⟨post,sc,kept,data,mx,z,result,mz⟩

end Kernel.Proofs.Direct.ProcessFilePool.Tracked
