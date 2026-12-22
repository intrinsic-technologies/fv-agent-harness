import Kernel.Proofs.ProcessOutExecStack

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessOutside.Exec
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Direct.ProcessRun (entryAddr)
open Direct.FsRun (poolWords RuntimeTables pool_size)
open SlotModel (Ready KernelHandler DataKept KernelState)
open SlotModel.FsRecovery.Close (Exit ReleaseP UsedAt)
open NetRun.DenialVisit (Widen)
open Kernel.Proofs.Registry.PC
open SlotModel.ProcessRun.Family
open Release (Stable Protect)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {a b c : PlatformState} {i : Fin 16} {k l : Nat} {o : StepObs} {E : Addr → Prop}
  {U : Fin 4 → Prop} {x y : View} {Q : View → Prop}

def SweepTick (E : Addr → Prop) (i : Fin 16) (U : Fin 4 → Prop) (w : InitialWorld)
    (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun k a c o => Avoid.Logged (fun p => Widen (ReleaseP U) p ∨ E p) w e sig k a c o ∧
    a.cpu.RIP ≠ FsRun.lm.rxCopyEntryPc ∧
    (a.cpu.RIP = KernelLinkMap.pinned.execCloexecPc → regRdi a.cpu = entryAddr i)

def PushCursor (E : Addr → Prop) (i : Fin 16) (U : Fin 4 → Prop) (w : InitialWorld) (e : PlatformEnv)
    (b : PlatformState) (Q : View → Prop) : Resume.Assertion Nat :=
  fun n k c => Avoid.BareCursor (fun p => Widen (ReleaseP U) p ∨ E p) w e b Q n k c ∧ n ≤ 1 ∧
    (n ≠ 0 → regRdi c.cpu = entryAddr i ∧ c.cpu.RIP = KernelLinkMap.pinned.execCloexecPc)

omit [Kernel.Proofs.NetworkConfig] in
theorem sweepInput (inp : ∀ q, E q → Inputs q) (q : Addr) (hp : Widen (ReleaseP U) q ∨ E q) : Inputs q :=
  hp.elim (inpS q) (inp q)

theorem pushNormal (inp : ∀ q, E q → Inputs q) :
    Resume.Normal e sig (SweepTick E i U w e sig) (Resume.Eligible sig)
      (PushCursor E i U w e b Q) (fun n m => n = m+1) (fun n => n = 0) := by
  rintro n k a ⟨inv,le,arg⟩ more blocked
  obtain ⟨m,c,o,step,edge,log,post,carry⟩ := Avoid.bareNormal (sweepInput (U := U) inp) inv more blocked
  have zero : m = 0 := by omega
  have at0 := arg more
  exact ⟨m,c,o,step,edge,⟨log,by rw [at0.2]; decide,fun _ => at0.1⟩,
    ⟨post,by omega,fun nz => (nz zero).elim⟩,carry⟩

theorem pushPauses (inp : ∀ q, E q → Inputs q) (handler : KernelHandler w e sig) :
    Resume.Pauses e sig (SweepTick E i U w e sig) (Resume.Eligible sig)
      (PushCursor E i U w e b Q) (fun n => n = 0) := by
  rintro n k a ⟨⟨h,seg,kept,data,mx,x,proof,mt⟩,le,arg⟩ more go
  have ip : inText a.cpu.RIP := by
    cases proof with
    | done => exact (more rfl).elim
    | @issue _ _ _ pc _ site hpc _ _ _ =>
      have atSite : a.cpu.RIP = pc := mt.pc.trans hpc
      rw [atSite]
      exact site.site.bytes.1
  obtain ⟨d,c,o,r,p⟩ := handler h seg.segments ip go
  obtain ⟨keep,res⟩ := SlotModel.Kept.resume h p.ready p.trip p.mx
  have at0 := arg more
  refine ⟨_,c,p.trip.detour
    ⟨Avoid.pause (sweepInput (U := U) inp) (.enter p) ⟨fun _ => ip,h.masked⟩,by rw [at0.2]; decide,fun _ => at0.1⟩
    ⟨Avoid.pause (sweepInput (U := U) inp) (.leave p) (Journal.entered p),?_,?_⟩,
    ⟨⟨p.ready,p.kernel seg,kept.trans keep,data.trans p.data,
      (Direct.Schedule.pauses_mxcsr p.kernelDetour.span).trans mx,x,proof,mt.trans res⟩,le,?_⟩,
    p.consumes⟩
  · rw [p.trip.delivery.rip]
    decide
  · have skip : d.cpu.RIP ≠ KernelLinkMap.pinned.execCloexecPc := by
      rw [p.trip.delivery.rip]
      decide
    exact fun eq => (skip eq).elim
  · intro nz
    refine ⟨?_,?_⟩
    · change (view c).regs[7] = entryAddr i
      rw [res.regs]
      exact (arg nz).1
    · change (view c).pc = _
      rw [res.pc]
      exact (arg nz).2

theorem pushPlan (inp : ∀ q, E q → Inputs q) (handler : KernelHandler w e sig) (h : Ready w e b)
    (seg : KernelState b) (arg : regRdi b.cpu = entryAddr i)
    (pc : b.cpu.RIP = KernelLinkMap.pinned.execCloexecPc)
    (proof : Avoid.Bare (fun p => Widen (ReleaseP U) p ∨ E p) 1 x Q) (mt : Matches x (view b)) :
    Resume.PlanCost e sig (SweepTick E i U w e sig) 1 k b
      (fun _ c => Ready w e c ∧ KernelState c ∧ SlotModel.Kept b c ∧ DataKept b c ∧
        c.cpu.MXCSR = b.cpu.MXCSR ∧ ∃ y, Q y ∧ Matches y (view c)) := by
  have start : PushCursor E i U w e b Q 1 k b :=
    ⟨⟨h,seg,.refl _,.refl _,rfl,x,proof,mt⟩,by decide,fun _ => ⟨arg,pc⟩⟩
  refine .segment (Inv := PushCursor E i U w e b Q) (G := Resume.Eligible sig)
    (Next := fun n m => n = m+1) (Done := fun n => n = 0) start (pushNormal (U := U) inp)
    (pushPauses (U := U) inp handler) id (fun step => step) (fun done => done) ?_
  rintro _ _ _ rfl ⟨⟨post,sc,kept,data,mx,y,fin,my⟩,_,_⟩
  cases fin with
  | done result => exact ⟨post,sc,kept,data,mx,y,result,my⟩

def SweepFrame (E : Addr → Prop) (i : Fin 16) (U : Fin 4 → Prop) (w : InitialWorld)
    (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun k a c o => ExecSweepTickS i U w e sig k a c o ∧ Frame E a.cpu.external c.cpu.external

private def tailPair (E : Addr → Prop) (U : Fin 4 → Prop) (w : InitialWorld)
    (e : PlatformEnv) (b : PlatformState) (Q : View → Prop) : Resume.Assertion Nat :=
  fun n j c => Avoid.OtherCursor E w e b Q n j c ∧
    ProcessRings.Release.Cursor (fun pc => pc ≠ FsRun.lm.rxCopyEntryPc)
      (Widen (ReleaseP U)) w e b Q n j c

private theorem tailPauses (inp : ∀ q, E q → Inputs q) (handler : KernelHandler w e sig) :
    Resume.Pauses e sig (SweepFrame E i U w e sig) (Resume.Eligible sig)
      (tailPair E U w e b Q) (fun n => n = 0) := by
  rintro n k a ⟨⟨h,seg,kept,data,mx,x,proof,mt⟩,_,_,_,_,_,y,code,my⟩ more go
  have both : inText a.cpu.RIP ∧ skip a ∧ a.cpu.RIP ≠ FsRun.lm.rxCopyEntryPc := by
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
  have mx' := (Direct.Schedule.pauses_mxcsr p.kernelDetour.span).trans mx
  have entry := Avoid.pause (sweepInput (U := U) inp) (.enter p) ⟨fun _ => ip,h.masked⟩
  have back := Avoid.pause (sweepInput (U := U) inp) (.leave p) (Journal.entered p)
  exact ⟨_,c,p.trip.detour
    ⟨ExecSweepTickS.ofRelease
        ⟨⟨⟨entry.mono (fun _ hp => .inl hp),no⟩,other⟩,ProcessRings.Release.pauseRows (.enter p)⟩,
      entry.frame.mono fun _ hp => .inr hp⟩
    ⟨ExecSweepTickS.ofRelease
        ⟨⟨⟨back.mono (fun _ hp => .inl hp),leave.1⟩,leave.2⟩,ProcessRings.Release.pauseRows (.leave p)⟩,
      back.frame.mono fun _ hp => .inr hp⟩,
    ⟨⟨p.ready,p.kernel seg,kept.trans keep,data.trans p.data,mx',x,proof,mt.trans res⟩,
      p.ready,p.kernel seg,kept.trans keep,data.trans p.data,mx',y,code,my.trans res⟩,p.consumes⟩

private theorem tailPlan {n : Nat} (inp : ∀ q, E q → Inputs q) (handler : KernelHandler w e sig)
    (h : Ready w e b) (seg : KernelState b) (proof : Avoid.OtherCert E n x Q)
    (rows : ProcessRings.Release.OtherCode (Widen (ReleaseP U)) n x Q)
    (mt : Matches x (view b)) :
    Resume.PlanCost e sig (SweepFrame E i U w e sig) n k b
      (fun _ c => Ready w e c ∧ KernelState c ∧ SlotModel.Kept b c ∧ DataKept b c ∧
        c.cpu.MXCSR = b.cpu.MXCSR ∧ ∃ y, Q y ∧ Matches y (view c)) := by
  have start : tailPair E U w e b Q n k b :=
    ⟨⟨h,seg,.refl _,.refl _,rfl,x,proof,mt⟩,h,seg,.refl _,.refl _,rfl,x,rows,mt⟩
  refine .segment (Inv := tailPair E U w e b Q) (G := Resume.Eligible sig)
    (Next := fun n m => n = m+1) (Done := fun n => n = 0) start ?_
    (tailPauses inp handler) id (fun step => step) (fun done => done) ?_
  · exact pairNormal (C := SweepFrame E i U w e sig) (L := Avoid.OtherCursor E w e b Q)
      (R := ProcessRings.Release.Cursor (fun pc => pc ≠ FsRun.lm.rxCopyEntryPc)
        (Widen (ReleaseP U)) w e b Q)
      (Avoid.otherNormal inp)
      (ProcessRings.Release.normal (A := fun pc => pc ≠ FsRun.lm.rxCopyEntryPc)
        (inpS (U := U)) (fun _ ok => ok))
      fun tick live => ⟨ExecSweepTickS.ofRelease live.1,tick.1.1.frame⟩
  · rintro _ _ _ rfl ⟨⟨post,sc,keep,data,mx,y,fin,my⟩,_⟩
    cases fin with
    | done result => exact ⟨post,sc,keep,data,mx,y,result,my⟩

theorem followSplit (inp : ∀ q, E q → Inputs q) (call : SweepAt i x y)
    (handler : KernelHandler w e sig) (h : Ready w e b) (seg : KernelState b)
    (mt : Matches y (view b))
    (split : Avoid.Bare (fun p => SlotModel.FsRecovery.Close.Reap.ReleaseAll p ∨ E p) 1 y
      (fun z => Avoid.OtherCert (fun p => Widen (ReleaseP U) p ∨ E p)
        (SlotModel.FsRecovery.Close.afterExecPush y 0x123fe98 i) z
        (Exit y true 0x123fe98 0x201c26 i poolWords) ∧
        ProcessRings.Release.OtherCode (Widen (ReleaseP U))
          (SlotModel.FsRecovery.Close.afterExecPush y 0x123fe98 i) z
          (Exit y true 0x123fe98 0x201c26 i poolWords))) :
    Resume.PlanCost e sig (SweepFrame E i U w e sig)
      (SlotModel.FsRecovery.Close.cost y true 0x123fe98 i) k b
      (fun _ c => Ready w e c ∧ KernelState c ∧ SlotModel.Kept b c ∧ DataKept b c ∧
        c.cpu.MXCSR = b.cpu.MXCSR ∧ ∃ z, Exit y true 0x123fe98 0x201c26 i poolWords z ∧
          Matches z (view c)) := by
  have arg : regRdi b.cpu = entryAddr i := by
    change (view b).regs[7] = entryAddr i
    rw [mt.regs]
    exact call.arg
  have pcB : b.cpu.RIP = KernelLinkMap.pinned.execCloexecPc := by
    change (view b).pc = _
    rw [mt.pc,call.pc]
    decide
  have cost : 1 + SlotModel.FsRecovery.Close.afterExecPush y 0x123fe98 i =
      SlotModel.FsRecovery.Close.cost y true 0x123fe98 i := by
    unfold SlotModel.FsRecovery.Close.afterExecPush SlotModel.FsRecovery.Close.cost
    rw [← Nat.add_assoc]
  rw [← cost]
  have first := pushPlan (k := k) (U := fun _ => True) inp handler h seg arg pcB split mt
  apply (first.map (Q := SweepFrame E i U w e sig) fun _ _ _ _ _ hit =>
    ⟨ExecSweepTickS.ofPush (hit.1.mono fun _ hp => .inl hp) hit.2.1 hit.2.2,
      hit.1.frame.mono fun _ hp => .inr hp⟩).bind
  rintro j d ⟨ready,kernel,kept,data,mx,v,⟨rest,rows⟩,mv⟩
  apply (tailPlan (k := j) (i := i) (U := U) inp handler ready kernel
    (rest.mono fun _ hp => .inr hp) rows mv).weaken
  rintro _ _ ⟨post,sc,kept',data',mx',fin⟩
  exact ⟨post,sc,kept.trans kept',data.trans data',mx'.trans mx,fin⟩

theorem sweepPlan (sweep : Release.ExecSweep) (put : InodePut) (call : SweepAt i x y) (tables : RuntimeTables w x.ram)
    (handler : KernelHandler w e sig) (h : Ready w e b) (seg : KernelState b)
    (mt : Matches y (view b)) :
    Resume.PlanCost e sig
      (WithUpdate (ExecSweepTickS i (UsedAt (SlotModel.FsRecovery.Close.output y true 0x123fe98 i)) w e sig))
      (SlotModel.FsRecovery.Close.cost y true 0x123fe98 i) k b
      (fun _ c => Ready w e c ∧ KernelState c ∧ SlotModel.Kept b c ∧ DataKept b c ∧
        c.cpu.MXCSR = b.cpu.MXCSR ∧ ∃ z, Exit y true 0x123fe98 0x201c26 i poolWords z ∧
          Matches z (view c)) := by
  let pipes := UsedAt (SlotModel.FsRecovery.Close.output y true 0x123fe98 i)
  have split := Stack.split (U := pipes) (dest := 0x201c26) sweep put
    (SlotModel.FsRecovery.Close.runtime_valid (call.tables tables)) (Nat.le_of_lt pool_size.2.2)
    execSweepRoom (by decide) call.pc call.sp call.arg
    (by rw [call.ram]; exact word64_at _ _ _) (fun _ u => u)
  have run := followSplit (k := k) (U := pipes) (E := Stable y.ram)
    (fun _ hp => hp.input) call handler h seg mt split
  have init : Frame (Stable y.ram) y.ram b.cpu.external := mt.mem.mono fun _ hp => hp.input
  have lifted := run.mapState (Q := WithUpdate (ExecSweepTickS i pipes w e sig))
    (H := fun _ c => Frame (Stable y.ram) y.ram c.cpu.external) init (by
      intro j d f obs _ tick pre
      exact ⟨⟨tick.1,Release.step (call.tables tables) pre tick.2⟩,pre.trans tick.2⟩)
  exact lifted.weaken fun h => h.1

end Kernel.Proofs.Direct.ProcessOutside.Exec
