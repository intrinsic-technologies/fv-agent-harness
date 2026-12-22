import Kernel.Proofs.RunGuardPhysicalScan
import Kernel.Proofs.TrapMxcsrTransport
import Kernel.Proofs.ScheduleRunJournalFollow

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold.ScanLog
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open Direct.LoaderBoundary (AvoidCert Avoids)
open SlotModel (Ready DataKept KernelHandler KernelState KernelChecked KernelInterruption)
open SlotModel.Trap (Segments)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k n : Nat}
  {a b c : PlatformState} {o : StepObs} {P : Addr → Prop} {Q : View → Prop} {x : View}

structure TrapTick (P : Addr → Prop) (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (k : Nat) (a c : PlatformState) (o : StepObs) : Prop where
  control : SlotModel.Trap.MxControl P w e sig k a c o
  rx : a.cpu.RIP ≠ FsRun.lm.rxCopyEntryPc
  stores : SlotModel.Trap.Interruption w e sig k a c o ∨ Avoids P (storesAt e (raiseSignal (sig k) a))

def TrapCursor (P : Addr → Prop) (w : InitialWorld) (e : PlatformEnv) (a : PlatformState)
    (Q : View → Prop) : Resume.Assertion Nat :=
  fun n _ b => Ready w e b ∧ UserRun.TrapBacked b.cpu.external ∧ Segments b ∧
    SlotModel.Kept a b ∧ DataKept a b ∧ SlotModel.Trap.Caches a b ∧ b.cpu.MXCSR = a.cpu.MXCSR ∧
    ∃ x, AvoidCert P Mark n x Q ∧ Direct.Matches x (view b)

theorem trapNormal (stable : ∀ p, P p → Resume.StableByte w p) :
    Resume.Normal e sig (TrapTick P w e sig) (Resume.Eligible sig) (TrapCursor P w e a Q)
      (fun n m => n = m+1) (fun n => n = 0) := by
  rintro n k b ⟨h,back,seg,keep,data,cache,mx,x,proof,mt⟩ more blocked
  cases proof with
  | done => exact (more rfl).elim
  | @issue n x _ pc op mark hpc guard safe cont =>
    have raised := h.raise (sig k)
    have clear : ¬ Resume.Pending (raiseSignal (sig k) b) :=
      fun p => blocked ⟨p,raised.free,raised.run.movss⟩
    have atSite : b.cpu.RIP = pc := mt.pc.trans hpc
    obtain ⟨guard',eq⟩ := mark.site.original.site.stable mt guard
    obtain ⟨c,o,edge,ret,post,after,res,carry⟩ :=
      SlotModel.Trap.ordinary (op := op) h back clear
        (atSite.symm ▸ SlotModel.Trap.Site.ofSlot mark.site.original.site) guard'
    have same : c.cpu.MXCSR = b.cpu.MXCSR := ret.mxcsrOf mark.site.original.stable
    obtain ⟨t,issue,svc⟩ := ret.bus
    rw [eq] at issue res
    have control : RunControl b := ⟨fun _ => atSite.symm ▸ mark.site.original.site.bytes.1,h.masked⟩
    have log : Avoids P (storesAt e (raiseSignal (sig k) b)) := by rw [issue.log]; exact safe _
    exact ⟨n,c,o,rfl,edge,
      ⟨⟨⟨⟨⟨.inr ⟨op,ret⟩,issue.guarded svc stable (safe _)⟩,control⟩,same⟩,
        fun hit => mark.site.skip (atSite.symm.trans hit)⟩,
        fun hit => mark.rx (atSite.symm.trans hit),.inr log⟩,
      ⟨post,after,ret.segments seg,keep.trans ret.kept,data.trans ret.data,cache.trans ret.caches,
        same.trans mx,_,cont _,(mt.apply _).trans res.ordinary⟩,carry⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem atCursor (proof : AvoidCert P Mark n x Q) (mt : Direct.Matches x (view b))
    (more : n ≠ 0) :
    inText b.cpu.RIP ∧ Registry.PC.skip b ∧ b.cpu.RIP ≠ FsRun.lm.rxCopyEntryPc := by
  cases proof with
  | done => exact (more rfl).elim
  | @issue _ _ _ pc _ mark hpc _ _ _ =>
    have eq : b.cpu.RIP = pc := mt.pc.trans hpc
    rw [eq]
    exact ⟨mark.site.original.site.bytes.1,fun hit => mark.site.skip (eq.symm.trans hit),mark.rx⟩

theorem trapPauses (handler : SlotModel.Trap.Handler w e sig)
    (stable : ∀ p, P p → Resume.StableByte w p) :
    Resume.Pauses e sig (TrapTick P w e sig) (Resume.Eligible sig) (TrapCursor P w e a Q)
      (fun n => n = 0) := by
  rintro n k b ⟨h,back,seg,keep,data,cache,mx,x,proof,mt⟩ more go
  obtain ⟨ip,skip,rx⟩ := atCursor proof mt more
  have before : RunControl b := ⟨fun _ => ip,h.masked⟩
  obtain ⟨_,d,c,o,r,p⟩ := handler h seg ip go
  have enter := SlotModel.Trap.Interruption.enter p
  have leave := SlotModel.Trap.Interruption.leave p
  refine ⟨_,c,p.trip.detour ?_ ?_,
    ⟨p.ready,p.backing back,p.segments,keep.trans p.kept,data.trans p.data,cache.trans p.caches,
      (leave.mxcsr.trans enter.mxcsr).trans mx,x,proof,mt.trans p.matchesView.ordinary⟩,p.consumes⟩
  · exact ⟨⟨⟨⟨enter.guarded stable,before⟩,enter.mxcsr⟩,skip⟩,rx,.inl enter⟩
  · refine ⟨⟨⟨⟨leave.guarded stable,SlotModel.FaultDispatch.Journal.mid p⟩,leave.mxcsr⟩,?_⟩,?_,.inl leave⟩
    · unfold Registry.PC.skip
      rw [p.trip.delivery.rip]
      decide
    · rw [p.trip.delivery.rip]
      decide

theorem followTrap (handler : SlotModel.Trap.Handler w e sig) (h : Ready w e a)
    (back : UserRun.TrapBacked a.cpu.external) (seg : Segments a)
    (stable : ∀ p, P p → Resume.StableByte w p)
    (proof : AvoidCert P Mark n x Q) (mt : Direct.Matches x (view a)) :
    Resume.PlanCost e sig (TrapTick P w e sig) n k a (fun _ c =>
      Ready w e c ∧ UserRun.TrapBacked c.cpu.external ∧ Segments c ∧ SlotModel.Kept a c ∧
        DataKept a c ∧ SlotModel.Trap.Caches a c ∧ c.cpu.MXCSR = a.cpu.MXCSR ∧
        ∃ y, Q y ∧ Direct.Matches y (view c)) := by
  have start : TrapCursor P w e a Q n k a := ⟨h,back,seg,.refl _,.refl _,.refl _,rfl,x,proof,mt⟩
  refine .segment (Inv := TrapCursor P w e a Q) (G := Resume.Eligible sig)
    (Next := fun n m => n = m+1) (Done := fun n => n = 0) start (trapNormal stable)
    (trapPauses handler stable) id (fun step => step) (fun done => done) ?_
  rintro _ _ _ rfl ⟨post,bc,sc,keep,data,cache,mx,y,fin,my⟩
  cases fin with
  | done out => exact ⟨post,bc,sc,keep,data,cache,mx,y,out,my⟩

structure KernelTick (P : Addr → Prop) (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (k : Nat) (a c : PlatformState) (o : StepObs) : Prop where
  kernel : KernelChecked w e sig k a c o
  control : RunControl a
  skip : Registry.PC.skip a
  rx : a.cpu.RIP ≠ FsRun.lm.rxCopyEntryPc
  mxcsr : c.cpu.MXCSR = a.cpu.MXCSR
  frame : Frame P a.cpu.external c.cpu.external
  stores : KernelInterruption w e sig k a c o ∨ Avoids P (storesAt e (raiseSignal (sig k) a))

theorem KernelTick.safe (t : KernelTick P w e sig k a c o) :
    NicExec.SafeJournal (storesAt e (raiseSignal (sig k) a)) := by
  rcases t.stores with irq | safe
  · cases irq with
    | enter p => exact .enter p.trip.delivery
    | leave p => exact .leave p.trip.restore
  exact safe.1

theorem KernelTick.logged (t : KernelTick kept w e sig k a c o) :
    Direct.Schedule.Logged e sig (KernelChecked w e sig) k a c o :=
  Direct.Schedule.Logged.ordinary ⟨⟨t.kernel,t.safe,
    t.frame.mono (fun _ hp => .inl (.inl hp)),t.frame.mono (fun _ hp => .inl (.inr hp)),
    t.mxcsr,t.control⟩,t.skip⟩

def KernelCursor (P : Addr → Prop) (w : InitialWorld) (e : PlatformEnv) (a : PlatformState)
    (Q : View → Prop) : Resume.Assertion Nat :=
  fun n _ b => Ready w e b ∧ KernelState b ∧ SlotModel.Kept a b ∧ DataKept a b ∧
    b.cpu.MXCSR = a.cpu.MXCSR ∧ ∃ x, AvoidCert P Mark n x Q ∧ Direct.Matches x (view b)

theorem kernelNormal (inputs : ∀ p, P p → Inputs p) :
    Resume.Normal e sig (KernelTick P w e sig) (Resume.Eligible sig) (KernelCursor P w e a Q)
      (fun n m => n = m+1) (fun n => n = 0) := by
  rintro n k b ⟨h,seg,keep,data,mx,x,proof,mt⟩ more blocked
  cases proof with
  | done => exact (more rfl).elim
  | @issue n x _ pc op mark hpc guard safe cont =>
    have raised := h.raise (sig k)
    have clear : ¬ Resume.Pending (raiseSignal (sig k) b) :=
      fun p => blocked ⟨p,raised.free,raised.run.movss⟩
    have atSite : b.cpu.RIP = pc := mt.pc.trans hpc
    obtain ⟨guard',eq⟩ := mark.site.original.site.stable mt guard
    obtain ⟨c,o,edge,tracked,post,res,carry,t,issue,svc⟩ :=
      SlotModel.ordinary (op := op) h clear (atSite.symm ▸ mark.site.original.site) guard'
    have ret : SlotModel.Retirement w e sig k b c o op :=
      ⟨h,seg.segments,clear,atSite.symm ▸ mark.site.original.site,guard',tracked,t,issue,svc⟩
    have same := ret.mxcsrOf mark.site.original.stable
    rw [eq] at issue res
    have log : Avoids P (storesAt e (raiseSignal (sig k) b)) := by rw [issue.log]; exact safe _
    have fr := SlotModel.SysTransition.issueFrame issue h.world svc inputs (safe _).2
    exact ⟨n,c,o,rfl,edge,⟨.inr ⟨op,ret⟩,⟨fun _ => ret.site.bytes.1,h.masked⟩,
      fun hit => mark.site.skip (atSite.symm.trans hit),fun hit => mark.rx (atSite.symm.trans hit),
      same,fr,.inr log⟩,
      ⟨post,ret.kernel seg,keep.trans ret.kept,data.trans ret.data,same.trans mx,
        _,cont _,(mt.apply _).trans res⟩,carry⟩

theorem kernelPauses (handler : KernelHandler w e sig) (inputs : ∀ p, P p → Inputs p) :
    Resume.Pauses e sig (KernelTick P w e sig) (Resume.Eligible sig) (KernelCursor P w e a Q)
      (fun n => n = 0) := by
  rintro n k b ⟨h,seg,keep,data,mx,x,proof,mt⟩ more go
  obtain ⟨ip,skip,rx⟩ := atCursor proof mt more
  obtain ⟨d,c,o,r,p⟩ := handler h seg.segments ip go
  obtain ⟨save,res⟩ := SlotModel.Kept.resume h p.ready p.trip p.mx
  have enter := KernelInterruption.enter p
  have leave := KernelInterruption.leave p
  have stable : ∀ q, P q → Resume.StableByte w q := fun q hp => Inputs.stable h.world (inputs q hp)
  refine ⟨_,c,p.trip.detour ?_ ?_,
    ⟨p.ready,p.kernel seg,keep.trans save,data.trans p.data,
      (leave.mxcsr.trans enter.mxcsr).trans mx,x,proof,mt.trans res⟩,p.consumes⟩
  · exact ⟨.inl enter,⟨fun _ => ip,h.masked⟩,skip,rx,enter.mxcsr,enter.stable.mono stable,.inl enter⟩
  · refine ⟨.inl leave,Registry.PC.Journal.entered p,?_,?_,leave.mxcsr,leave.stable.mono stable,.inl leave⟩
    · unfold Registry.PC.skip
      rw [p.trip.delivery.rip]
      decide
    · rw [p.trip.delivery.rip]
      decide

theorem followKernel (handler : KernelHandler w e sig) (h : Ready w e a) (seg : KernelState a)
    (inputs : ∀ p, P p → Inputs p)
    (proof : AvoidCert P Mark n x Q) (mt : Direct.Matches x (view a)) :
    Resume.PlanCost e sig (KernelTick P w e sig) n k a
      (fun _ c => Ready w e c ∧ KernelState c ∧ SlotModel.Kept a c ∧ DataKept a c ∧
      c.cpu.MXCSR = a.cpu.MXCSR ∧ ∃ y, Q y ∧ Direct.Matches y (view c)) := by
  have start : KernelCursor P w e a Q n k a := ⟨h,seg,.refl _,.refl _,rfl,x,proof,mt⟩
  refine .segment (Inv := KernelCursor P w e a Q) (G := Resume.Eligible sig)
    (Next := fun n m => n = m+1) (Done := fun n => n = 0) start (kernelNormal inputs)
    (kernelPauses handler inputs) id (fun step => step) (fun done => done) ?_
  rintro _ _ _ rfl ⟨post,sc,keep,data,mx,y,fin,my⟩
  cases fin with
  | done result => exact ⟨post,sc,keep,data,mx,y,result,my⟩

end Kernel.Proofs.Direct.RunGuardCold.ScanLog
