import Kernel.Proofs.ProcessRingsStep
import Kernel.Proofs.UserFaultLeafLand
import Kernel.Proofs.UserFaultLeafDispatch
import Kernel.Proofs.UserFaultFilePlan
import Kernel.Proofs.UserFaultGuardControl

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.TrapLanding.Protection
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Registry.PC.FaultLeaf (Keep keepInput)
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 8192
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
variable {k n : Nat} {a b c : PlatformState} {o : StepObs} {x : View} {Q : View → Prop}

abbrev LeafStep (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  Registry.PC.protect fun k a c o => (Step w e sig k a c o ∧
    Frame Keep a.cpu.external c.cpu.external ∧ SysTransition.NoRowChange a c) ∧ a.cpu.RIP ≠ FsRun.lm.rxCopyEntryPc

omit [Kernel.Proofs.NetworkConfig] in
theorem leafStable (hw : valid w) (p : Addr) (hp : Keep p) : Resume.StableByte w p :=
  Inputs.stable hw (keepInput p hp)

omit [Kernel.Proofs.NetworkConfig] in
theorem leafRow {q : Addr} (hp : BootRows q) : Keep q := by
  have := hp.bounds
  exact .inl (.inr (.inr ⟨by omega,by omega⟩))

def LeafCursor (w : InitialWorld) (e : PlatformEnv) (b : PlatformState)
    (Q : View → Prop) : Resume.Assertion Nat :=
  fun n _ c => Ready w e c ∧ UserRun.TrapBacked c.cpu.external ∧ Trap.Segments c ∧ Kept b c ∧
    DataKept b c ∧ Trap.Caches b c ∧
      ∃ x, Registry.PC.FaultLeaf.Landing n x Q ∧ Trap.Matches x (view c)

theorem leafPause (hw : valid w) (irq : Trap.Interruption w e sig k a b o) (src : RunControl a) :
    Step w e sig k a b o ∧ Frame Keep a.cpu.external b.cpu.external ∧
      SysTransition.NoRowChange a b :=
  ⟨pause hw irq src,irq.stable.mono (leafStable hw),
    .trap (.inl irq) (irq.stable.mono fun q hp => leafStable hw q (leafRow hp)) (.inl irq)⟩

theorem leafDetour {z : Bool} {r : StepObs} {d : PlatformState}
    (p : Trap.Pause z w e sig k a d c o r) (ip : inText a.cpu.RIP) (no : Registry.PC.skip a)
    (other : a.cpu.RIP ≠ FsRun.lm.rxCopyEntryPc) :
    Resume.Detour e sig (LeafStep w e sig) k a (k+2) c := by
  have mid : RunControl d := by
    refine ⟨fun _ => ?_,?_⟩
    · rw [p.trip.delivery.rip]; unfold inText; decide
    · rw [p.enter.cpu]; exact RunNmi.enter_masked e (raiseSignal (sig k) a)
  have away : d.cpu.RIP ≠ FsRun.lm.rxCopyEntryPc := by
    rw [p.trip.delivery.rip]; decide
  exact Registry.PC.detour p.trip no
    ⟨leafPause p.before.world (.enter p) ⟨fun _ => ip,p.before.masked⟩,other⟩
    ⟨leafPause p.before.world (.leave p) mid,away⟩

theorem leafNormal :
    Resume.Normal e sig (LeafStep w e sig) (Resume.Eligible sig) (LeafCursor w e b Q)
      (fun n m => n = m+1) (fun n => n = 0) := by
  rintro n k a ⟨h,ba,seg,kept,data,cache,x,proof,mt⟩ more blocked
  cases proof with
  | done => exact (more rfl).elim
  | @issue n x _ pc op site hpc guard safe cont =>
    have raised := h.raise (sig k)
    have clear : ¬ Resume.Pending (raiseSignal (sig k) a) :=
      fun p => blocked ⟨p,raised.free,raised.run.movss⟩
    have atSite : a.cpu.RIP = pc := mt.pc.trans hpc
    obtain ⟨guard',eq⟩ := site.original.1.1.stable mt guard
    obtain ⟨c,o,edge,ret,post,bc,res,carry⟩ :=
      Trap.ordinary (op := op) h ba clear (atSite.symm ▸ site.original.1.1) guard'
    obtain ⟨_,issue,svc⟩ := ret.bus
    rw [eq] at issue res
    have log := issue.guarded svc (leafStable h.world) (safe _)
    have rows : SysTransition.NoRowChange a c := by
      refine .issue h clear (log.2.mono fun _ hp => leafRow hp) ?_
      rw [SysTransition.StoresAvoid,issue.log]
      exact fun q v mem row => (safe _).2 q v mem (leafRow row)
    have ctl : RunControl a := ⟨fun _ => atSite.symm ▸ site.original.1.1.bytes.1,h.masked⟩
    exact ⟨n,c,o,rfl,edge,⟨⟨⟨⟨⟨.inr ⟨op,ret⟩,log.1,log.2.mono fun _ hp => .inl (.inl hp)⟩,
        ret.mxcsrOf site.original.1.2,ctl⟩,log.2,rows⟩,atSite ▸ site.original.2⟩,
        fun hit => site.skip (atSite.symm.trans hit)⟩,
      ⟨post,bc,ret.segments seg,kept.trans ret.kept,data.trans ret.data,cache.trans ret.caches,
        _,cont _,(mt.apply _).trans res⟩,carry⟩

theorem leafPauses (handler : Trap.Handler w e sig) :
    Resume.Pauses e sig (LeafStep w e sig) (Resume.Eligible sig) (LeafCursor w e b Q)
      (fun n => n = 0) := by
  rintro n k a ⟨h,ba,seg,kept,data,cache,x,proof,mt⟩ more go
  have ip : inText a.cpu.RIP ∧ Registry.PC.skip a ∧ a.cpu.RIP ≠ FsRun.lm.rxCopyEntryPc := by
    cases proof with
    | done => exact (more rfl).elim
    | @issue _ _ _ pc _ site hpc _ _ _ =>
      have atSite : a.cpu.RIP = pc := mt.pc.trans hpc
      exact ⟨atSite.symm ▸ site.original.1.1.bytes.1,fun hit => site.skip (atSite.symm.trans hit),
        atSite ▸ site.original.2⟩
  obtain ⟨_,d,c,o,r,p⟩ := handler h seg ip.1 go
  exact ⟨_,c,leafDetour p ip.1 ip.2.1 ip.2.2,
    ⟨p.ready,p.backing ba,p.segments,kept.trans p.kept,data.trans p.data,
      cache.trans p.caches,x,proof,mt.trans p.matchesView⟩,p.consumes⟩

theorem followLeaf (handler : Trap.Handler w e sig) (h : Ready w e b)
    (back : UserRun.TrapBacked b.cpu.external) (seg : Trap.Segments b)
    (proof : Registry.PC.FaultLeaf.Landing n x Q) (mt : Trap.Matches x (view b)) :
    Resume.PlanCost e sig (LeafStep w e sig) n k b
      (fun _ c => Ready w e c ∧ UserRun.TrapBacked c.cpu.external ∧ Trap.Segments c ∧ Kept b c ∧
        DataKept b c ∧ Trap.Caches b c ∧ ∃ y, Q y ∧ Trap.Matches y (view c)) := by
  have start : LeafCursor w e b Q n k b := ⟨h,back,seg,.refl _,.refl _,.refl _,x,proof,mt⟩
  refine .segment (Inv := LeafCursor w e b Q) (G := Resume.Eligible sig) (Next := fun n m => n = m+1)
    (Done := fun n => n = 0) start leafNormal (leafPauses handler) id (fun step => step)
    (fun done => done) ?_
  rintro _ _ _ rfl ⟨post,bc,sc,kept,data,cache,y,fin,my⟩
  cases fin with
  | done result => exact ⟨post,bc,sc,kept,data,cache,y,result,my⟩

abbrev LeafLand (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun k a c o => Registry.PC.protect (ControlledUser w e sig) k a c o ∧
    Frame Keep a.cpu.external c.cpu.external ∧ a.cpu.RIP ≠ FsRun.lm.rxCopyEntryPc ∧
    SysTransition.NoRowChange a c

theorem unshadowLeaf (h : Checked e sig (LeafStep w e sig) k b c o) : LeafLand w e sig k b c o := by
  rcases h with ⟨⟨⟨step,fr,rows⟩,away⟩,no⟩ | ⟨mask,edge,⟨⟨⟨step,fr,rows⟩,away⟩,no⟩⟩
  · exact ⟨⟨unshadow (.inl step),no⟩,fr,away,⟨rows.frame,rows.noHead⟩⟩
  · exact ⟨⟨unshadow (.inr ⟨mask,edge,step⟩),no⟩,fr,away,⟨rows.frame,rows.noHead⟩⟩

end Kernel.Proofs.Direct.SlotModel.TrapLanding.Protection

namespace Kernel.Proofs.Direct.SlotModel.TrapLanding
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Protection (LeafLand)
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 8192
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k : Nat} {i : Fin 16}
  {b : PlatformState}

theorem leafUserPlan (ctx : Context w e b) (h : UserRun.Trap i b) (sv : UserRun.UserSaved b) :
    ∃ v, UserFault.Hardware v ∧
      Resume.PlanCost e sig (LeafLand w e sig) (cost v) k b (fun _ c => Dispatched w e i v b c) := by
  obtain ⟨v,hv,proof⟩ := Registry.PC.FaultLeaf.Land.SlotModel.TrapLanding.Protection.user sv
  have ready := ctx.ready h
  have work := Protection.followLeaf (k := k) (sig := sig) (Trap.handler ctx.env)
    ready h.memory.trap (segments h) proof (Trap.Matches.refl _)
  have physical := (Masked.ofReady ready).plan (cost_pos v) work
  refine ⟨v,hv,?_⟩
  apply (physical.map (Q := LeafLand w e sig) fun _ _ _ _ _ p => Protection.unshadowLeaf p).weaken
  rintro _ c ⟨post,back,sc,keep,data,cache,y,result,mt⟩
  have done := result.matches mt
  have ss : c.cpu.SS = b.cpu.SS :=
    TrapStack.preserve (b := normalized b) h.ss cache
  have tables := done.tables
  have image := h.image
  have same : DataKept b c := ⟨data.ds,data.es,data.fs,data.gs,data.debugctl⟩
  have kept : Kept b c := ⟨⟨keep.regs.registers,keep.regs.pat,keep.regs.deft,keep.regs.fixed,
    keep.regs.base,keep.regs.mask,keep.regs.mxcsrMask⟩,keep.tables⟩
  refine ⟨post,back,sc,cache.cs h.cs,ss,?_,kept,same,same.segments h.segments,
    kept.root.trans h.root,h.system.transfer kept.regs,?_,h.memory.holes.keep tables,done⟩
  · unfold TrapStack
    rw [ss]
    exact h.ss
  · exact ⟨image.boot.frame tables,image.devices.frame tables,
      fun s => (image.slots s).frame (tables.mono (UserState.pages_area s)),post.tables.installed⟩

end Kernel.Proofs.Direct.SlotModel.TrapLanding

namespace Kernel.Proofs.Direct.SlotModel.Trap
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Direct.LoaderBoundary (AvoidCert)
open _root_.Kernel.Proofs.Direct.SlotModel.SysTransition (ControlStep)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {P : Addr → Prop}
  {k n : Nat} {a b c : PlatformState} {o : StepObs} {Q : View → Prop}

abbrev MxOther (P : Addr → Prop) (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  Registry.PC.protect fun k a c o => (ControlStep P w e sig k a c o ∧ c.cpu.MXCSR = a.cpu.MXCSR) ∧
    a.cpu.RIP ≠ FsRun.lm.rxCopyEntryPc ∧
    (Interruption w e sig k a c o ∨
      Direct.LoaderBoundary.Avoids P (storesAt e (raiseSignal (sig k) a)))

def MxOtherCursor (P : Addr → Prop) (w : InitialWorld) (e : PlatformEnv) (a : PlatformState)
    (Q : View → Prop) : Resume.Assertion Nat :=
  fun n _ b => Ready w e b ∧ UserRun.TrapBacked b.cpu.external ∧ Segments b ∧
    Kept a b ∧ DataKept a b ∧ Caches a b ∧ b.cpu.MXCSR = a.cpu.MXCSR ∧
    ∃ x, AvoidCert P Registry.PC.Avoid.OtherSite n x Q ∧ Direct.Matches x (view b)

theorem mxOtherNormal (stable : ∀ p, P p → Resume.StableByte w p) :
    Resume.Normal e sig (MxOther P w e sig) (Resume.Eligible sig) (MxOtherCursor P w e a Q)
      (fun n m => n = m+1) (fun n => n = 0) := by
  rintro n k b ⟨h,back,seg,keep,data,cache,mx,x,proof,mt⟩ more blocked
  cases proof with
  | done => exact (more rfl).elim
  | @issue n x _ pc op site hpc guard safe cont =>
    have raised := h.raise (sig k)
    have clear : ¬ Resume.Pending (raiseSignal (sig k) b) :=
      fun p => blocked ⟨p,raised.free,raised.run.movss⟩
    have atSite : b.cpu.RIP = pc := mt.pc.trans hpc
    obtain ⟨guard',eq⟩ := site.1.original.site.stable mt guard
    obtain ⟨c,o,edge,ret,post,after,res,carry⟩ :=
      ordinary (op := op) h back clear (atSite.symm ▸ Site.ofSlot site.1.original.site) guard'
    have same : c.cpu.MXCSR = b.cpu.MXCSR := ret.mxcsrOf site.1.original.stable
    obtain ⟨t,issue,svc⟩ := ret.bus
    rw [eq] at issue res
    have control : RunControl b := ⟨fun _ => atSite.symm ▸ site.1.original.site.bytes.1,h.masked⟩
    refine ⟨n,c,o,rfl,edge,⟨⟨⟨⟨⟨.inr ⟨op,ret⟩,issue.guarded svc stable (safe _)⟩,control⟩,same⟩,
        atSite ▸ site.2,.inr (issue.log.symm ▸ safe _)⟩,fun hit => site.1.skip (atSite.symm.trans hit)⟩,
      ⟨post,after,ret.segments seg,keep.trans ret.kept,data.trans ret.data,cache.trans ret.caches,
        same.trans mx,_,cont _,(mt.apply _).trans res.ordinary⟩,carry⟩

theorem mxOtherPauses (handler : Handler w e sig) (stable : ∀ p, P p → Resume.StableByte w p) :
    Resume.Pauses e sig (MxOther P w e sig) (Resume.Eligible sig) (MxOtherCursor P w e a Q)
      (fun n => n = 0) := by
  rintro n k b ⟨h,back,seg,keep,data,cache,mx,x,proof,mt⟩ more go
  have ip : inText b.cpu.RIP ∧ Registry.PC.skip b ∧ b.cpu.RIP ≠ FsRun.lm.rxCopyEntryPc := by
    cases proof with
    | done => exact (more rfl).elim
    | @issue _ _ _ pc _ site hpc _ _ _ =>
      have eq : b.cpu.RIP = pc := mt.pc.trans hpc
      rw [eq]
      exact ⟨site.1.original.site.bytes.1,fun hit => site.1.skip (eq.symm.trans hit),site.2⟩
  have before : RunControl b := ⟨fun _ => ip.1,h.masked⟩
  obtain ⟨_,d,c,o,r,p⟩ := handler h seg ip.1 go
  have enter := (Interruption.enter p).mxcsr
  have leave := (Interruption.leave p).mxcsr
  have away : d.cpu.RIP ≠ FsRun.lm.rxCopyEntryPc := by
    rw [p.trip.delivery.rip]; decide
  exact ⟨_,c,Registry.PC.detour p.trip ip.2.1
      ⟨⟨⟨(Interruption.enter p).guarded stable,before⟩,enter⟩,ip.2.2,.inl (.enter p)⟩
      ⟨⟨⟨(Interruption.leave p).guarded stable,FaultDispatch.Journal.mid p⟩,leave⟩,away,.inl (.leave p)⟩,
    ⟨p.ready,p.backing back,p.segments,keep.trans p.kept,data.trans p.data,cache.trans p.caches,
      (leave.trans enter).trans mx,x,proof,mt.trans p.matchesView.ordinary⟩,p.consumes⟩

theorem followMxOther {x : View} (handler : Handler w e sig) (h : Ready w e a)
    (back : UserRun.TrapBacked a.cpu.external) (seg : Segments a)
    (stable : ∀ p, P p → Resume.StableByte w p)
    (proof : AvoidCert P Registry.PC.Avoid.OtherSite n x Q)
    (mt : Direct.Matches x (view a)) :
    Resume.PlanCost e sig (MxOther P w e sig) n k a (fun _ c =>
      Ready w e c ∧ UserRun.TrapBacked c.cpu.external ∧ Segments c ∧ Kept a c ∧
        DataKept a c ∧ Caches a c ∧ c.cpu.MXCSR = a.cpu.MXCSR ∧
        ∃ y, Q y ∧ Direct.Matches y (view c)) := by
  have start : MxOtherCursor P w e a Q n k a := ⟨h,back,seg,.refl _,.refl _,.refl _,rfl,x,proof,mt⟩
  refine .segment (Inv := MxOtherCursor P w e a Q) (G := Resume.Eligible sig)
    (Next := fun n m => n = m+1) (Done := fun n => n = 0) start (mxOtherNormal stable)
    (mxOtherPauses handler stable) id (fun step => step) (fun done => done) ?_
  rintro _ _ _ rfl ⟨post,bc,sc,keep,data,cache,mx,y,fin,my⟩
  cases fin with
  | done out => exact ⟨post,bc,sc,keep,data,cache,mx,y,out,my⟩

end Kernel.Proofs.Direct.SlotModel.Trap

namespace Kernel.Proofs.Direct.SlotModel.FaultDispatch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Registry.PC.FaultLeaf (Keep DispatchKeep keepInput)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {k : Nat} {b : PlatformState} {i : Fin 16} {jj : Fin 32}

omit [Kernel.Proofs.NetworkConfig] in
theorem Caller.leafFiled {x' : View} (h : Caller i jj x') :
    Registry.PC.FaultLeaf.Proof (steps jj) x' (Exiting (saved x') i (signal jj.val)) := by
  apply Registry.PC.FaultLeaf.Dispatch.SlotModel.FaultDispatch.Journal.dispatch jj h.pc h.sp h.arg _ h.num
  rw [SysTransition.current_load,h.slot]
  rfl

omit [Kernel.Proofs.NetworkConfig] in
theorem leafStable (hw : valid w) (p : Addr) (hp : DispatchKeep p) : Resume.StableByte w p := by
  apply Trap.Inputs.stable hw
  rcases hp with main | ist
  · exact .inl (keepInput p main)
  · exact .inr ist

theorem Context.leafCall (h : Context w e b) (he : EnvValid c6iMetalLayout e)
    (owner : Owner i b) (call : Caller i jj (view b)) :
    Resume.PlanCost e sig (Trap.MxOther DispatchKeep w e sig)
      (steps jj) k b (fun _ c => ExitReached w e i jj b c ∧ c.cpu.MXCSR = b.cpu.MXCSR) := by
  have stable := leafStable (w := w) h.ready.world
  have same : ∀ y, Exiting (saved (view b)) i (signal jj.val) y →
      Frame Trap.Ist b.cpu.external y.ram := by
    intro y run
    refine run.frame.mono ?_
    intro p hit
    unfold Trap.Ist at hit
    unfold Window
    omega
  have plan := Trap.followMxOther (k := k) (sig := sig) (Trap.handler he) h.ready h.back h.segments
    stable call.leafFiled (.refl _)
  apply plan.history.weaken
  rintro l c ⟨path,_,ready,back,_,keep,data,caches,mx,y,run,mt⟩
  have guardedPath := path.map (Q := Trap.Guarded Journal.Keep w e sig) fun _ _ _ _ _ step =>
    ⟨step.1.1.1.1.1,step.1.1.1.1.2.1,step.1.1.1.1.2.2.mono fun _ hp => by
      rcases hp with main | ist
      · exact .inl (.inl (.inl main))
      · exact .inr ist⟩
  have tmt := Journal.matchIst guardedPath mt (same y run)
  have exit := call.exit run tmt
  have ss := h.stack_eq caches
  have ctx := h.exit owner.root call ready back keep data (caches.cs h.cs) ss exit
  exact ⟨⟨ctx.1,owner.exit keep exit,exit,keep,data,ss⟩,mx⟩

end Kernel.Proofs.Direct.SlotModel.FaultDispatch
