import Kernel.Proofs.TrapLandingGuardedCopy
import Kernel.Proofs.SlotModelTrapGuard

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.TrapLanding
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
set_option autoImplicit false
set_option maxHeartbeats 350000
set_option maxRecDepth 8192
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
variable {k j n : Nat} {i : Fin 16} {o : StepObs}
variable {a b c : PlatformState} {x : View} {Q : View → Prop}

def GuardedUser (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun k b c o => UserStep w e sig k b c o ∧ RunMac.BeforeStore e (raiseSignal (sig k) b)

def ProtectedUser (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun k b c o => GuardedUser w e sig k b c o ∧
    Frame SlotModel.LoaderBoundary.Protected b.cpu.external c.cpu.external ∧
    c.cpu.MXCSR = b.cpu.MXCSR

def ControlledUser (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun k b c o => ProtectedUser w e sig k b c o ∧ RunControl b

namespace Protection

def Step (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun k b c o => Trap.ProtectedStep w e sig k b c o ∧ c.cpu.MXCSR = b.cpu.MXCSR ∧ RunControl b

theorem unshadow (h : Checked e sig (Step w e sig) k b c o) :
    ControlledUser w e sig k b c o := by
  rcases h with ⟨⟨step,log,fr⟩,mx,src⟩ | ⟨mask,edge,⟨step,log,fr⟩,mx,src⟩
  · exact ⟨⟨⟨.inl step,log⟩,fr,mx⟩,src⟩
  have check : UserStep w e sig k b c o := .inr ⟨mask,edge,step⟩
  have ctl : RunControl b := ⟨src.text,src.masked⟩
  refine ⟨⟨⟨check,⟨check.replays,?_,?_⟩⟩,fr,mx⟩,ctl⟩
  · rw [(mask.raise (sig k)).stores,← normalize_raise]
    exact log.protect
  · rw [(mask.raise (sig k)).stores,← normalize_raise]
    exact log.skip

omit [Kernel.Proofs.NetworkConfig] in
theorem stable (hw : valid w) (p : Addr) (hp : SlotModel.LoaderBoundary.Protected p) :
    Resume.StableByte w p :=
  Inputs.stable hw (SysTransition.protectedInput p hp)

theorem pause (hw : valid w) (irq : Trap.Interruption w e sig k a b o)
    (src : RunControl a) : Step w e sig k a b o :=
  ⟨irq.guarded (stable hw),irq.mxcsr,src⟩

theorem detour {z : Bool} {r : StepObs} (p : Trap.Pause z w e sig k a b c o r)
    (ip : inText a.cpu.RIP) : Resume.Detour e sig (Step w e sig) k a (k+2) c := by
  have mid : RunControl b := by
    refine ⟨fun _ => ?_,?_⟩
    · rw [p.trip.delivery.rip]; unfold inText; decide
    · rw [p.enter.cpu]; exact RunNmi.enter_masked e (raiseSignal (sig k) a)
  exact p.trip.detour (pause p.before.world (.enter p) ⟨fun _ => ip,p.before.masked⟩)
    (pause p.before.world (.leave p) mid)

def Cursor (w : InitialWorld) (e : PlatformEnv) (b : PlatformState)
    (Q : View → Prop) : Resume.Assertion Nat :=
  fun n _ c => Ready w e c ∧ UserRun.TrapBacked c.cpu.external ∧ Trap.Segments c ∧ Kept b c ∧
    DataKept b c ∧ Trap.Caches b c ∧ ∃ x, Block n x Q ∧ Trap.Matches x (view c)

theorem normal :
    Resume.Normal e sig (Step w e sig) (Resume.Eligible sig) (Cursor w e b Q)
      (fun n m => n = m+1) (fun n => n = 0) := by
  rintro n k a ⟨h,ba,seg,kept,data,cache,x,proof,mt⟩ more blocked
  cases proof with
  | done => exact (more rfl).elim
  | @issue n x _ pc op site hpc guard safe cont =>
    have raised := h.raise (sig k)
    have clear : ¬ Resume.Pending (raiseSignal (sig k) a) :=
      fun p => blocked ⟨p,raised.free,raised.run.movss⟩
    have atSite : a.cpu.RIP = pc := mt.pc.trans hpc
    obtain ⟨guard',eq⟩ := site.1.stable mt guard
    obtain ⟨c,o,edge,ret,post,bc,res,carry⟩ :=
      Trap.ordinary (op := op) h ba clear (atSite.symm ▸ site.1) guard'
    obtain ⟨_,issue,svc⟩ := ret.bus
    rw [eq] at issue res
    have log := issue.guarded svc (stable h.world) (safe _)
    have ctl : RunControl a := ⟨fun _ => atSite.symm ▸ site.1.bytes.1,h.masked⟩
    exact ⟨n,c,o,rfl,edge,⟨⟨.inr ⟨op,ret⟩,log⟩,ret.mxcsrOf site.2,ctl⟩,
      ⟨post,bc,ret.segments seg,kept.trans ret.kept,data.trans ret.data,cache.trans ret.caches,
        _,cont _,(mt.apply _).trans res⟩,carry⟩

theorem pauses (handler : Trap.Handler w e sig) :
    Resume.Pauses e sig (Step w e sig) (Resume.Eligible sig) (Cursor w e b Q)
      (fun n => n = 0) := by
  rintro n k a ⟨h,ba,seg,kept,data,cache,x,proof,mt⟩ more go
  have ip : inText a.cpu.RIP := by
    cases proof with
    | done => exact (more rfl).elim
    | @issue _ _ _ pc _ site hpc _ _ _ =>
      have atSite : a.cpu.RIP = pc := mt.pc.trans hpc
      rw [atSite]
      exact site.1.bytes.1
  obtain ⟨_,d,c,o,r,p⟩ := handler h seg ip go
  exact ⟨_,c,detour p ip,
    ⟨p.ready,p.backing ba,p.segments,kept.trans p.kept,data.trans p.data,
      cache.trans p.caches,x,proof,mt.trans p.matchesView⟩,p.consumes⟩

theorem follow (handler : Trap.Handler w e sig) (h : Ready w e b)
    (back : UserRun.TrapBacked b.cpu.external) (seg : Trap.Segments b)
    (proof : Block n x Q) (mt : Trap.Matches x (view b)) :
    Resume.PlanCost e sig (Step w e sig) n k b
      (fun _ c => Ready w e c ∧ UserRun.TrapBacked c.cpu.external ∧ Trap.Segments c ∧ Kept b c ∧
        DataKept b c ∧ Trap.Caches b c ∧ ∃ y, Q y ∧ Trap.Matches y (view c)) := by
  have start : Cursor w e b Q n k b := ⟨h,back,seg,.refl _,.refl _,.refl _,x,proof,mt⟩
  refine .segment (Inv := Cursor w e b Q) (G := Resume.Eligible sig) (Next := fun n m => n = m+1)
    (Done := fun n => n = 0) start normal (pauses handler) id (fun step => step) (fun done => done) ?_
  rintro _ _ _ rfl ⟨post,bc,sc,kept,data,cache,y,fin,my⟩
  cases fin with
  | done result => exact ⟨post,bc,sc,kept,data,cache,y,result,my⟩

end Protection

theorem controlled_user_plan (ctx : Context w e b) (h : UserRun.Trap i b) (sv : UserRun.UserSaved b) :
    ∃ v, UserFault.Hardware v ∧ Resume.PlanCost e sig (ControlledUser w e sig) (cost v) k b
      (fun _ c => Dispatched w e i v b c) := by
  obtain ⟨v,hv,proof⟩ := Protection.user sv
  have ready := ctx.ready h
  have work := Protection.follow (k := k) (sig := sig) (Trap.handler ctx.env)
    ready h.memory.trap (segments h) proof (Trap.Matches.refl _)
  have physical := (Masked.ofReady ready).plan (cost_pos v) work
  refine ⟨v,hv,?_⟩
  apply (physical.map (Q := ControlledUser w e sig) fun _ _ _ _ _ p => Protection.unshadow p).weaken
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
