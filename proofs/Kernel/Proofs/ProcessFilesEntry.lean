import Kernel.Proofs.AssemblyDriverCheckedEntry
import Kernel.Proofs.UserCopyReplay

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles
open X86.Machine Kernel.Spec Kernel.Spec.Platform

def Before (pc : Addr) : Prop :=
  pc ≠ KernelLinkMap.pinned.rxCopyEntryPc ∧ pc ≠ 0x200cae

def WithBefore (P : Check) : Check :=
  fun k a c o => P k a c o ∧ Before a.cpu.RIP

end Kernel.Proofs.Direct.ProcessFiles

namespace Kernel.Proofs.Direct.SlotModel.TrapLanding.Debug.Visits.FilePC
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.Registry
open Direct.ProcessFiles (Before)
set_option autoImplicit false
set_option maxHeartbeats 350000
set_option maxRecDepth 8192
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
variable {k n : Nat} {i : Fin 16}
variable {a b c d : PlatformState} {x : View} {Q : View → Prop}

open Kernel.Spec.Guarantees.Definitions
open DriverLog (ordinaryMiss deliverMiss nmiMiss)

def Site (pc : Addr) (op : Form) : Prop :=
  Registry.PC.Site Logged.Site pc op ∧ Before pc

abbrev Stub := Direct.LoaderBoundary.AvoidCert Inputs Site

omit [Kernel.Proofs.NetworkConfig] in
theorem marked {pc : Addr} {op : Form} (site : Logged.Site pc op)
    (ok : (pc == 0x202310) = false)
    (other : (pc == 0x205b90 || pc == 0x200cae) = false) : Site pc op := by
  refine ⟨Visits.marked site ok,?_,?_⟩ <;> intro hit <;> subst pc <;> revert other <;> decide

copy_replay Kernel.Proofs.FilesStub [
  Kernel.Proofs.Direct.SlotModel.TrapLanding.Debug.Visits.DriverPC.Site => Kernel.Proofs.Direct.SlotModel.TrapLanding.Debug.Visits.FilePC.Site,
  Kernel.Proofs.Direct.SlotModel.TrapLanding.Debug.Visits.DriverPC.Stub => Kernel.Proofs.Direct.SlotModel.TrapLanding.Debug.Visits.FilePC.Stub,
  Kernel.Proofs.Direct.SlotModel.TrapLanding.Debug.Visits.DriverPC.marked => Kernel.Proofs.Direct.SlotModel.TrapLanding.Debug.Visits.FilePC.marked
] in Kernel.Proofs.Direct.SlotModel.TrapLanding.Debug.Visits.DriverPC.kernel_saved

def Guard (e : PlatformEnv) (sig : SignalSchedule) (P : Check) : Check :=
  fun k a c o => DriverLog.Guard e sig P k a c o ∧ Before a.cpu.RIP

omit [Kernel.Proofs.NetworkConfig] in
theorem stubText (last : ∀ y, Q y → inText y.pc) (proof : Stub n x Q) : inText x.pc := by
  cases proof with
  | done hx => exact last _ hx
  | issue site pc _ _ _ => rw [pc]; exact site.1.original.1.bytes.1

def Cursor (w : InitialWorld) (e : PlatformEnv) (b : PlatformState)
    (Q : View → Prop) : Resume.Assertion Nat :=
  fun n _ c => Ready w e c ∧ UserRun.TrapBacked c.cpu.external ∧ Trap.Segments c ∧ Kept b c ∧
    DataKept b c ∧ Trap.Caches b c ∧ ∃ x, Stub n x Q ∧ Trap.Matches x (view c)

theorem detour {z : Bool} {o r : StepObs} (p : Trap.Pause z w e sig k a b c o r)
    (text : inText a.cpu.RIP) (no : PC.skip a) (other : Before a.cpu.RIP) :
    Resume.Detour e sig (Guard e sig (Logged.StubStep w e sig)) k a (k+2) c := by
  have mid : RunControl b := by
    refine ⟨fun _ => ?_,?_⟩
    · rw [p.trip.delivery.rip]; unfold inText; decide
    · rw [p.enter.cpu]; exact RunNmi.enter_masked e (raiseSignal (sig k) a)
  have ip : c.cpu.RIP = a.cpu.RIP := p.matchesView.pc
  refine p.trip.detour ⟨⟨⟨⟨Logged.pause (.enter p),no⟩,⟨fun _ => text,p.before.masked⟩,mid⟩,?_⟩,other⟩
    ⟨⟨⟨⟨Logged.pause (.leave p),by unfold PC.skip; rw [p.trip.delivery.rip]; decide⟩,
      mid,⟨fun _ => ip.symm ▸ text,p.ready.masked⟩⟩,?_⟩,by rw [p.trip.delivery.rip]; unfold Before; decide⟩
  · intro q v mem bad
    exact nmiMiss (perm_nmiFrameAddresses_subset (prof := awsInterruptProfile)
      (by decide) (by decide) p.trip.delivery.stores q v mem) bad
  · intro q v mem
    rw [p.trip.restore.stores] at mem
    contradiction

theorem normal (last : ∀ y, Q y → inText y.pc) :
    Resume.Normal e sig (Guard e sig (Logged.StubStep w e sig)) (Resume.Eligible sig) (Cursor w e b Q)
      (fun n m => n = m+1) (fun n => n = 0) := by
  rintro n k a ⟨h,ba,seg,kept,data,cache,x,proof,mt⟩ more blocked
  cases proof with
  | done => exact (more rfl).elim
  | @issue n x _ pc op site hpc guard safe cont =>
    have raised := h.raise (sig k)
    have clear : ¬ Resume.Pending (raiseSignal (sig k) a) :=
      fun p => blocked ⟨p,raised.free,raised.run.movss⟩
    have atSite : a.cpu.RIP = pc := mt.pc.trans hpc
    obtain ⟨guard',eq⟩ := site.1.original.1.stable mt guard
    obtain ⟨c,o,edge,ret,post,bc,res,carry⟩ :=
      Trap.ordinary (op := op) h ba clear (atSite.symm ▸ site.1.original.1) guard'
    obtain ⟨_,issue,svc⟩ := ret.bus
    rw [eq] at issue res
    have log := issue.guarded svc (fun _ => Inputs.stable h.world) (safe _)
    have tail := cont (reading e sig op k a)
    have next := (mt.apply (op.eval x (reading e sig op k a))).trans res
    exact ⟨n,c,o,rfl,edge,
      ⟨⟨⟨⟨⟨⟨.inl (.inr ⟨op,ret⟩),log.2,ret.mxcsrOf site.1.original.2⟩,log.1⟩,
        fun eq => site.1.skip (atSite.symm.trans eq)⟩,
        ⟨fun _ => atSite.symm ▸ site.1.original.1.bytes.1,h.masked⟩,
        control post next (stubText last tail)⟩,ordinaryMiss issue (safe _)⟩,
        atSite.symm ▸ site.2⟩,
      ⟨post,bc,ret.segments seg,kept.trans ret.kept,data.trans ret.data,cache.trans ret.caches,
        _,tail,next⟩,carry⟩

theorem pauses (handler : Trap.Handler w e sig) :
    Resume.Pauses e sig (Guard e sig (Logged.StubStep w e sig)) (Resume.Eligible sig) (Cursor w e b Q)
      (fun n => n = 0) := by
  rintro n k a ⟨h,ba,seg,kept,data,cache,x,proof,mt⟩ more go
  have both : inText a.cpu.RIP ∧ PC.skip a ∧ Before a.cpu.RIP := by
    cases proof with
    | done => exact (more rfl).elim
    | @issue _ _ _ pc _ site hpc _ _ _ =>
      have atSite : a.cpu.RIP = pc := mt.pc.trans hpc
      exact ⟨atSite.symm ▸ site.1.original.1.bytes.1,(fun eq => site.1.skip (atSite.symm.trans eq)),
        atSite.symm ▸ site.2⟩
  obtain ⟨_,d,c,o,r,p⟩ := handler h seg both.1 go
  exact ⟨_,c,detour p both.1 both.2.1 both.2.2,
    ⟨p.ready,p.backing ba,p.segments,kept.trans p.kept,data.trans p.data,
      cache.trans p.caches,x,proof,mt.trans p.matchesView⟩,p.consumes⟩

theorem follow (handler : Trap.Handler w e sig) (h : Ready w e b)
    (back : UserRun.TrapBacked b.cpu.external) (seg : Trap.Segments b)
    (proof : Stub n x Q) (mt : Trap.Matches x (view b)) (last : ∀ y, Q y → inText y.pc) :
    Resume.PlanCost e sig (Guard e sig (Logged.StubStep w e sig)) n k b
      (fun _ c => Ready w e c ∧ UserRun.TrapBacked c.cpu.external ∧ Trap.Segments c ∧ Kept b c ∧
        DataKept b c ∧ Trap.Caches b c ∧ ∃ y, Q y ∧ Trap.Matches y (view c)) := by
  have start : Cursor w e b Q n k b := ⟨h,back,seg,.refl _,.refl _,.refl _,x,proof,mt⟩
  refine .segment (Inv := Cursor w e b Q) (G := Resume.Eligible sig) (Next := fun n m => n = m+1)
    (Done := fun n => n = 0) start (normal last) (pauses handler) id (fun step => step) (fun done => done) ?_
  rintro _ _ _ rfl ⟨post,bc,sc,kept,data,cache,y,fin,my⟩
  cases fin with
  | done result => exact ⟨post,bc,sc,kept,data,cache,y,result,my⟩

theorem restore (he : EnvValid c6iMetalLayout e) (ready : Ready w e d)
    (trap : UserRun.Trap i d) (saved : UserRun.KernelSaved c d) (q : CallClean c) :
    Resume.PlanCost e sig (Guard e sig (Logged.StubStep w e sig)) 12 k d (fun _ z => Restored w e i c d z) := by
  have handler : Trap.Handler w e sig := Trap.handler he
  have seg : Trap.Segments d := .inl (.kernel trap.cs saved.ss)
  have start := follow (k := k) handler ready trap.memory.trap seg (Kernel.Proofs.FilesStub.Kernel.Proofs.Direct.SlotModel.TrapLanding.Debug.Visits.DriverPC.kernel_saved saved q) (.refl _)
    (fun _ fin => by rw [fin.pc]; unfold inText; decide)
  apply start.bind (m := 1)
  rintro j x ⟨post,back,sc,kept,data,cache,y,p,mt⟩
  have pc : x.cpu.RIP = 0x207221 := mt.pc.trans p.pc
  have text : inText x.cpu.RIP := by rw [pc]; unfold inText; decide
  refine Live.single (G := Resume.Eligible sig)
    (I := fun _ u => Ready w e u ∧ UserRun.TrapBacked u.cpu.external ∧ Trap.Segments u ∧
      Kept d u ∧ DataKept d u ∧ Trap.Caches d u ∧ Trap.Matches y (view u))
    ⟨post,back,sc,kept,data,cache,mt⟩ ?_ ?_
  · rintro l u _ _ ⟨hu,bu,_,ku,du,cu,mu⟩ clear
    have now := p.atReturn saved q mu (cu.cs trap.cs) (cu.ss saved.ss)
    have no : PC.skip u := by unfold PC.skip; rw [now.pc]; decide
    have free : ¬ Resume.Pending (raiseSignal (sig l) u) :=
      fun event => clear ⟨event,(hu.raise (sig l)).free,(hu.raise (sig l)).run.movss⟩
    obtain ⟨z,o,edge,r,carry⟩ := now.step he q hu free
    have src : RunControl u := ⟨fun _ => by rw [now.pc]; unfold inText; decide,hu.masked⟩
    have dst : RunControl z := ⟨fun _ => by rw [r.registers.2.1]; unfold inText; decide,r.ready.masked⟩
    exact ⟨z,o,edge,⟨⟨⟨⟨⟨.resumed r,Logged.resume r⟩,no⟩,src,dst⟩,by
      intro q v mem
      rw [r.iret.bus.stores] at mem
      contradiction⟩,by rw [now.pc]; unfold Before; decide⟩,
      now.restored saved trap bu ku du r,carry⟩
  · rintro l u _ _ ⟨hu,bu,su,ku,du,cu,mu⟩ go
    have here : u.cpu.RIP = x.cpu.RIP := mu.pc.trans mt.pc.symm
    have no : PC.skip u := by unfold PC.skip; rw [here,pc]; decide
    obtain ⟨_,d',z,o,r,pause⟩ := handler hu su (here.symm ▸ text) go
    exact ⟨_,z,detour pause (here.symm ▸ text) no (by rw [here,pc]; unfold Before; decide),
      ⟨pause.ready,pause.backing bu,pause.segments,ku.trans pause.kept,du.trans pause.data,
        cu.trans pause.caches,mu.trans pause.matchesView⟩,pause.consumes⟩

theorem priority (db : UserRun.SysDebug i c) (entry : UserRun.DebugEntry w e sig k i c)
    (pre : Service.Precise w c) :
    let a := raiseSignal (sig k) c
    let d := (complete e a (UserFault.debugResult e a)).1
    Resume.PlanCost e sig (Guard e sig (Logged.Checked w e sig)) 1 k c (fun j z => j = k+1 ∧ z = d) := by
  have src : RunControl c := ⟨fun _ => by rw [db.rip]; unfold inText; decide,(db.dispatch e).masked⟩
  have dst := entry.retirement.control entry.landing.1.world
  refine Live.single (I := fun j x => j = k ∧ x = c) (G := fun _ _ => False)
    ⟨rfl,rfl⟩ ?_ (fun _ _ _ impossible => impossible.elim)
  rintro _ _ _ _ ⟨rfl,rfl⟩ _
  exact ⟨_,_,entry.retirement.step.retire,⟨⟨⟨⟨⟨.inr ⟨i,db,entry,pre,rfl⟩,Logged.delivery entry⟩,
    by unfold PC.skip; rw [db.rip]; decide⟩,src,dst⟩,deliverMiss entry⟩,by rw [db.rip]; unfold Before; decide⟩,
    ⟨rfl,rfl⟩,fun h => h⟩

theorem plan (he : EnvValid c6iMetalLayout e) (db : UserRun.SysDebug i c)
    (entry : UserRun.DebugEntry w e sig k i c) (clean : CallClean c)
    (off : UserInstr.BusLockOff c.cpu) (old : UserRun.Conditions w sig k c) :
    let a := raiseSignal (sig k) c
    let d := (complete e a (UserFault.debugResult e a)).1
    Resume.PlanCost e sig (Guard e sig (Logged.Checked w e sig)) 13 k c (Reentry w e sig i k c d) := by
  apply (priority db entry old.precise).bind (m := 12)
  rintro _ _ ⟨rfl,rfl⟩
  obtain ⟨ready,_,trap,saved,fr⟩ := entry.landing
  have tail := (restore (sig := sig) (k := k+1) he ready trap saved clean).history
  apply (tail.map (Q := Guard e sig (Logged.Checked w e sig))
    fun _ _ _ _ _ p => ⟨⟨⟨⟨⟨.inl p.1.1.1.1.1,p.1.1.1.1.2⟩,p.1.1.1.2⟩,p.1.1.2⟩,p.1.2⟩,p.2⟩).weaken
  rintro l z ⟨span,lo,r⟩
  have path := span.map (Q := Preserving w e sig) fun _ _ _ _ _ p => p.1.1.1.1.1
  have atL : AtLstar w e i c _ z := ⟨r,fr.trans r.frame,trap.system.transfer r.kept.regs,
    r.image trap,trap.memory.holes.keep r.tables⟩
  have selected := atL.selected (path.map fun _ _ _ _ _ h => h.step) trap.memory off
  refine ⟨atL,selected,Preserving.conditions path (entry.conditions old) r.ready r.kernel,
    path,?_,lo⟩
  have start := Debug.delivery entry db old.precise
  exact (Span.snoc (.zero _ _) entry.retirement.step.retire start).trans
    (path.map fun _ _ _ _ _ h => h.passage)

end Kernel.Proofs.Direct.SlotModel.TrapLanding.Debug.Visits.FilePC

namespace Kernel.Proofs.Direct.ProcessFiles
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World Kernel.Proofs.Checked.Execution
open SlotModel.SysTransition SlotModel.TrapLanding.Debug
set_option autoImplicit false

theorem entry {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b : PlatformState} {j n : Nat} {i : Fin 16} {ip : Addr} (h : IssuedCall w e sig b j i n ip) :
    ∃ cost, (cost = 0 ∨ cost = 13) ∧
      Resume.PlanCost e sig (WithBefore (Visits.DriverPC.Guard e sig (Logged.Checked w e sig)))
        cost (j+1) (traceWith e sig b (j+1)) (AtDispatchEntry w e sig b j i ip) := by
  rcases h.call.dispatch with ⟨_,ready⟩ | ⟨_,pending,db⟩
  · exact ⟨0,.inl rfl,.here (h.direct ready)⟩
  have work := Visits.FilePC.plan h.env pending db h.clean h.start.off h.call.conditions
  exact ⟨13,.inr rfl,(work.map (Q := WithBefore
    (Visits.DriverPC.Guard e sig (Logged.Checked w e sig))) fun _ _ _ _ _ s =>
      ⟨⟨s.1,s.2.1⟩,s.2⟩).weaken fun endState => h.resumed endState⟩

end Kernel.Proofs.Direct.ProcessFiles
