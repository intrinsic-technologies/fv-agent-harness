import Kernel.Proofs.ProcessOutsideRejectJournal

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessOutside.ScheduleProof.Reject
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open RunGuardCold
open SlotModel (Ready DataKept)
open SlotModel.FaultDispatch (RestorePoint restoreCurrent)
open SlotModel.FaultDispatch.PrepCleanup (RichStep)
open SlotModel.SysTransition (AtBadExit badExitCost)
open SlotModel.Schedule (stateWord)
open ProcessSwitch (InvalidReply)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 640000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k n : Nat}
  {b a c : PlatformState} {o : StepObs} {Q : View → Prop} {x : View}

def Cursor (w : InitialWorld) (e : PlatformEnv) (b : PlatformState)
    (Q : View → Prop) : Resume.Assertion Nat :=
  fun n _ c => Ready w e c ∧ UserRun.TrapBacked c.cpu.external ∧ SlotModel.Trap.Segments c ∧
    SlotModel.Kept b c ∧ DataKept b c ∧ SlotModel.Trap.Caches b c ∧ c.cpu.MXCSR = b.cpu.MXCSR ∧
    ∃ x, LoaderBoundary.AvoidCert Return.kept ScanLog.Mark n x Q ∧ SlotModel.Trap.Matches x (view c)

abbrev Tick := ScanLog.TrapTick Return.kept

theorem rich (step : Tick w e sig k a c o) : RichStep w e sig k a c o := by
  obtain ⟨⟨⟨checked,safe,fr⟩,ctrl⟩,_⟩ := step.control.1
  exact ⟨⟨⟨checked,ctrl⟩,fr.mono (fun _ hp => .inl hp),safe⟩,step.control.2⟩

theorem normal :
    Resume.Normal e sig (Tick w e sig) (Resume.Eligible sig) (Cursor w e b Q)
      (fun n m => n = m+1) (fun n => n = 0) := by
  rintro n k a ⟨h,back,seg,keep,data,cache,mx,x,proof,mt⟩ more blocked
  cases proof with
  | done => exact (more rfl).elim
  | @issue n x _ pc op mark hpc guard safe cont =>
    have raised := h.raise (sig k)
    have clear : ¬ Resume.Pending (raiseSignal (sig k) a) :=
      fun p => blocked ⟨p,raised.free,raised.run.movss⟩
    have pcA : a.cpu.RIP = pc := mt.pc.trans hpc
    have site := SlotModel.Trap.Site.ofSlot mark.site.original.site
    obtain ⟨guard',eq⟩ := site.stable mt guard
    obtain ⟨c,o,edge,ret,post,bc,res,carry⟩ :=
      SlotModel.Trap.ordinary (op := op) h back clear (pcA.symm ▸ site) guard'
    have same : c.cpu.MXCSR = a.cpu.MXCSR := ret.mxcsrOf mark.site.original.stable
    obtain ⟨t,issue,svc⟩ := ret.bus
    rw [eq] at issue res
    have stable := fun p (hp : Return.kept p) => Inputs.stable h.world (input p hp)
    have ctrl : RunControl a := ⟨fun _ => pcA.symm ▸ site.bytes.1,h.masked⟩
    have log : LoaderBoundary.Avoids Return.kept (storesAt e (raiseSignal (sig k) a)) := by
      rw [issue.log]
      exact safe _
    exact ⟨n,c,o,rfl,edge,
      ⟨⟨⟨⟨⟨.inr ⟨op,ret⟩,issue.guarded svc stable (safe _)⟩,ctrl⟩,same⟩,
        fun hit => mark.site.skip (pcA.symm.trans hit)⟩,
        fun hit => mark.rx (pcA.symm.trans hit),.inr log⟩,
      ⟨post,bc,ret.segments seg,keep.trans ret.kept,data.trans ret.data,cache.trans ret.caches,
        same.trans mx,_,cont _,(mt.apply _).trans res⟩,carry⟩

theorem pauses (handler : SlotModel.Trap.Handler w e sig) :
    Resume.Pauses e sig (Tick w e sig) (Resume.Eligible sig) (Cursor w e b Q)
      (fun n => n = 0) := by
  rintro n k a ⟨h,back,seg,keep,data,cache,mx,x,proof,mt⟩ more go
  obtain ⟨ip,skip,rx⟩ := ScanLog.atCursor proof mt.ordinary more
  have ctrl : RunControl a := ⟨fun _ => ip,h.masked⟩
  obtain ⟨_,d,c,o,r,p⟩ := handler h seg ip go
  have enter := SlotModel.Trap.Interruption.enter p
  have leave := SlotModel.Trap.Interruption.leave p
  have stable := fun q (hp : Return.kept q) => Inputs.stable h.world (input q hp)
  refine ⟨_,c,p.trip.detour ?_ ?_,
    ⟨p.ready,p.backing back,p.segments,keep.trans p.kept,data.trans p.data,cache.trans p.caches,
      (leave.mxcsr.trans enter.mxcsr).trans mx,x,proof,mt.trans p.matchesView⟩,p.consumes⟩
  · exact ⟨⟨⟨⟨enter.guarded stable,ctrl⟩,enter.mxcsr⟩,skip⟩,rx,.inl enter⟩
  refine ⟨⟨⟨⟨leave.guarded stable,SlotModel.FaultDispatch.Journal.mid p⟩,leave.mxcsr⟩,?_⟩,?_,.inl leave⟩
  · unfold Registry.PC.skip
    rw [p.trip.delivery.rip]
    decide
  rw [p.trip.delivery.rip]
  decide

theorem follow (he : EnvValid c6iMetalLayout e) (h : Ready w e a)
    (back : UserRun.TrapBacked a.cpu.external) (seg : SlotModel.Trap.Segments a)
    (proof : Return.Cert n x Q) (mt : SlotModel.Trap.Matches x (view a)) :
    Resume.PlanCost e sig (Tick w e sig) n k a (fun _ c =>
      Ready w e c ∧ UserRun.TrapBacked c.cpu.external ∧ SlotModel.Trap.Segments c ∧
      SlotModel.Kept a c ∧ DataKept a c ∧ SlotModel.Trap.Caches a c ∧
      ∃ y, Q y ∧ SlotModel.Trap.Matches y (view c)) := by
  have start : Cursor w e a Q n k a :=
    ⟨h,back,seg,.refl _,.refl _,.refl _,rfl,x,Return.filtered proof,mt⟩
  refine .segment (Inv := Cursor w e a Q) (G := Resume.Eligible sig)
    (Next := fun n m => n = m+1) (Done := fun n => n = 0) start normal
    (pauses (SlotModel.Trap.handler he)) id (fun step => step) (fun done => done) ?_
  rintro _ _ _ rfl ⟨hc,bc,sc,keep,data,cache,_,y,fin,my⟩
  cases fin with
  | done out => exact ⟨hc,bc,sc,keep,data,cache,y,out,my⟩

set_option maxHeartbeats 1600000 in
theorem failure {m : Nat} {z f : PlatformState} {i : Fin 16} {ret : Addr}
    (p : RestorePoint w e sig b m z i ret k f)
    (h : WaitingScan w e sig b m z none ret) (allowed : ret = 0x20749b ∨ ret = 0x2071d0)
    (run : stateWord z.cpu.external i = 1) (bad : InvalidReply i f) :
    Resume.PlanCost e sig (Tick w e sig) (badExitCost i f.cpu.external) k f
      (TrapFailure w e sig b z i ret k f) := by
  have load := p.reached.loaded
  have cert : Return.Cert (badExitCost i (view f).ram) (view f) (AtBadExit i ret (view f)) := by
    rcases allowed with rfl | rfl
    · exact Return.badFault (x := view f) (i := i) (load.selection p.word bad.1.mode) (restoreCurrent load.atRestore) bad.2
    exact Return.badSelection (x := view f) (i := i) (load.fastSelection p.word bad.1.mode) (restoreCurrent load.atRestore) bad.2
  apply (follow (k := k) (sig := sig) h.boot.2.1 load.ctx.ready load.ctx.back
    load.ctx.segments cert (.refl _)).history.weaken
  rintro l g ⟨path,lo,ready,back,_,keep,data,cache,y,out,mt⟩
  have frame : Frame BootPT.area f.cpu.external g.cpu.external := out.tables.trans (mt.ordinary.mem.mono fun _ hp => Direct.Inputs.tables hp)
  have ctx := load.ctx.transfer ready back keep data (cache.cs load.ctx.cs) (cache.stack load.ctx.ss) frame
  exact RunGuardCold.RestorePoint.failure p h run (path.map fun _ _ _ _ _ s => rich s)
    lo ctx (keep.root.trans load.root) keep data ⟨y,out,mt⟩

end Kernel.Proofs.Direct.ProcessOutside.ScheduleProof.Reject
