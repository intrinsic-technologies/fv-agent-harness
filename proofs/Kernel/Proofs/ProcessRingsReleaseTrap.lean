import Kernel.Proofs.ProcessRingsReleasePlan
import Kernel.Proofs.ProcessRingsReleaseTick

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold.ScanLog
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open Direct.LoaderBoundary (Avoids)
open SlotModel (Ready DataKept)
open SlotModel.Trap (Segments)
open SlotModel.SysTransition (RowsAt ReleaseRows head_logged)
open Direct.ProcessRings.Release (Code OtherCode Protected rowInput usedAtView)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k n : Nat}
  {a b c : PlatformState} {o : StepObs} {P : Addr → Prop} {Q : View → Prop} {x : View}
  {A : Addr → Prop}

theorem trapPauseRows (irq : SlotModel.Trap.Interruption w e sig k a c o) :
    ReleaseRows e sig k a c := by
  have hw : valid w := by
    cases irq with
    | enter p => exact p.before.world
    | leave p => exact p.before.world
  rintro b rfl rfl
  apply RowsAt.ofUsedRows
  intro p _
  refine ⟨irq.stable.mono fun q row => Inputs.stable hw (rowInput q ⟨p,row⟩),?_⟩
  rintro ⟨_,pc,_,next⟩
  exact ProcessPipeCall.pauseNotStore irq (.inl ⟨pc,next⟩)

theorem trapIssueRows {op : Form} (ret : SlotModel.Trap.Retirement w e sig k a c o op)
    (mt : Direct.Matches x (view a))
    (frame : Frame (Protected P x.ram) a.cpu.external c.cpu.external)
    (log : Avoids (Protected P x.ram) (storesAt e (raiseSignal (sig k) a))) :
    ReleaseRows e sig k a c := by
  rintro b rfl rfl
  apply RowsAt.ofUsedRows
  intro p used
  have sub : ∀ q, BootRow p q → Protected P x.ram q :=
    fun _ row => .inr ⟨p,usedAtView mt used,row⟩
  refine ⟨frame.mono sub,?_⟩
  rintro ⟨_,pc,ptr,_⟩
  obtain ⟨q,v,mem,row⟩ := head_logged (p := p) ret.before ret.clear pc ptr
  exact log.2 q v mem (sub q row)

def ReleaseSite (A : Addr → Prop) (pc : Addr) (op : Form) : Prop :=
  Registry.PC.Site Registry.PC.Mx.Fixed pc op ∧ A pc

def ReleaseCursor (A P : Addr → Prop) (w : InitialWorld) (e : PlatformEnv) (a : PlatformState)
    (Q : View → Prop) : Resume.Assertion Nat :=
  fun n _ b => Ready w e b ∧ UserRun.TrapBacked b.cpu.external ∧ Segments b ∧
    SlotModel.Kept a b ∧ DataKept a b ∧ SlotModel.Trap.Caches a b ∧ b.cpu.MXCSR = a.cpu.MXCSR ∧
    ∃ x, Code P (ReleaseSite A) n x Q ∧ Direct.Matches x (view b)

def ReleaseStep (A P : Addr → Prop) (w : InitialWorld) (e : PlatformEnv)
    (sig : SignalSchedule) : Check :=
  fun k a c o => LiveTrapTick P w e sig k a c o ∧ A a.cpu.RIP

theorem releaseNormal (stable : ∀ p, P p → Resume.StableByte w p)
    (rx : ∀ pc, A pc → pc ≠ FsRun.lm.rxCopyEntryPc) :
    Resume.Normal e sig (ReleaseStep A P w e sig) (Resume.Eligible sig) (ReleaseCursor A P w e a Q)
      (fun n m => n = m+1) (fun n => n = 0) := by
  rintro n k b ⟨h,back,seg,keep,data,cache,mx,x,proof,mt⟩ more blocked
  cases proof with
  | done => exact (more rfl).elim
  | @issue n x _ pc op mark hpc guard safe cont =>
    have raised := h.raise (sig k)
    have clear : ¬ Resume.Pending (raiseSignal (sig k) b) :=
      fun p => blocked ⟨p,raised.free,raised.run.movss⟩
    have atSite : b.cpu.RIP = pc := mt.pc.trans hpc
    obtain ⟨guard',eq⟩ := mark.1.original.site.stable mt guard
    obtain ⟨c,o,edge,ret,post,after,res,carry⟩ :=
      SlotModel.Trap.ordinary (op := op) h back clear
        (atSite.symm ▸ SlotModel.Trap.Site.ofSlot mark.1.original.site) guard'
    have same : c.cpu.MXCSR = b.cpu.MXCSR := ret.mxcsrOf mark.1.original.stable
    obtain ⟨t,issue,svc⟩ := ret.bus
    rw [eq] at issue res
    have control : RunControl b := ⟨fun _ => atSite.symm ▸ mark.1.original.site.bytes.1,h.masked⟩
    have log : Avoids (Protected P x.ram) (storesAt e (raiseSignal (sig k) b)) := by
      rw [issue.log]
      exact safe _
    have fixed : ∀ q, Protected P x.ram q → Resume.StableByte w q := by
      rintro q (hq | ⟨p,_,row⟩)
      · exact stable q hq
      · exact Inputs.stable h.world (rowInput q ⟨p,row⟩)
    obtain ⟨before,frame⟩ := issue.guarded svc fixed (safe _)
    have away : A b.cpu.RIP := atSite.symm ▸ mark.2
    have tick : TrapTick P w e sig k b c o :=
      ⟨⟨⟨⟨⟨.inr ⟨op,ret⟩,before,frame.mono fun _ hp => .inl hp⟩,control⟩,same⟩,
        fun hit => mark.1.skip (atSite.symm.trans hit)⟩,rx _ away,
        .inr (log.mono fun _ hp => .inl hp)⟩
    exact ⟨n,c,o,rfl,edge,⟨⟨tick,trapIssueRows ret mt frame log,
        fun p used => frame.mono fun _ row => .inr ⟨p,usedAtView mt used,row⟩⟩,away⟩,
      ⟨post,after,ret.segments seg,keep.trans ret.kept,data.trans ret.data,cache.trans ret.caches,
        same.trans mx,_,cont _,(mt.apply _).trans res.ordinary⟩,carry⟩

theorem releasePauses (handler : SlotModel.Trap.Handler w e sig)
    (stable : ∀ p, P p → Resume.StableByte w p)
    (rx : ∀ pc, A pc → pc ≠ FsRun.lm.rxCopyEntryPc) (mid : A KernelLinkMap.pinned.nmiIretqPc) :
    Resume.Pauses e sig (ReleaseStep A P w e sig) (Resume.Eligible sig) (ReleaseCursor A P w e a Q)
      (fun n => n = 0) := by
  rintro n k b ⟨h,back,seg,keep,data,cache,mx,x,proof,mt⟩ more go
  have both : inText b.cpu.RIP ∧ Registry.PC.skip b ∧ A b.cpu.RIP := by
    cases proof with
    | done => exact (more rfl).elim
    | @issue _ _ _ pc _ mark hpc _ _ _ =>
      have eq : b.cpu.RIP = pc := mt.pc.trans hpc
      rw [eq]
      exact ⟨mark.1.original.site.bytes.1,fun hit => mark.1.skip (eq.symm.trans hit),mark.2⟩
  obtain ⟨ip,skip,away⟩ := both
  have before : RunControl b := ⟨fun _ => ip,h.masked⟩
  obtain ⟨_,d,c,o,r,p⟩ := handler h seg ip go
  have enter := SlotModel.Trap.Interruption.enter p
  have leave := SlotModel.Trap.Interruption.leave p
  have ret : A d.cpu.RIP := p.trip.delivery.rip.symm ▸ mid
  refine ⟨_,c,p.trip.detour ?_ ?_,
    ⟨p.ready,p.backing back,p.segments,keep.trans p.kept,data.trans p.data,cache.trans p.caches,
      (leave.mxcsr.trans enter.mxcsr).trans mx,x,proof,mt.trans p.matchesView.ordinary⟩,p.consumes⟩
  · exact ⟨⟨⟨⟨⟨⟨enter.guarded stable,before⟩,enter.mxcsr⟩,skip⟩,rx _ away,.inl enter⟩,
      trapPauseRows enter,
      fun v _ => enter.stable.mono fun q row => Inputs.stable h.world (rowInput q ⟨v,row⟩)⟩,away⟩
  · refine ⟨⟨⟨⟨⟨⟨leave.guarded stable,SlotModel.FaultDispatch.Journal.mid p⟩,leave.mxcsr⟩,?_⟩,
        rx _ ret,.inl leave⟩,trapPauseRows leave,
        fun v _ => leave.stable.mono fun q row => Inputs.stable h.world (rowInput q ⟨v,row⟩)⟩,ret⟩
    unfold Registry.PC.skip
    rw [p.trip.delivery.rip]
    decide

theorem followReleaseWith (handler : SlotModel.Trap.Handler w e sig) (h : Ready w e a)
    (back : UserRun.TrapBacked a.cpu.external) (seg : Segments a)
    (stable : ∀ p, P p → Resume.StableByte w p)
    (rx : ∀ pc, A pc → pc ≠ FsRun.lm.rxCopyEntryPc) (mid : A KernelLinkMap.pinned.nmiIretqPc)
    (proof : Code P (ReleaseSite A) n x Q) (mt : Direct.Matches x (view a)) :
    Resume.PlanCost e sig (ReleaseStep A P w e sig) n k a (fun _ c =>
      Ready w e c ∧ UserRun.TrapBacked c.cpu.external ∧ Segments c ∧ SlotModel.Kept a c ∧
        DataKept a c ∧ SlotModel.Trap.Caches a c ∧ c.cpu.MXCSR = a.cpu.MXCSR ∧
        ∃ y, Q y ∧ Direct.Matches y (view c)) := by
  have start : ReleaseCursor A P w e a Q n k a := ⟨h,back,seg,.refl _,.refl _,.refl _,rfl,x,proof,mt⟩
  refine .segment (Inv := ReleaseCursor A P w e a Q) (G := Resume.Eligible sig)
    (Next := fun n m => n = m+1) (Done := fun n => n = 0) start (releaseNormal stable rx)
    (releasePauses handler stable rx mid) id (fun step => step) (fun done => done) ?_
  rintro _ _ _ rfl ⟨post,bc,sc,keep,data,cache,mx,y,fin,my⟩
  cases fin with
  | done out => exact ⟨post,bc,sc,keep,data,cache,mx,y,out,my⟩

theorem followRelease (handler : SlotModel.Trap.Handler w e sig) (h : Ready w e a)
    (back : UserRun.TrapBacked a.cpu.external) (seg : Segments a)
    (stable : ∀ p, P p → Resume.StableByte w p)
    (proof : OtherCode P n x Q) (mt : Direct.Matches x (view a)) :
    Resume.PlanCost e sig (LiveTrapTick P w e sig) n k a (fun _ c =>
      Ready w e c ∧ UserRun.TrapBacked c.cpu.external ∧ Segments c ∧ SlotModel.Kept a c ∧
        DataKept a c ∧ SlotModel.Trap.Caches a c ∧ c.cpu.MXCSR = a.cpu.MXCSR ∧
        ∃ y, Q y ∧ Direct.Matches y (view c)) :=
  (followReleaseWith (A := fun pc => pc ≠ FsRun.lm.rxCopyEntryPc)
    handler h back seg stable (fun _ h => h) (by decide) proof mt).map fun _ _ _ _ _ hit => hit.1

end Kernel.Proofs.Direct.RunGuardCold.ScanLog
