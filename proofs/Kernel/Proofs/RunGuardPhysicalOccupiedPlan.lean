import Kernel.Proofs.RunGuardPhysicalOccupied
import Kernel.Proofs.RunGuardPhysicalVisit

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.FaultDispatch.OrphanScan.Occupied
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.LoaderBoundary (Avoids)
open Kernel.Proofs.Direct.RunGuardCold
open Kernel.Proofs.Direct.ProcessRun (fieldAddr)
open Kernel.Proofs.Direct.SlotModel.ProcessRun.Orphan (state identity_state write_identity
  free_state detach_identity)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 460000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k n : Nat}
  {a b c : PlatformState} {o : StepObs} {Q : View → Prop} {x : View} {irq : Prop}
  {m r : Ram} {d : Write}

omit [Kernel.Proofs.NetworkConfig] in
theorem framedState (fr : Frame Direct.Inputs m r) (i : Fin 16) : state r i = state m i :=
  fr.load (ProcessRun.proc_input i (off := 688) (n := 4) (by decide))

omit [Kernel.Proofs.NetworkConfig] in
theorem Supported.transfer (ok : Supported m d) (fr : Frame Direct.Inputs m r) :
    Supported r d := by
  rcases ok with plain | ⟨i,rfl,live⟩
  · exact .inl plain
  exact .inr ⟨i,rfl,fun zero => live ((framedState fr i).symm.trans zero)⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem Supported.free (ok : Supported m d) (i : Fin 16) (zero : state m i = 0) :
    state (d.ram m) i = 0 := by
  rcases ok with plain | ⟨v,rfl,live⟩
  · cases plain with
    | quiet => exact zero
    | detach v => exact (identity_state (detach_identity m i v)).trans zero
    | status v code =>
      exact (identity_state (write_identity (off := 720) m i v code (by decide)
        (.inr (by decide)))).trans zero
    | release v =>
      by_cases eq : v = i
      · subst v
        exact (identity_state (detach_identity (memStore m (fieldAddr i 688) 0#64) i i)).symm.trans
          (free_state m i)
      exact (identity_state (write_identity (off := 688) m i v 0#64 (by decide) (.inl eq))).trans zero
  have ne : v ≠ i := by rintro rfl; exact live zero
  exact (identity_state (write_identity (off := 688) m i v 3#32 (by decide) (.inl ne))).trans zero

def Action (e : PlatformEnv) (sig : SignalSchedule) (k : Nat)
    (a c : PlatformState) (irq : Prop) : Prop :=
  (irq ∧ Frame Direct.Inputs a.cpu.external c.cpu.external) ∨
    ∃ d : Write, Supported a.cpu.external d ∧ storesAt e (raiseSignal (sig k) a) = d.journal ∧
      Frame Direct.Inputs (d.ram a.cpu.external) c.cpu.external

omit [Kernel.Proofs.NetworkConfig] in
theorem Action.issue {t : BusCpu} (hw : valid w) (mt : Frame Direct.Inputs m a.cpu.external)
    (ok : Supported m d) (log : storesAt e (raiseSignal (sig k) a) = d.journal)
    (ram : t.external.ram = d.ram (raiseSignal (sig k) a).cpu.external)
    (svc : Nmi.LiveServiced w e (raiseSignal (sig k) a) t c o) :
    Action e sig k a c irq := by
  rw [(raised_fields (sig k) a).2.2.2.2.1] at ram
  have fr := svc.frame
  rw [ram] at fr
  exact .inr ⟨d,ok.transfer mt,log,fr.mono fun _ hp => (Direct.Inputs.stable hw hp).2⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem Action.physical (s : Action e sig k a c irq) : Physical.Action e sig k a c irq := by
  rcases s with pause | ⟨d,ok,log,fr⟩
  · exact .inl pause
  exact .inr ⟨d,ok.allowed,log,fr⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem Action.zombieBefore (s : Action e sig k a c irq)
    (parents : ProcessParent.Safe e sig k a c) : ZombieBefore e sig k a c := by
  refine ⟨?_,parents⟩
  intro i _ hit zero
  have old : state a.cpu.external i = 0 := zero
  have free : state c.cpu.external i = 0 := by
    rcases s with ⟨_,fr⟩ | ⟨d,ok,_,fr⟩
    · exact (framedState fr i).trans old
    exact (framedState fr i).trans (ok.free i old)
  have dead : state c.cpu.external i = 3 :=
    (framedState hit i).trans (read_back _ _ _ (by decide) (by decide))
  exact (by decide : (3#32) ≠ 0) (dead.symm.trans free)

structure KernelTick (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (k : Nat) (a c : PlatformState) (o : StepObs) : Prop where
  detail : ScanLog.KernelTick Physical.Fixed w e sig k a c o
  action : Action e sig k a c (KernelInterruption w e sig k a c o)

structure TrapTick (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (k : Nat) (a c : PlatformState) (o : StepObs) : Prop where
  detail : ScanLog.TrapTick Physical.Fixed w e sig k a c o
  action : Action e sig k a c (Trap.Interruption w e sig k a c o)

theorem KernelTick.physical (h : KernelTick w e sig k a c o) :
    Physical.KernelTick w e sig k a c o := ⟨h.detail,h.action.physical⟩

theorem TrapTick.physical (h : TrapTick w e sig k a c o) :
    Physical.TrapTick w e sig k a c o := ⟨h.detail,h.action.physical⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem Code.sites (h : Code n x Q) : Direct.LoaderBoundary.AvoidCert Physical.Fixed ScanLog.Mark n x Q :=
  h.physical.sites

def KernelCursor (w : InitialWorld) (e : PlatformEnv) (a : PlatformState)
    (Q : View → Prop) : Resume.Assertion Nat :=
  fun n _ b => Ready w e b ∧ KernelState b ∧ Kept a b ∧ DataKept a b ∧
    b.cpu.MXCSR = a.cpu.MXCSR ∧ ∃ x, Code n x Q ∧ Direct.Matches x (view b)

theorem kernelNormal :
    Resume.Normal e sig (KernelTick w e sig) (Resume.Eligible sig) (KernelCursor w e a Q)
      (fun n m => n = m+1) (fun n => n = 0) := by
  rintro n k b ⟨h,seg,keep,data,mx,x,proof,mt⟩ more blocked
  cases proof with
  | done => exact (more rfl).elim
  | @step n x _ pc op mark hpc guard safe cont =>
    have raised := h.raise (sig k)
    have clear : ¬ Resume.Pending (raiseSignal (sig k) b) :=
      fun p => blocked ⟨p,raised.free,raised.run.movss⟩
    have atSite : b.cpu.RIP = pc := mt.pc.trans hpc
    obtain ⟨guard',eq⟩ := mark.1.original.site.stable mt guard
    obtain ⟨c,o,edge,tracked,post,res,carry,t,issue,svc⟩ :=
      SlotModel.ordinary (op := op) h clear (atSite.symm ▸ mark.1.original.site) guard'
    have ret : Retirement w e sig k b c o op :=
      ⟨h,seg.segments,clear,atSite.symm ▸ mark.1.original.site,guard',tracked,t,issue,svc⟩
    have same := ret.mxcsrOf mark.1.original.stable
    rw [eq] at issue res
    have log : Avoids Physical.Fixed (storesAt e (raiseSignal (sig k) b)) := by
      rw [issue.log]
      exact Physical.avoid (safe _).allowed
    have fr := SysTransition.issueFrame (P := Physical.Fixed) issue h.world svc
      (fun _ hp => hp.input) (Physical.avoid (safe _).allowed).2
    exact ⟨n,c,o,rfl,edge,⟨⟨.inr ⟨op,ret⟩,⟨fun _ => ret.site.bytes.1,h.masked⟩,
      fun hit => mark.1.skip (atSite.symm.trans hit),fun hit => mark.2 (atSite.symm.trans hit),
      same,fr,.inr log⟩,.issue h.world mt.mem (safe _) issue.log issue.ram svc⟩,
      ⟨post,ret.kernel seg,keep.trans ret.kept,data.trans ret.data,same.trans mx,
        _,cont _,(mt.apply _).trans res⟩,carry⟩

def TrapCursor (w : InitialWorld) (e : PlatformEnv) (a : PlatformState)
    (Q : View → Prop) : Resume.Assertion Nat :=
  fun n _ b => Ready w e b ∧ UserRun.TrapBacked b.cpu.external ∧ Trap.Segments b ∧
    Kept a b ∧ DataKept a b ∧ Trap.Caches a b ∧ b.cpu.MXCSR = a.cpu.MXCSR ∧
    ∃ x, Code n x Q ∧ Trap.Matches x (view b)

theorem trapNormal :
    Resume.Normal e sig (TrapTick w e sig) (Resume.Eligible sig) (TrapCursor w e a Q)
      (fun n m => n = m+1) (fun n => n = 0) := by
  rintro n k b ⟨h,back,seg,keep,data,cache,mx,x,proof,mt⟩ more blocked
  cases proof with
  | done => exact (more rfl).elim
  | @step n x _ pc op mark hpc guard safe cont =>
    have raised := h.raise (sig k)
    have clear : ¬ Resume.Pending (raiseSignal (sig k) b) :=
      fun p => blocked ⟨p,raised.free,raised.run.movss⟩
    have atSite : b.cpu.RIP = pc := mt.pc.trans hpc
    have site : Trap.Site pc op := .ofSlot mark.1.original.site
    obtain ⟨guard',eq⟩ := site.stable mt guard
    obtain ⟨c,o,edge,ret,post,after,res,carry⟩ :=
      Trap.ordinary (op := op) h back clear (atSite.symm ▸ site) guard'
    have same : c.cpu.MXCSR = b.cpu.MXCSR := ret.mxcsrOf mark.1.original.stable
    obtain ⟨t,issue,svc⟩ := ret.bus
    rw [eq] at issue res
    have control : RunControl b := ⟨fun _ => atSite.symm ▸ site.bytes.1,h.masked⟩
    have log : Avoids Physical.Fixed (storesAt e (raiseSignal (sig k) b)) := by
      rw [issue.log]
      exact Physical.avoid (safe _).allowed
    have fixed : ∀ q, Physical.Fixed q → Resume.StableByte w q :=
      fun _ hp => Direct.Inputs.stable h.world hp.input
    exact ⟨n,c,o,rfl,edge,
      ⟨⟨⟨⟨⟨⟨.inr ⟨op,ret⟩,issue.guarded svc fixed (Physical.avoid (safe _).allowed)⟩,control⟩,same⟩,
        fun hit => mark.1.skip (atSite.symm.trans hit)⟩,
        fun hit => mark.2 (atSite.symm.trans hit),.inr log⟩,
        .issue h.world mt.ordinary.mem (safe _) issue.log issue.ram svc⟩,
      ⟨post,after,ret.segments seg,keep.trans ret.kept,data.trans ret.data,cache.trans ret.caches,
        same.trans mx,_,cont _,(mt.apply _).trans res⟩,carry⟩

theorem kernelPauses (handler : KernelHandler w e sig) :
    Resume.Pauses e sig (KernelTick w e sig) (Resume.Eligible sig) (KernelCursor w e a Q)
      (fun n => n = 0) := by
  rintro n k b ⟨h,seg,keep,data,mx,x,proof,mt⟩ more go
  obtain ⟨ip,skip,rx⟩ := ScanLog.atCursor proof.sites mt more
  obtain ⟨d,c,o,r,p⟩ := handler h seg.segments ip go
  obtain ⟨save,res⟩ := Kept.resume h p.ready p.trip p.mx
  have enter := KernelInterruption.enter p
  have leave := KernelInterruption.leave p
  have stable : ∀ q, Direct.Inputs q → Resume.StableByte w q :=
    fun _ hp => Direct.Inputs.stable h.world hp
  have fixed := fun q (hp : Physical.Fixed q) => stable q hp.input
  refine ⟨_,c,p.trip.detour ?_ ?_,
    ⟨p.ready,p.kernel seg,keep.trans save,data.trans p.data,
      (leave.mxcsr.trans enter.mxcsr).trans mx,x,proof,mt.trans res⟩,p.consumes⟩
  · exact ⟨⟨.inl enter,⟨fun _ => ip,h.masked⟩,skip,rx,enter.mxcsr,enter.stable.mono fixed,.inl enter⟩,
      .inl ⟨enter,enter.stable.mono stable⟩⟩
  · refine ⟨⟨.inl leave,Registry.PC.Journal.entered p,?_,?_,leave.mxcsr,leave.stable.mono fixed,
      .inl leave⟩,.inl ⟨leave,leave.stable.mono stable⟩⟩
    · unfold Registry.PC.skip
      rw [p.trip.delivery.rip]
      decide
    · rw [p.trip.delivery.rip]
      decide

theorem followKernel (handler : KernelHandler w e sig) (h : Ready w e a) (seg : KernelState a)
    (proof : Code n x Q) (mt : Direct.Matches x (view a)) :
    Resume.PlanCost e sig (KernelTick w e sig) n k a (fun _ c =>
      Ready w e c ∧ KernelState c ∧ Kept a c ∧ DataKept a c ∧
      c.cpu.MXCSR = a.cpu.MXCSR ∧ ∃ y, Q y ∧ Direct.Matches y (view c)) := by
  have start : KernelCursor w e a Q n k a := ⟨h,seg,.refl _,.refl _,rfl,x,proof,mt⟩
  refine .segment (Inv := KernelCursor w e a Q) (G := Resume.Eligible sig)
    (Next := fun n m => n = m+1) (Done := fun n => n = 0) start kernelNormal
    (kernelPauses handler) id (fun step => step) (fun done => done) ?_
  rintro _ _ _ rfl ⟨post,sc,keep,data,mx,y,fin,my⟩
  cases fin with
  | done result => exact ⟨post,sc,keep,data,mx,y,result,my⟩

theorem trapPauses (handler : Trap.Handler w e sig) :
    Resume.Pauses e sig (TrapTick w e sig) (Resume.Eligible sig) (TrapCursor w e a Q)
      (fun n => n = 0) := by
  rintro n k b ⟨h,back,seg,keep,data,cache,mx,x,proof,mt⟩ more go
  obtain ⟨ip,skip,rx⟩ := ScanLog.atCursor proof.sites mt.ordinary more
  have before : RunControl b := ⟨fun _ => ip,h.masked⟩
  obtain ⟨_,d,c,o,r,p⟩ := handler h seg ip go
  have enter := Trap.Interruption.enter p
  have leave := Trap.Interruption.leave p
  have stable : ∀ q, Direct.Inputs q → Resume.StableByte w q :=
    fun _ hp => Direct.Inputs.stable h.world hp
  have fixed := fun q (hp : Physical.Fixed q) => stable q hp.input
  refine ⟨_,c,p.trip.detour ?_ ?_,
    ⟨p.ready,p.backing back,p.segments,keep.trans p.kept,data.trans p.data,cache.trans p.caches,
      (leave.mxcsr.trans enter.mxcsr).trans mx,x,proof,mt.trans p.matchesView⟩,p.consumes⟩
  · exact ⟨⟨⟨⟨⟨enter.guarded fixed,before⟩,enter.mxcsr⟩,skip⟩,rx,.inl enter⟩,
      .inl ⟨enter,enter.stable.mono stable⟩⟩
  · refine ⟨⟨⟨⟨⟨leave.guarded fixed,Journal.mid p⟩,leave.mxcsr⟩,?_⟩,?_,.inl leave⟩,
      .inl ⟨leave,leave.stable.mono stable⟩⟩
    · unfold Registry.PC.skip
      rw [p.trip.delivery.rip]
      decide
    · rw [p.trip.delivery.rip]
      decide

theorem followTrap (handler : Trap.Handler w e sig) (h : Ready w e a)
    (back : UserRun.TrapBacked a.cpu.external) (seg : Trap.Segments a)
    (proof : Code n x Q) (mt : Trap.Matches x (view a)) :
    Resume.PlanCost e sig (TrapTick w e sig) n k a (fun _ c =>
      Ready w e c ∧ UserRun.TrapBacked c.cpu.external ∧ Trap.Segments c ∧ Kept a c ∧
        DataKept a c ∧ Trap.Caches a c ∧ c.cpu.MXCSR = a.cpu.MXCSR ∧
        ∃ y, Q y ∧ Trap.Matches y (view c)) := by
  have start : TrapCursor w e a Q n k a := ⟨h,back,seg,.refl _,.refl _,.refl _,rfl,x,proof,mt⟩
  refine .segment (Inv := TrapCursor w e a Q) (G := Resume.Eligible sig)
    (Next := fun n m => n = m+1) (Done := fun n => n = 0) start trapNormal
    (trapPauses handler) id (fun step => step) (fun done => done) ?_
  rintro _ _ _ rfl ⟨post,bc,sc,keep,data,cache,mx,y,fin,my⟩
  cases fin with
  | done out => exact ⟨post,bc,sc,keep,data,cache,mx,y,out,my⟩

end Kernel.Proofs.Direct.SlotModel.FaultDispatch.OrphanScan.Occupied
