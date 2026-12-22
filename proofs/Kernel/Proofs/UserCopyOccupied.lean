import Kernel.Proofs.RunGuardPhysicalOccupiedPlan
import Kernel.Proofs.UserCopyOtherReplay
import Kernel.Proofs.UserCopyOtherSites
import Kernel.Proofs.UserCopyScanMark

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.CopyGuard.Occupied
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.LoaderBoundary (Avoids)
open Kernel.Proofs.Direct.RunGuardCold
open Kernel.Proofs.Direct.SlotModel
open Kernel.Proofs.Direct.SlotModel.FaultDispatch
open Kernel.Proofs.Direct.SlotModel.FaultDispatch.OrphanScan
open Kernel.Proofs.Direct.SlotModel.FaultDispatch.OrphanScan.Occupied
  (Supported Allowed KernelTick TrapTick)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
set_option pp.structureInstances false

inductive Code : Nat → View → (View → Prop) → Prop
  | done {x : View} {Q : View → Prop} : Q x → Code 0 x Q
  | step {n : Nat} {x : View} {Q : View → Prop} {pc : Addr} {op : Form} :
      OtherSite pc op → x.pc = pc → op.guard x →
      (∀ q, Supported x.ram (op.eval x q).write) →
      (∀ q, Code n ((op.eval x q).apply x) Q) → Code (n+1) x Q

omit [Kernel.Proofs.NetworkConfig] in
theorem Code.issue {n : Nat} {x : View} {Q : View → Prop} {pc : Addr} {op : Form}
    (site : OtherSite pc op) (ip : x.pc = pc) (guard : op.guard x)
    (safe : ∀ q, OrphanScan.Occupied.Allowed (op.eval x q).write)
    (next : ∀ q, Code n ((op.eval x q).apply x) Q) : Code (n+1) x Q :=
  .step site ip guard (fun q => .inl (safe q)) next

omit [Kernel.Proofs.NetworkConfig] in
theorem Code.bind {n k : Nat} {x : View} {Q R : View → Prop}
    (h : Code n x Q) (next : ∀ y, Q y → Code k y R) : Code (n+k) x R := by
  induction h with
  | done p => rw [Nat.zero_add]; exact next _ p
  | step site ip g safe _ ih =>
    rw [Nat.succ_add]
    exact .step site ip g safe fun q => ih q next

copy_other_replay Kernel.Proofs.CopyOccupied [
  Kernel.Proofs.Direct.SlotModel.FaultDispatch.OrphanScan.Occupied.Code => Kernel.Proofs.Direct.CopyGuard.Occupied.Code,
  Kernel.Proofs.Direct.SlotModel.FaultDispatch.OrphanScan.Occupied.Code.step => Kernel.Proofs.Direct.CopyGuard.Occupied.Code.step,
  Kernel.Proofs.Direct.SlotModel.FaultDispatch.OrphanScan.Occupied.Code.done => Kernel.Proofs.Direct.CopyGuard.Occupied.Code.done,
  Kernel.Proofs.Direct.SlotModel.FaultDispatch.OrphanScan.Occupied.Code.issue => Kernel.Proofs.Direct.CopyGuard.Occupied.Code.issue,
  Kernel.Proofs.Direct.SlotModel.FaultDispatch.OrphanScan.Occupied.Code.bind => Kernel.Proofs.Direct.CopyGuard.Occupied.Code.bind
] in Kernel.Proofs.Direct.SlotModel.FaultDispatch.OrphanScan.Occupied.orphanScan

omit [Kernel.Proofs.NetworkConfig] in
theorem orphanScan {x : View} {i : Fin 16} {code : BitVec 32}
    (pc : x.pc = 0x200ff7) (bx : x.regs[3] = Direct.ProcessRun.entryAddr i)
    (st : x.regs[14] = code.setWidth 64)
    (live : SlotModel.ProcessRun.Orphan.state x.ram i ≠ 0)
    (active : SlotModel.ProcessRun.Orphan.state x.ram i ≠ 3) :
    Code (2 + (SlotModel.ProcessRun.Orphan.scanCost i 16 x.ram + 5)) x (fun y =>
      y.pc = 0x201077 ∧ KeepsRegs [0,1,2] x.regs y.regs ∧
      y.ram = SlotModel.ProcessRun.Orphan.result x.ram i code) :=
  Kernel.Proofs.CopyOccupied.Kernel.Proofs.Direct.SlotModel.FaultDispatch.OrphanScan.Occupied.orphanScan pc bx st live active

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k n : Nat}
  {a b : PlatformState} {Q : View → Prop} {x : View}

omit [Kernel.Proofs.NetworkConfig] in
theorem Code.atCursor (proof : Code n x Q) (mt : Direct.Matches x (view b))
    (more : n ≠ 0) : inText b.cpu.RIP ∧ Registry.PC.skip b ∧ NoEntry b.cpu.RIP := by
  cases proof with
  | done => exact (more rfl).elim
  | @step _ _ _ pc _ mark hpc _ _ _ =>
    have eq : b.cpu.RIP = pc := mt.pc.trans hpc
    unfold Registry.PC.skip
    rw [eq]
    exact ⟨mark.1.original.site.bytes.1,mark.1.skip,mark.2.noEntry⟩

def KernelCursor (w : InitialWorld) (e : PlatformEnv) (a : PlatformState)
    (Q : View → Prop) : Resume.Assertion Nat :=
  fun n _ b => Ready w e b ∧ KernelState b ∧ SlotModel.Kept a b ∧ DataKept a b ∧
    b.cpu.MXCSR = a.cpu.MXCSR ∧ ∃ x, Code n x Q ∧ Direct.Matches x (view b)

theorem kernelNormal :
    Resume.Normal e sig (WithNoEntry (KernelTick w e sig)) (Resume.Eligible sig) (KernelCursor w e a Q)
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
    exact ⟨n,c,o,rfl,edge,⟨⟨⟨.inr ⟨op,ret⟩,⟨fun _ => ret.site.bytes.1,h.masked⟩,
      fun hit => mark.1.skip (atSite.symm.trans hit),fun hit => mark.2.1 (atSite.symm.trans hit),
      same,fr,.inr log⟩,.issue h.world mt.mem (safe _) issue.log issue.ram svc⟩,atSite.symm ▸ mark.2.noEntry⟩,
      ⟨post,ret.kernel seg,keep.trans ret.kept,data.trans ret.data,same.trans mx,
        _,cont _,(mt.apply _).trans res⟩,carry⟩

def TrapCursor (w : InitialWorld) (e : PlatformEnv) (a : PlatformState)
    (Q : View → Prop) : Resume.Assertion Nat :=
  fun n _ b => Ready w e b ∧ UserRun.TrapBacked b.cpu.external ∧ Trap.Segments b ∧
    SlotModel.Kept a b ∧ DataKept a b ∧ Trap.Caches a b ∧ b.cpu.MXCSR = a.cpu.MXCSR ∧
    ∃ x, Code n x Q ∧ Trap.Matches x (view b)

theorem trapNormal :
    Resume.Normal e sig (WithNoEntry (TrapTick w e sig)) (Resume.Eligible sig) (TrapCursor w e a Q)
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
      ⟨⟨⟨⟨⟨⟨⟨.inr ⟨op,ret⟩,issue.guarded svc fixed (Physical.avoid (safe _).allowed)⟩,control⟩,same⟩,
        fun hit => mark.1.skip (atSite.symm.trans hit)⟩,
        fun hit => mark.2.1 (atSite.symm.trans hit),.inr log⟩,
        .issue h.world mt.ordinary.mem (safe _) issue.log issue.ram svc⟩,atSite.symm ▸ mark.2.noEntry⟩,
      ⟨post,after,ret.segments seg,keep.trans ret.kept,data.trans ret.data,cache.trans ret.caches,
        same.trans mx,_,cont _,(mt.apply _).trans res⟩,carry⟩

theorem kernelPauses (handler : KernelHandler w e sig) :
    Resume.Pauses e sig (WithNoEntry (KernelTick w e sig)) (Resume.Eligible sig) (KernelCursor w e a Q)
      (fun n => n = 0) := by
  rintro n k b ⟨h,seg,keep,data,mx,x,proof,mt⟩ more go
  obtain ⟨ip,skip,no⟩ := proof.atCursor mt more
  obtain ⟨d,c,o,r,p⟩ := handler h seg.segments ip go
  obtain ⟨save,res⟩ := SlotModel.Kept.resume h p.ready p.trip p.mx
  have enter := KernelInterruption.enter p
  have leave := KernelInterruption.leave p
  have stable : ∀ q, Direct.Inputs q → Resume.StableByte w q :=
    fun _ hp => Direct.Inputs.stable h.world hp
  have fixed := fun q (hp : Physical.Fixed q) => stable q hp.input
  refine ⟨_,c,p.trip.detour ?_ ?_,
    ⟨p.ready,p.kernel seg,keep.trans save,data.trans p.data,
      (leave.mxcsr.trans enter.mxcsr).trans mx,x,proof,mt.trans res⟩,p.consumes⟩
  · exact ⟨⟨⟨.inl enter,⟨fun _ => ip,h.masked⟩,skip,no.1,enter.mxcsr,enter.stable.mono fixed,.inl enter⟩,
      .inl ⟨enter,enter.stable.mono stable⟩⟩,no⟩
  · refine ⟨⟨⟨.inl leave,Registry.PC.Journal.entered p,?_,?_,leave.mxcsr,leave.stable.mono fixed,
      .inl leave⟩,.inl ⟨leave,leave.stable.mono stable⟩⟩,by rw [p.trip.delivery.rip]; unfold NoEntry; decide⟩
    · unfold Registry.PC.skip
      rw [p.trip.delivery.rip]
      decide
    · rw [p.trip.delivery.rip]
      decide

theorem followKernel (handler : KernelHandler w e sig) (h : Ready w e a) (seg : KernelState a)
    (proof : Code n x Q) (mt : Direct.Matches x (view a)) :
    Resume.PlanCost e sig (WithNoEntry (KernelTick w e sig)) n k a (fun _ c =>
      Ready w e c ∧ KernelState c ∧ SlotModel.Kept a c ∧ DataKept a c ∧
      c.cpu.MXCSR = a.cpu.MXCSR ∧ ∃ y, Q y ∧ Direct.Matches y (view c)) := by
  have start : KernelCursor w e a Q n k a := ⟨h,seg,.refl _,.refl _,rfl,x,proof,mt⟩
  refine .segment (Inv := KernelCursor w e a Q) (G := Resume.Eligible sig)
    (Next := fun n m => n = m+1) (Done := fun n => n = 0) start kernelNormal
    (kernelPauses handler) id (fun step => step) (fun done => done) ?_
  rintro _ _ _ rfl ⟨post,sc,keep,data,mx,y,fin,my⟩
  cases fin with
  | done result => exact ⟨post,sc,keep,data,mx,y,result,my⟩

theorem trapPauses (handler : Trap.Handler w e sig) :
    Resume.Pauses e sig (WithNoEntry (TrapTick w e sig)) (Resume.Eligible sig) (TrapCursor w e a Q)
      (fun n => n = 0) := by
  rintro n k b ⟨h,back,seg,keep,data,cache,mx,x,proof,mt⟩ more go
  obtain ⟨ip,skip,no⟩ := proof.atCursor mt.ordinary more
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
  · exact ⟨⟨⟨⟨⟨⟨enter.guarded fixed,before⟩,enter.mxcsr⟩,skip⟩,no.1,.inl enter⟩,
      .inl ⟨enter,enter.stable.mono stable⟩⟩,no⟩
  · refine ⟨⟨⟨⟨⟨⟨leave.guarded fixed,Journal.mid p⟩,leave.mxcsr⟩,?_⟩,?_,.inl leave⟩,
      .inl ⟨leave,leave.stable.mono stable⟩⟩,by rw [p.trip.delivery.rip]; unfold NoEntry; decide⟩
    · unfold Registry.PC.skip
      rw [p.trip.delivery.rip]
      decide
    · rw [p.trip.delivery.rip]
      decide

theorem followTrap (handler : Trap.Handler w e sig) (h : Ready w e a)
    (back : UserRun.TrapBacked a.cpu.external) (seg : Trap.Segments a)
    (proof : Code n x Q) (mt : Trap.Matches x (view a)) :
    Resume.PlanCost e sig (WithNoEntry (TrapTick w e sig)) n k a (fun _ c =>
      Ready w e c ∧ UserRun.TrapBacked c.cpu.external ∧ Trap.Segments c ∧ SlotModel.Kept a c ∧
        DataKept a c ∧ Trap.Caches a c ∧ c.cpu.MXCSR = a.cpu.MXCSR ∧
        ∃ y, Q y ∧ Trap.Matches y (view c)) := by
  have start : TrapCursor w e a Q n k a := ⟨h,back,seg,.refl _,.refl _,.refl _,rfl,x,proof,mt⟩
  refine .segment (Inv := TrapCursor w e a Q) (G := Resume.Eligible sig)
    (Next := fun n m => n = m+1) (Done := fun n => n = 0) start trapNormal
    (trapPauses handler) id (fun step => step) (fun done => done) ?_
  rintro _ _ _ rfl ⟨post,bc,sc,keep,data,cache,mx,y,fin,my⟩
  cases fin with
  | done out => exact ⟨post,bc,sc,keep,data,cache,mx,y,out,my⟩

end Kernel.Proofs.Direct.CopyGuard.Occupied
