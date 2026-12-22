import Kernel.Proofs.RunGuardPhysicalOrphan
import Kernel.Proofs.UserFaultRolesTrapScan
import Kernel.Proofs.AssemblyPidVisits

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.FaultDispatch.OrphanScan.Physical
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.LoaderBoundary (Avoids)
open Kernel.Proofs.Direct.RunGuardCold
open Kernel.Proofs.Direct.NetRun (PidRun)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k n : Nat}
  {a b c : PlatformState} {o : StepObs} {Q : View → Prop} {x : View} {irq : Prop}

def Action (e : PlatformEnv) (sig : SignalSchedule) (k : Nat)
    (a c : PlatformState) (irq : Prop) : Prop :=
  (irq ∧ Frame Direct.Inputs a.cpu.external c.cpu.external) ∨
    ∃ d : Write, Log.Allowed d ∧ storesAt e (raiseSignal (sig k) a) = d.journal ∧
      Frame Direct.Inputs (d.ram a.cpu.external) c.cpu.external

omit [Kernel.Proofs.NetworkConfig] in
theorem Action.issue {t : BusCpu} {d : Write} (hw : valid w)
    (ok : Log.Allowed d) (log : storesAt e (raiseSignal (sig k) a) = d.journal)
    (ram : t.external.ram = d.ram (raiseSignal (sig k) a).cpu.external)
    (svc : Nmi.LiveServiced w e (raiseSignal (sig k) a) t c o) :
    Action e sig k a c irq := by
  rw [(raised_fields (sig k) a).2.2.2.2.1] at ram
  have fr := svc.frame
  rw [ram] at fr
  exact .inr ⟨d,ok,log,fr.mono fun _ hp => (Direct.Inputs.stable hw hp).2⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem Action.roles (s : Action e sig k a c irq) : Log.RoleChange a c := by
  rcases s with ⟨_,f⟩ | ⟨d,ok,_,f⟩
  · exact .inl (f.mono fun _ hp => Registry.PC.Journal.kept_input (.inl hp))
  exact ok.roles (f.mono fun _ hp => Registry.PC.Journal.kept_input (.inl hp))

structure KernelTick (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (k : Nat) (a c : PlatformState) (o : StepObs) : Prop where
  detail : ScanLog.KernelTick Fixed w e sig k a c o
  action : Action e sig k a c (KernelInterruption w e sig k a c o)

theorem KernelTick.logged (s : KernelTick w e sig k a c o) : Log.Step w e sig k a c o :=
  ⟨⟨s.detail.kernel,s.detail.safe,s.action.roles,s.detail.frame.mono (fun _ hp => .inl hp),
    s.detail.mxcsr,s.detail.control⟩,s.detail.skip⟩

structure TrapTick (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (k : Nat) (a c : PlatformState) (o : StepObs) : Prop where
  detail : ScanLog.TrapTick Fixed w e sig k a c o
  action : Action e sig k a c (Trap.Interruption w e sig k a c o)

theorem TrapTick.logged (s : TrapTick w e sig k a c o) : RolesCut.TrapScanStep w e sig k a c o := by
  obtain ⟨⟨⟨step,safe,fr⟩,ctrl⟩,_⟩ := s.detail.control.1
  exact ⟨⟨⟨step,ctrl⟩,s.action.roles,fr.mono (fun _ hp => .inl hp),safe⟩,s.detail.control.2⟩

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
  | @issue n x _ pc op mark hpc guard safe cont =>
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
    have log : Avoids Fixed (storesAt e (raiseSignal (sig k) b)) := by
      rw [issue.log]
      exact avoid (safe _)
    have fixed : ∀ q, Fixed q → Resume.StableByte w q :=
      fun _ hp => Direct.Inputs.stable h.world hp.input
    exact ⟨n,c,o,rfl,edge,
      ⟨⟨⟨⟨⟨⟨.inr ⟨op,ret⟩,issue.guarded svc fixed (avoid (safe _))⟩,control⟩,same⟩,
        fun hit => mark.1.skip (atSite.symm.trans hit)⟩,
        fun hit => mark.2 (atSite.symm.trans hit),.inr log⟩,
        .issue h.world (safe _) issue.log issue.ram svc⟩,
      ⟨post,after,ret.segments seg,keep.trans ret.kept,data.trans ret.data,cache.trans ret.caches,
        same.trans mx,_,cont _,(mt.apply _).trans res⟩,carry⟩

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
  have fixed := fun q (hp : Fixed q) => stable q hp.input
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

end Kernel.Proofs.Direct.SlotModel.FaultDispatch.OrphanScan.Physical
