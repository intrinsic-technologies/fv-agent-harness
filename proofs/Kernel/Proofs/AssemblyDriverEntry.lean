import Kernel.Proofs.AssemblyDriverRule
import Kernel.Proofs.SysTransitionStoreTick
import Kernel.Proofs.TrapLandingRegistry

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.TrapLanding.Debug.Visits.DriverLog
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.Registry
set_option autoImplicit false
set_option maxHeartbeats 350000
set_option maxRecDepth 8192
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
variable {k n : Nat} {i : Fin 16}
variable {a b c d : PlatformState} {x : View} {Q : View → Prop}

open Kernel.Spec.Guarantees.Definitions
open SlotModel.SysTransition (StoresAvoid)
open SlotModel.SysTransition.Driver (Miss)

def EntryBytes (p : Addr) : Prop := Miss p ∨ BootRows p

omit [Kernel.Proofs.NetworkConfig] in
theorem EntryBytes.bounds {p : Addr} (h : EntryBytes p) :
    (0x21296c ≤ p.toNat ∧ p.toNat < 0x62aa00) ∨
    (0x1604000 ≤ p.toNat ∧ p.toNat < 0x1607000) := by
  rcases h with miss | row
  · have := miss.bounds
    omega
  have := row.bounds
  omega

def Guard (e : PlatformEnv) (sig : SignalSchedule) (P : Check) : Check :=
  fun k a c o => Controlled P k a c o ∧ StoresAvoid EntryBytes e sig k a

omit [Kernel.Proofs.NetworkConfig] in
theorem nmiMiss {p : Addr} (mem : NmiFrameBytes awsInterruptProfile p) (bad : EntryBytes p) : False := by
  rw [InterruptFrame.inside] at mem
  have := bad.bounds
  omega

theorem deliverMiss (entry : UserRun.DebugEntry w e sig k i c) :
    StoresAvoid EntryBytes e sig k c := by
  intro p v mem bad
  have limits := bad.bounds
  rcases entry.retirement.stores p v mem with slot | trap | nmi
  · have := (UserState.slot_high slot).1
    omega
  · change (0x123ffd0 ≤ p.toNat ∧ p.toNat < 0x1240000) ∨
      (0x121ffd0 ≤ p.toNat ∧ p.toNat < 0x1220000) at trap
    omega
  · exact nmiMiss nmi bad

omit [Kernel.Proofs.NetworkConfig] in
theorem ordinaryMiss {t : BusCpu} {eff : Effect}
    (issue : Trap.Issued e (raiseSignal (sig k) a) t eff)
    (safe : Direct.LoaderBoundary.Avoids Inputs eff.write.journal) :
    StoresAvoid EntryBytes e sig k a := by
  intro p v mem bad
  rw [issue.log] at mem
  rcases issue.allowed.dest mem with ws | ist
  · exact safe.2 p v mem ws.input
  · have := bad.bounds
    unfold Trap.Ist at ist
    omega

theorem detour {z : Bool} {o r : StepObs} (p : Trap.Pause z w e sig k a b c o r)
    (text : inText a.cpu.RIP) (no : PC.skip a) :
    Resume.Detour e sig (Guard e sig (Logged.StubStep w e sig)) k a (k+2) c := by
  have mid : RunControl b := by
    refine ⟨fun _ => ?_,?_⟩
    · rw [p.trip.delivery.rip]; unfold inText; decide
    · rw [p.enter.cpu]; exact RunNmi.enter_masked e (raiseSignal (sig k) a)
  have ip : c.cpu.RIP = a.cpu.RIP := p.matchesView.pc
  refine p.trip.detour ⟨⟨⟨Logged.pause (.enter p),no⟩,⟨fun _ => text,p.before.masked⟩,mid⟩,?_⟩
    ⟨⟨⟨Logged.pause (.leave p),by unfold PC.skip; rw [p.trip.delivery.rip]; decide⟩,
      mid,⟨fun _ => ip.symm ▸ text,p.ready.masked⟩⟩,?_⟩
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
    obtain ⟨guard',eq⟩ := site.original.1.stable mt guard
    obtain ⟨c,o,edge,ret,post,bc,res,carry⟩ :=
      Trap.ordinary (op := op) h ba clear (atSite.symm ▸ site.original.1) guard'
    obtain ⟨_,issue,svc⟩ := ret.bus
    rw [eq] at issue res
    have log := issue.guarded svc (fun _ => Inputs.stable h.world) (safe _)
    have tail := cont (reading e sig op k a)
    have next := (mt.apply (op.eval x (reading e sig op k a))).trans res
    exact ⟨n,c,o,rfl,edge,
      ⟨⟨⟨⟨⟨.inl (.inr ⟨op,ret⟩),log.2,ret.mxcsrOf site.original.2⟩,log.1⟩,
        fun eq => site.skip (atSite.symm.trans eq)⟩,
        ⟨fun _ => atSite.symm ▸ site.original.1.bytes.1,h.masked⟩,
        control post next (stubText last tail)⟩,ordinaryMiss issue (safe _)⟩,
      ⟨post,bc,ret.segments seg,kept.trans ret.kept,data.trans ret.data,cache.trans ret.caches,
        _,tail,next⟩,carry⟩

theorem pauses (handler : Trap.Handler w e sig) :
    Resume.Pauses e sig (Guard e sig (Logged.StubStep w e sig)) (Resume.Eligible sig) (Cursor w e b Q)
      (fun n => n = 0) := by
  rintro n k a ⟨h,ba,seg,kept,data,cache,x,proof,mt⟩ more go
  have both : inText a.cpu.RIP ∧ PC.skip a := by
    cases proof with
    | done => exact (more rfl).elim
    | @issue _ _ _ pc _ site hpc _ _ _ =>
      have atSite : a.cpu.RIP = pc := mt.pc.trans hpc
      exact ⟨atSite.symm ▸ site.original.1.bytes.1,fun eq => site.skip (atSite.symm.trans eq)⟩
  obtain ⟨_,d,c,o,r,p⟩ := handler h seg both.1 go
  exact ⟨_,c,detour p both.1 both.2,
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
  have start := follow (k := k) handler ready trap.memory.trap seg (kernel_saved saved q) (.refl _)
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
    exact ⟨z,o,edge,⟨⟨⟨⟨.resumed r,Logged.resume r⟩,no⟩,src,dst⟩,by
      intro q v mem
      rw [r.iret.bus.stores] at mem
      contradiction⟩,
      now.restored saved trap bu ku du r,carry⟩
  · rintro l u _ _ ⟨hu,bu,su,ku,du,cu,mu⟩ go
    have here : u.cpu.RIP = x.cpu.RIP := mu.pc.trans mt.pc.symm
    have no : PC.skip u := by unfold PC.skip; rw [here,pc]; decide
    obtain ⟨_,d',z,o,r,pause⟩ := handler hu su (here.symm ▸ text) go
    exact ⟨_,z,detour pause (here.symm ▸ text) no,
      ⟨pause.ready,pause.backing bu,pause.segments,ku.trans pause.kept,du.trans pause.data,
        cu.trans pause.caches,mu.trans pause.matchesView⟩,pause.consumes⟩

end Kernel.Proofs.Direct.SlotModel.TrapLanding.Debug.Visits.DriverLog
