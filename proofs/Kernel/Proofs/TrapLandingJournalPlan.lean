import Kernel.Proofs.TrapLandingJournalStub
import Kernel.Proofs.SlotModelTrapGuard
import Kernel.Proofs.TrapLandingPriority

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.TrapLanding.Debug.Logged
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
set_option autoImplicit false
set_option maxHeartbeats 350000
set_option maxRecDepth 8192
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
variable {k n : Nat} {i : Fin 16} {o : StepObs}
variable {a b c d : PlatformState} {x : View} {Q : View → Prop}

def StubStep (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun k b c o => Preserving w e sig k b c o ∧ RunMac.BeforeStore e (raiseSignal (sig k) b)

def Checked (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun k b c o => Physical w e sig k b c o ∧ RunMac.BeforeStore e (raiseSignal (sig k) b)

theorem pause (irq : Trap.Interruption w e sig k a b o) : StubStep w e sig k a b o :=
  ⟨.interruption irq,irq.beforeStore⟩

def Cursor (w : InitialWorld) (e : PlatformEnv) (b : PlatformState)
    (Q : View → Prop) : Resume.Assertion Nat :=
  fun n _ c => Ready w e c ∧ UserRun.TrapBacked c.cpu.external ∧ Trap.Segments c ∧ Kept b c ∧
    DataKept b c ∧ Trap.Caches b c ∧ ∃ x, Stub n x Q ∧ Trap.Matches x (view c)

theorem normal :
    Resume.Normal e sig (StubStep w e sig) (Resume.Eligible sig) (Cursor w e b Q)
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
    have log := issue.guarded svc (fun _ => Inputs.stable h.world) (safe _)
    exact ⟨n,c,o,rfl,edge,⟨⟨.inl (.inr ⟨op,ret⟩),log.2,ret.mxcsrOf site.2⟩,log.1⟩,
      ⟨post,bc,ret.segments seg,kept.trans ret.kept,data.trans ret.data,cache.trans ret.caches,
        _,cont _,(mt.apply _).trans res⟩,carry⟩

theorem pauses (handler : Trap.Handler w e sig) :
    Resume.Pauses e sig (StubStep w e sig) (Resume.Eligible sig) (Cursor w e b Q)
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
  exact ⟨_,c,p.detour.map (fun _ _ _ _ _ irq => pause irq),
    ⟨p.ready,p.backing ba,p.segments,kept.trans p.kept,data.trans p.data,
      cache.trans p.caches,x,proof,mt.trans p.matchesView⟩,p.consumes⟩

theorem follow (handler : Trap.Handler w e sig) (h : Ready w e b)
    (back : UserRun.TrapBacked b.cpu.external) (seg : Trap.Segments b)
    (proof : Stub n x Q) (mt : Trap.Matches x (view b)) :
    Resume.PlanCost e sig (StubStep w e sig) n k b
      (fun _ c => Ready w e c ∧ UserRun.TrapBacked c.cpu.external ∧ Trap.Segments c ∧ Kept b c ∧
        DataKept b c ∧ Trap.Caches b c ∧ ∃ y, Q y ∧ Trap.Matches y (view c)) := by
  have start : Cursor w e b Q n k b := ⟨h,back,seg,.refl _,.refl _,.refl _,x,proof,mt⟩
  refine .segment (Inv := Cursor w e b Q) (G := Resume.Eligible sig) (Next := fun n m => n = m+1)
    (Done := fun n => n = 0) start normal (pauses handler) id (fun step => step) (fun done => done) ?_
  rintro _ _ _ rfl ⟨post,bc,sc,kept,data,cache,y,fin,my⟩
  cases fin with
  | done result => exact ⟨post,bc,sc,kept,data,cache,y,result,my⟩

theorem restore (he : EnvValid c6iMetalLayout e) (ready : Ready w e d)
    (trap : UserRun.Trap i d) (saved : UserRun.KernelSaved c d) (q : CallClean c) :
    Resume.PlanCost e sig (StubStep w e sig) 12 k d (fun _ z => Restored w e i c d z) := by
  have handler : Trap.Handler w e sig := Trap.handler he
  have seg : Trap.Segments d := .inl (.kernel trap.cs saved.ss)
  have start := follow (k := k) handler ready trap.memory.trap seg (kernel_saved saved q) (.refl _)
  apply start.bind (m := 1)
  rintro j x ⟨post,back,sc,kept,data,cache,y,p,mt⟩
  have pc : x.cpu.RIP = 0x207221 := mt.pc.trans p.pc
  have text : inText x.cpu.RIP := by rw [pc]; unfold inText; decide
  apply Trap.afterPausesWith handler post back sc text (fun _ _ _ _ _ irq => pause irq)
  intro l u _ _ hu bu _ ku du cu mu _ clear
  have caches := cache.trans cu
  have now := p.atReturn saved q (mt.trans mu) (caches.cs trap.cs) (caches.ss saved.ss)
  obtain ⟨z,o,edge,r,carry⟩ := now.step he q hu clear
  exact ⟨z,o,edge,⟨.resumed r,resume r⟩,now.restored saved trap bu (kept.trans ku) (data.trans du) r,carry⟩

end Kernel.Proofs.Direct.SlotModel.TrapLanding.Debug.Logged
