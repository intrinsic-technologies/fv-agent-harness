import Kernel.Proofs.RunGuardPhysicalReapTables
import Kernel.Proofs.RunGuardPhysicalReturnVisit

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open NetRun.DenialVisit (DormantFds)
open SlotModel.ProcessRun (fdBytes OrphanEntry)
open SlotModel.FaultDispatch (ExitStack)
open SlotModel.Schedule (OutsideRestore mode_nat)
open SlotModel.SysTransition (AtBadExit CanResume)
open Assembly.Slice (UserResources)
open Schedule (OutsideTF stackTF)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 410000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y z : PlatformState} {k l n : Nat} {i : Fin 16} {p a ret : Addr}
  {m r u : Ram} {code : BitVec 32}

def ReapStable (p : Addr) : Prop :=
  Window 0x62a9c0 22 p ∨ ProcessRun.RoleBytes p ∨ ∃ i, fdBytes i p

theorem ReapStable.range (h : ReapStable p) : 0x20d1f0 ≤ p.toNat ∧ p.toNat < 0x62a9f0 := by
  rcases h with f | ⟨v,s⟩ | ⟨v,d⟩
  · unfold Window at f
    omega
  · unfold Window at s
    omega
  unfold fdBytes Window at d
  omega

theorem ReapStable.input (h : ReapStable p) : Inputs p := SlotModel.Workspace.input (.inl h.range)

theorem ReapStable.restore (h : ReapStable p) (v : Fin 16) : OutsideRestore v p := by
  have := mode_nat v
  have bounds := h.range
  refine ⟨?_,?_⟩
  · change ¬ Window 0x123ff50 176 p
    unfold Window
    omega
  unfold Window
  rcases h with f | ⟨i,s⟩ | ⟨i,d⟩
  · unfold Window at f
    omega
  · unfold Window at s
    omega
  unfold fdBytes Window at d
  omega

theorem ReapStable.rejected {v : View} (bad : AtBadExit i ret (view x) v)
    (mt : Matches v (view y)) : Frame ReapStable x.cpu.external y.cpu.external := by
  obtain ⟨_,_,restore,failed,call⟩ := bad.called
  have stack := call.frame
  rw [failed.ram] at stack
  intro q hp
  have := hp.range
  have away : ¬ Window 0x123ff28 40 q := by unfold Window; omega
  exact (mt.mem q hp.input).trans ((stack q away).trans (restore.frame q (hp.restore i)))

structure ReapMemory (m r : Ram) : Prop where
  filter : Frame (Window 0x62a9c0 22) m r
  dormant : DormantFds m → DormantFds r

theorem ReapMemory.ofFrame (fr : Frame ReapStable m r) : ReapMemory m r :=
  ⟨fr.mono fun _ hp => .inl hp,fun old => old.frame
    (fr.mono fun _ hp => .inr (.inl hp)) (fun v => fr.mono fun _ hp => .inr (.inr ⟨v,hp⟩))⟩

theorem ReapMemory.trans (h : ReapMemory m r) (next : ReapMemory r u) : ReapMemory m u :=
  ⟨h.filter.trans next.filter,fun old => next.dormant (h.dormant old)⟩

variable [Kernel.Proofs.NetworkConfig]

theorem ReapMemory.orphan (ha : ExitStack a) (out : OrphanEntry w e i a ret x y)
    (mem : Frame Inputs (SlotModel.ProcessRun.Orphan.result y.cpu.external i code) r) :
    ReapMemory x.cpu.external r := by
  obtain ⟨filter,dead⟩ := (ReapTables.orphan ha out).finished out.roles mem
  exact ⟨filter,dead⟩

theorem restoreDma (hb : Booted pin w e b) (actual : traceWith e sig b k = x) :
    x.nic.cfg.dma = c6iMetalLayout.nicDma := by
  have dma := (DmaRun.config hb sig k).1
  change (raiseSignal (sig k) (traceWith e sig b k)).nic.cfg.dma = c6iMetalLayout.nicDma at dma
  rw [(raised_fields _ _).1,actual] at dma
  exact dma

theorem ReapMemory.endpoint (h : ReapMemory x.cpu.external y.cpu.external)
    (hb : Booted pin w e b) (actual : traceWith e sig b k = x)
    (path : Span e sig (RunService.GuardedCpu w e sig) k x l y) : ParkEndpoint x y :=
  .guarded path (restoreDma hb actual) h.filter h.dormant

theorem RejectedPick.reapMemory (pick : RejectedPick w e sig b i ret k x n l y) :
    ReapMemory x.cpu.external y.cpu.external := by
  obtain ⟨_,_,_,_,_,orphan,_,_,_,_,mem,pop,_⟩ := pick.history
  obtain ⟨_,_,_,_,ex,_,_,_,_,out,_⟩ := orphan.history
  obtain ⟨_,bad,mt⟩ := ex.restore
  exact (ReapMemory.ofFrame (ReapStable.rejected bad mt)).trans
    (.orphan ⟨by decide,by decide⟩ out (mem.trans pop))

theorem Reclaimed.endpoint (recov : Reclaimed w e sig b i ret k x n l y)
    (hb : Booted pin w e b) (actual : traceWith e sig b k = x)
    (path : Span e sig (ReclaimOccupied w e sig i) k x l y) :
    ParkEndpoint x y :=
  recov.pick.reapMemory.endpoint hb actual
    (path.map fun _ _ _ _ edge s => (s.1.checks (b := b) hb.1 edge).2)

theorem AnswerRestore.reclaimEndpoint (p : AnswerRestore w e sig b i ret k x)
    (res : UserResources w x) (bad : ¬ CanResume i x.cpu.external) :
    ∃ n, 0 < n ∧ Resume.PlanCost e sig (RankedKnown w e sig) n k x
      (fun l y => Reclaimed w e sig b i ret k x n l y ∧ ParkEndpoint x y) := by
  obtain ⟨n,pos,plan⟩ := p.reclaimOccupied res bad
  obtain ⟨_,atX,_⟩ := p.edges.traced (b₀ := b) rfl covered_zero
  refine ⟨n,pos,(plan.history.map (Q := RankedKnown w e sig) fun _ _ _ _ _ s =>
    .kernel (.reclaim s.1) s.2 s.1.kernelEnd).weaken ?_⟩
  rintro _ _ ⟨log,_,out⟩
  exact ⟨out,out.endpoint p.boot atX log⟩

end Kernel.Proofs.Direct.RunGuardCold
