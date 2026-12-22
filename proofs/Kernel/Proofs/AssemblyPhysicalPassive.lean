import Kernel.Proofs.NicBarNetTxIo
import Kernel.Proofs.AssemblyPhysicalVisits
import Kernel.Proofs.AssemblyPassiveTx

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun.DenialVisit
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.Assembly Kernel.Proofs.Direct.Assembly.Slice
open SlotModel.NetRow (SentAt flagSame)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 450000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c : PlatformState} {k j i n : Nat} {H : Invariant} {o : StepObs} {V : Resume.Post}

def PassiveAccess (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState) (k : Nat) : Prop :=
  (∃ j nr, Transport.request FsRun.lm pin (traceWith e sig b) j k nr) ∨
    ServiceRetry e sig b k ∨
    (GapIndependent e (steppedWith e sig b k) (c6iMetalLayout.slotRange 0).contains ∧
      (CoveredPrefix e sig b (k+1) → Kernel.Proofs.Checked.Transport.protectedStep e (steppedWith e sig b k)))

theorem PassiveAccess.request {nr : Nat}
    (req : Transport.request FsRun.lm pin (traceWith e sig b) j k nr) :
    PassiveAccess e sig b k := .inl ⟨j,nr,req⟩

structure PassiveSite (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState) (k : Nat) : Prop where
  copy : Transport.receiveCopy FsRun.lm pin (traceWith e sig b) k
    (fun t => storesAt e (steppedWith e sig b t)) (CoveredPrefix e sig b)
  access : PassiveAccess e sig b k
  stores : Transport.ioStores FsRun.lm pin (traceWith e sig b) k
    (storesAt e (steppedWith e sig b k))
  frame : Frame (fun p => BudgetBytes p ∨ Window 0x62a9e0 2 p)
    (traceWith e sig b k).cpu.external (traceWith e sig b (k+1)).cpu.external
  rows : SlotModel.SysTransition.RowsAt e sig b k

theorem PassiveSite.kernel (hb : Booted pin w e b)
    (edge : Edge e sig k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k))
    (chk : SlotModel.KernelChecked w e sig k (traceWith e sig b k) (traceWith e sig b (k+1))
      (obsWith e sig b k))
    (pc : (traceWith e sig b k).cpu.RIP ≠ FsRun.lm.rxCopyEntryPc)
    (access : PassiveAccess e sig b k)
    (fr : Frame (fun p => BudgetBytes p ∨ Window 0x62a9e0 2 p)
      (traceWith e sig b k).cpu.external (traceWith e sig b (k+1)).cpu.external)
    (rows : SlotModel.SysTransition.RowsAt e sig b k) :
    PassiveSite e sig b k :=
  ⟨fun _ hit => (pc hit).elim,access,(NetRun.kernel_guard hb rfl edge chk).2,fr,rows⟩

theorem guardPassive (hb : Booted pin w e b) (ledger : Ledger w e sig b k)
    (s : RunService.GuardedCpu w e sig k (traceWith e sig b k) (traceWith e sig b (k+1))
      (obsWith e sig b k))
    (edge : Edge e sig k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k))
    (site : PassiveSite e sig b k) (sent : SentAt w e sig b k)
    (service : RunIngress.ServiceAt e (steppedWith e sig b k)) : GuardStep w e sig b k := by
  have dma := (DmaRun.config hb sig k).1
  change (raiseSignal (sig k) (traceWith e sig b k)).nic.cfg.dma = c6iMetalLayout.nicDma at dma
  rw [(raised_fields _ _).1] at dma
  obtain ⟨frames,bytes⟩ := budget_eq (site.frame.mono fun _ h => .inl h)
  have area : Inside (Window 0x62a9e0 2) 0x62a9e0 2 := ⟨by decide,by decide,fun _ lo hi => ⟨lo,hi⟩⟩
  have count := (site.frame.mono fun _ h => .inr h).load (a := 0x62a9e0) (n := 16)
    (area.sub 0 2 (by decide))
  have online : Tx.nicOffline FsRun.lm (traceWith e sig b (k+1)) ↔
      Tx.nicOffline FsRun.lm (traceWith e sig b k) := by
    show ramReadU32 _ KernelLinkMap.pinned.nicOnlineFlag = 0 ↔
      ramReadU32 _ KernelLinkMap.pinned.nicOnlineFlag = 0
    rw [flagSame s edge dma]
  have noBell : Tx.txDoorbellWrites (obsWith e sig b k) = [] := by
    unfold Tx.txDoorbellWrites
    rw [s.empty]
    rfl
  have notUser : ¬ (traceWith e sig b k).cpu.CPL = 3 := by rw [s.priv]; decide
  refine
    { boundary := ⟨site.copy,fun user => (notUser user).elim,.inr site.access⟩
      frameCharge := Nat.le_of_eq frames.symm
      byteCharge := Nat.le_of_eq bytes.symm
      frameCap := by rw [frames]; exact ledger.frames
      byteCap := by rw [bytes]; exact ledger.bytes
      admin := fun up => by rw [count]; exact ledger.admin fun off => up (online.mpr off)
      down := fun _ off => ⟨online.mpr off,noBell,?_⟩
      bell := fun bell => (bell noBell).elim
      sent := sent
      denied := fun _ ent => (notUser ent.1).elim
      quiet := fun user => (notUser user).elim
      stores := site.stores
      rx := ?_
      service := service
      rows := site.rows }
  · obtain ⟨_,bus,_⟩ := retired_iff.mp edge
    have input : ∀ p, (Tx.bufferRange 0).contains p → DmaRun.InputByte p :=
      fun _ h => DmaRun.buffer_input (id := 0) (by decide) h
    exact ((s.cpu.bus bus).mono fun _ hit => DmaRun.input_dma _ (input _ hit)).trans
      ((DmaRun.inputs_after hb bus (service.targets bus)).mono input)
  · intro evt mem
    rw [s.empty] at mem
    cases mem

structure PhysicalTick (H : Invariant) (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (k : Nat) (a c : PlatformState) (o : StepObs) : Prop where
  priv : a.cpu.CPL = 0
  transport : TransportTick w e sig b k a c o
  clock : ClockCut e sig b (k+1) c
  pid : PidRun (traceWith e sig b) k → PidRun (traceWith e sig b) (k+1)
  carry : Carry H w e sig b k a → Carry H w e sig b (k+1) c

theorem PhysicalTick.step (h : PhysicalTick H w e sig b k a c o) :
    PhysicalStep H w e sig b i k a c o :=
  ⟨.kernel h.priv h.transport h.clock h.pid,h.carry⟩

def PhysicalPlan (H : Invariant) (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (V : Resume.Post) (k : Nat) (x : PlatformState) : Prop :=
  ∃ n, 0 < n ∧ Resume.PlanCost e sig (PhysicalTick H w e sig b) n k x V

end Kernel.Proofs.Direct.NetRun.DenialVisit
