import Kernel.Proofs.HighCopyRouteTxPlan
import Kernel.Proofs.EgressRunPoll
import Kernel.Proofs.EgressRunHold
import Kernel.Proofs.RunServiceMarked
import Kernel.Proofs.RunMacDevice
import Kernel.Proofs.FsRunChannels
import Kernel.Proofs.SlotModelWrites
import Kernel.Proofs.HighCopyStackSend

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Direct.SlotModel.StackOnly.HighCert (NoRxVisit SendWindow SendLog)
open Direct.SlotModel.NetRun.Send (Fits)
open Direct.SlotModel.EgressRun (Payload)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 450000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c : PlatformState} {j k h p : Nat} {o : StepObs} {x : View}
  {D : Addr → Prop} {J : Addr → UInt8 → Prop}

structure Pool (D : Addr → Prop) (J : Addr → UInt8 → Prop) : Prop where
  read : ∀ q, D q → Payload q
  write : ∀ q v, J q v → Payload q

omit [Kernel.Proofs.NetworkConfig] in
theorem Pool.copy (fit : Fits x.regs[2]) : Pool (SendWindow x) (SendLog x x) := by
  have hi := fit.2
  constructor
  · intro q hq
    unfold SendWindow Window at hq
    unfold Payload
    omega
  · rintro _ _ ⟨off,lt,rfl,_⟩
    have atBase (d : Addr) (base : d.toNat = 0x1620000) : Payload (d + bump off) := by
      unfold Payload bump
      rw [addr_sum _ _ (by omega),base]
      omega
    exact atBase 0x1620000 rfl

omit [Kernel.Proofs.NetworkConfig] in
theorem Pool.filter : Pool Payload (fun _ _ => False) :=
  ⟨fun _ hp => hp,fun _ _ h => h.elim⟩

def Low (q : Addr) : Prop := 0x20d1f0 ≤ q.toNat ∧ q.toNat < 0x62a9f0

omit [Kernel.Proofs.NetworkConfig] in
theorem lowFlag (fr : Frame Low a.cpu.external c.cpu.external) :
    ramReadU32 c.cpu.external MacLog.flag = ramReadU32 a.cpu.external MacLog.flag := by
  apply MacLog.flag_frame
  intro i
  have pos : (MacLog.flagAddr i).toNat = 0x62a9d8 + i.val := by
    change (BitVec.ofNat 64 0x62a9d8 + BitVec.ofNat 64 i.val).toNat = _
    rw [← BitVec.ofNat_add,addr_nat (by omega)]
  exact fr _ ⟨by omega,by omega⟩

section
variable (pool : Pool D J) (step : NoRxVisit D J w e sig k a c o)
include pool step

theorem Pool.high (q : Addr) (v : UInt8) (hit : (q,v) ∈ storesAt e (raiseSignal (sig k) a)) :
    0x62a9f0 ≤ q.toNat := by
  apply Classical.byContradiction
  intro low
  have wr := step.1.trace.journal hit (by unfold StackOnly.Workspace; omega)
    (by rw [InterruptFrame.inside]; omega)
  have := (pool.write _ _ wr).1
  omega

theorem Pool.frame : Frame Low a.cpu.external c.cpu.external := by
  obtain ⟨hw,dma,bar⟩ := step.1.trace.config
  intro q hq
  apply step.1.trace.trace.replays.unchangedRead step.1.trace.trace.edge dma bar
  · intro hit
    exact SlotModel.Workspace.device hw hit (.inl hq)
  · apply MacLog.select.empty.mpr
    intro v hit
    exact Nat.not_le_of_lt hq.2 (pool.high step q v hit)

theorem Pool.before : RunMac.BeforeStore e (raiseSignal (sig k) a) :=
  RunMac.BeforeStore.high step.1.trace.trace.replays (pool.high step)

theorem Pool.preserves : RunService.Preserves e sig k a c o := by
  have t := step.1.trace.trace
  apply RunService.Preserves.slotTrace t
  · intro q v hit
    have := (pool.write q v hit).1
    unfold RunService.RxRegion
    omega
  · intro q v hit
    have bounds := pool.write q v hit
    unfold Payload at bounds
    unfold RunService.AqRegion NicBar.ConfigBytes Window
    omega

theorem Pool.rank (hb : Booted pin w e b) (rank : Direct.EgressRun.Ranked e sig b p k a)
    (active : RunService.Active e sig b h [] k a) :
    Direct.EgressRun.Ranked e sig b p (k+1) c ∧ o.txFrames = [] ∧
    RunIngress.ServiceAt e (steppedWith e sig b k) := by
  have t := step.1.trace.trace
  obtain ⟨idle,empty,service⟩ := rank.toIdleRank.kernelService hb t.edge step.1.trace.priv.1
    t.quiet.1.2.2 (.inputs t fun q v hit => (pool.write q v hit).input) active (pool.preserves step)
  refine ⟨⟨idle,rank.words.frame ((pool.frame step).mono ?_)⟩,empty,service⟩
  intro q hq
  unfold Direct.EgressRun.TxIndices Window at hq
  exact ⟨by omega,by omega⟩

theorem Pool.marked (hb : Booted pin w e b) (cov : CoveredPrefix e sig b k)
    (mark : RunService.Marked e sig b h k a) :
    RunService.Marked e sig b h (k+1) c := by
  have t := step.1.trace.trace
  have frame := pool.frame step
  have path : Span e sig (NoRxVisit D J w e sig) k a (k+1) c :=
    (Span.zero _ _).snoc t.edge step
  refine ⟨mark.toBetween.through hb cov path (fun s =>
    ⟨s.1.trace.priv.1,pool.preserves s,s.1.trace.trace.quiet.1.2.2⟩)
    (frame.mono ?_) (fun down => (lowFlag frame).trans down),?_⟩
  · intro q hq
    unfold RunService.CounterBytes Window at hq
    exact ⟨by omega,by omega⟩
  · exact mark.keepSafe path fun s =>
      ⟨.inputs s.1.trace.trace (fun q v hit => (pool.write q v hit).input),pool.preserves s⟩

end

theorem Pool.stores (pool : Pool D J)
    (step : NoRxVisit D J w e sig k (traceWith e sig b k) a o)
    (req : Transport.request FsRun.lm pin (traceWith e sig b) j k 34) :
    Transport.ioStores FsRun.lm pin (traceWith e sig b) k (storesAt e (steppedWith e sig b k)) := by
  intro q v hit
  have log := step.1.trace.trace.logged
  have region : Direct.HighCert.Dma q → 0x1620000 ≤ q.toNat :=
    fun dma => (pool.write _ _ (log.dma hit dma)).1
  unfold Direct.HighCert.Dma at region
  refine ⟨?_,fun _ _ => ⟨j,req⟩,?_⟩
  · change 0x1604000 ≤ q.toNat → q.toNat < 0x1605000 → _
    intro lo hi
    have := region ⟨by omega,by omega⟩
    exfalso
    omega
  · change 0x1606000 ≤ q.toNat → q.toNat < 0x1607000 → _
    intro lo hi
    have := region ⟨by omega,by omega⟩
    exfalso
    omega

end Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx
