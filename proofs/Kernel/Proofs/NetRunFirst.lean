import Kernel.Proofs.RegistryReturnPlan
import Kernel.Proofs.UserRunCheck
import Kernel.Proofs.EgressRunStartup
import Kernel.Proofs.BootImage
import Kernel.Proofs.Read

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun

open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Checked.Execution Kernel.Spec.PageTable
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b c d : PlatformState} {k j : Nat} {online : Bool} {ip sp fl : Addr}

abbrev Obligation (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (k : Nat) :=
  Kernel.Proofs.Checked.Transport.stepObligation KernelLinkMap.pinned pin w e (traceWith e sig b)
    (obsWith e sig b) (steppedWith e sig b) (fun i => storesAt e (steppedWith e sig b i))
    k (CoveredPrefix e sig b)

abbrev BudgetBytes := Window 0x62a988 16

omit [Kernel.Proofs.NetworkConfig] in
theorem budget_eq (f : Frame BudgetBytes c.cpu.external d.cpu.external) :
    Tx.txFramesCounterVal FsRun.lm d = Tx.txFramesCounterVal FsRun.lm c ∧
    Tx.txBytesCounterVal FsRun.lm d = Tx.txBytesCounterVal FsRun.lm c := by
  refine ⟨congrArg BitVec.toNat (f.read_word8 0x62a988 ?_),
    congrArg BitVec.toNat (f.read_word8 0x62a990 ?_)⟩
  all_goals
    intro i hi
    unfold BudgetBytes Window
    rw [addr_sum _ _ (by simp only [BitVec.reduceToNat]; omega)]
    simp only [BitVec.reduceToNat]
    omega

theorem budget_initial (hb : Booted pin w e b)
    (f : Frame BudgetBytes b.cpu.external c.cpu.external) :
    Tx.txFramesCounterVal FsRun.lm c ≤ 1048576 ∧
    Tx.txBytesCounterVal FsRun.lm c ≤ 1073741824 := by
  obtain ⟨hf,hy⟩ := budget_eq (c := b) (d := c) f
  obtain ⟨f0,y0⟩ := initial_counts hb
  rw [hf,hy,f0,y0]
  exact ⟨Nat.zero_le _,Nat.zero_le _⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem idle_emissions {s : TraceStates} {o : TraceEvents} (h : Tx.emittedCount o k = 0) :
    Transport.emissions s o k := by
  have nil : prefixEvents (fun t => (o t).txFrames) k = [] :=
    List.length_eq_zero_iff.mp h
  unfold Transport.emissions
  dsimp only
  rw [nil]
  exact ⟨_,rfl⟩

theorem service_tick {owner : FsRun.Owners} (hb : Booted pin w e b)
    (launch : Registry.Launch (traceWith e sig b) j)
    (pre : EgressRun.BeforeTx e sig b k (traceWith e sig b k))
    (budget : Frame BudgetBytes b.cpu.external (traceWith e sig b k).cpu.external)
    (empty : Kernel.Proofs.Checked.Ena.barEvents (traceWith e sig b k).nic.cfg (traceWith e sig b k).cpu.external = [])
    (attempt : UserRun.Attempt w e sig k (traceWith e sig b k) 0)
    (user : (traceWith e sig b k).cpu.CPL = 3)
    (svc : Transport.service FsRun.lm (traceWith e sig b) k)
    (ready : Transport.procField FsRun.lm (traceWith e sig b k) 0 FsRun.lm.procStateOff = 1)
    (confined : userMappingsConfined (traceWith e sig b k) 0)
    (roles : ProcessRun.Roles (traceWith e sig b) k)
    (channels : FsRun.Channels (traceWith e sig b) k owner) : Obligation w e sig b k := by
  have bounds := budget_initial (c := traceWith e sig b k) hb budget
  refine ⟨?_,bounds.1,bounds.2,idle_emissions pre.emissions,?_,?_,
    fun _ => .inl ⟨svc,user⟩,?_⟩
  · intro first
    exact launch.first.unique first ▸ launch.topology
  · intro kernel
    rw [user] at kernel
    contradiction
  · exact fun _ => ⟨⟨0,svc.2.1,ready,confined,svc.2.2⟩,fun _ => ⟨svc,roles.serviceImage⟩,
      channels.topology,roles.identities⟩
  intro cover
  obtain ⟨t,r⟩ := attempt.resolve_left fun gap => cover k (Nat.lt_succ_self _) gap.1
  have edge : Edge e sig k (traceWith e sig b k) _ _ := r.step.retire
  obtain ⟨_,atNext,obs⟩ := edge.actual pre.state pre.cover
  have quiet := UserRun.mmio_empty (e := e) hb.1 empty r.writes
  have noTx : EgressRun.QuietTx k (traceWith e sig b k)
      (complete e (raiseSignal (sig k) (traceWith e sig b k)) t).1 (complete e (raiseSignal (sig k) (traceWith e sig b k)) t).2 := by
    unfold EgressRun.QuietTx Tx.txDoorbellWrites
    rw [quiet]
    rfl
  have stable := UserRun.stable hb.1 r.writes r.step
    (by rw [RunIngress.trace_cfg]; exact (entry hb).dma)
    (by rw [RunIngress.trace_cfg]; exact (entry hb).bar)
  have counts := UserRun.counters (c := traceWith e sig b k)
    (d := (complete e (raiseSignal (sig k) (traceWith e sig b k)) t).1) stable
  have still : CpuNicQuiet (obsWith e sig b k) ∧ (obsWith e sig b k).uartWrites = [] := by
    rw [obs]
    exact ⟨⟨r.ports.1,r.ports.2,quiet⟩,congrArg List.reverse r.uart⟩
  refine ⟨?_,?_,pre.authority hb edge noTx _,?_,?_,?_,fun _ =>
    ⟨UserRun.StoreBound.ioStores (w := w) hb.1 r.stores _ _,?_⟩⟩
  · rw [atNext]; exact Nat.le_of_eq counts.1.symm
  · rw [atNext]; exact Nat.le_of_eq counts.2.symm
  · intro _ hit
    have no : Tx.txDoorbellWrites (obsWith e sig b k) = [] := by rw [obs]; exact noTx
    rw [no] at hit
    contradiction
  · intro _ _ notService
    exact (notService svc).elim
  · intro _
    rw [atNext]
    exact ⟨counts.1,counts.2,still⟩
  · intro _ hit
    rw [still.1.2.2] at hit
    contradiction

end Kernel.Proofs.Direct.NetRun
