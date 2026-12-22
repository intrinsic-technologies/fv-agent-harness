import Kernel.Proofs.ConsoleReadyWrite
import Kernel.Proofs.FlowCertTransportEarlyBootPath
import Kernel.Proofs.AssemblyMatchedFamily
import Kernel.Proofs.AssemblyMatchedTransport
import Kernel.Proofs.AssemblyExecLive
import Kernel.Proofs.VisitTxSendRow
import Kernel.Proofs.AssemblyQueueInputs
import Kernel.Proofs.CheckedRefinement
import Kernel.Proofs.DmaRun
import Kernel.Proofs.DmaRunServiceRegions
import Kernel.Proofs.RunIngressCoverage
import Kernel.Proofs.ServiceReplayGuards

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Console

open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1500000

variable {w : InitialWorld} {e : PlatformEnv} {sig : Kernel.Spec.Execution.SignalSchedule}
  {b₀ : PlatformState} {k : Nat}

private theorem readyWrites_checked (hb : Booted pin w e b₀) (uart : ∀ t, e.uartStatus t = 0x60)
    (user : (Kernel.Proofs.Checked.Execution.traceWith e sig b₀ k).cpu.CPL = 3) :
    Writes (Kernel.Proofs.Checked.Execution.obsWith e sig b₀) k ≠ [] := by
  let ring : Check := fun _ x _ _ => x.cpu.CPL = 0
  have plan : Resume.Plan e sig ring 0 b₀
      (fun j _ => Writes (Kernel.Proofs.Checked.Execution.obsWith e sig b₀) j ≠ []) := by
    apply ((NetRun.Early.bootReportKept hb sig).map (Q := ring)
      (fun _ _ _ _ _ step => step.logged.1.kernel)).bind
    rintro i x ⟨_,h,_,_⟩
    obtain ⟨_,_,_,_,_,_,_,pre,_,_,out⟩ := h.caller
    have written := Report.firstWrite hb.2.1 uart pre.serial.pos out.pc out.sp out.ret
      out.status out.count h.hist pre.serial.empty
    exact written.map fun _ _ _ _ _ step => step.ring
  obtain ⟨j,_,_,le,written⟩ := KeyHandoff.before_user (b := b₀) plan.toPrefix
    rfl Kernel.Proofs.Checked.Execution.covered_zero (fun step => step) (Nat.zero_le _) user
  intro empty
  apply written
  unfold Writes prefixEvents at empty ⊢
  exact List.flatMap_eq_nil_iff.mpr fun t ht =>
    List.flatMap_eq_nil_iff.mp empty t
      (List.mem_range.mpr (Nat.lt_of_lt_of_le (List.mem_range.mp ht) le))

omit [Kernel.Proofs.NetworkConfig] in
private theorem exists_first (P : Nat → Prop) (k : Nat) (hk : P k) :
    ∃ k₀ ≤ k, P k₀ ∧ ∀ j < k₀, ¬ P j := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    rcases Classical.em (∃ j < k, P j) with ⟨j, hjk, hj⟩ | h
    · obtain ⟨k₀, hk₀j, hp, hmin⟩ := ih j hjk hj
      exact ⟨k₀, Nat.le_trans hk₀j (Nat.le_of_lt hjk), hp, hmin⟩
    · exact ⟨k, Nat.le_refl k, hk, fun j hjk hj => h ⟨j, hjk, hj⟩⟩

omit [Kernel.Proofs.NetworkConfig] in
private theorem retiredBus {e : PlatformEnv} {x : PlatformState} {m : Ram}
    (h : retiredMemory e x = some m) :
    ∃ t, Kernel.Proofs.Direct.BusStep e x t ∧ t.external.ram = m := by
  letI : Bindings := mkStepBindings e.staticBindings x.tsc
  unfold retiredMemory cpuStep Uart.runCpu at h
  cases q : Uart.instruction x.cpu (e.uartStatus x.stepNum) with
  | none => rw [q] at h; contradiction
  | some r =>
    rw [q] at h
    cases r with
    | next t => exact ⟨t, q, Option.some.inj h⟩
    | failed _ _ | ended _ _ => contradiction

private theorem matchedReplays : Kernel.Proofs.Refinement.Replays := by
  intro w e sig b k m other hb cov x ret agree
  obtain ⟨t, bus, rfl⟩ := retiredBus ret
  obtain ⟨dma, bar⟩ := Kernel.Proofs.Direct.DmaRun.config hb sig k
  have f : NetRun.DenialVisit.MatchedFamily :=
    ⟨SlotModel.ProcessRun.Family.execLive, SlotModel.NetRow.VisitTx.txLive⟩
  have guards : Kernel.Proofs.Direct.DmaRun.Guards x.nic.cfg x.nic.dev t.external.ram (e.nicInput x.stepNum) := by
    rcases RunIngress.pre_or_first (Kernel.Proofs.Checked.Execution.traceWith e sig b) (k + 1) with
      past | ⟨d, lt, first⟩
    · exact (Kernel.Proofs.Direct.RunGuardCold.earlyGuards hb past).guards bus
    · exact (f.work.physical.step hb first (Nat.le_of_lt_succ lt) cov).guards bus
  exact guards.replay dma (Kernel.Proofs.Direct.Service.memory_of_agree dma bar agree) _

theorem readyWrites (hb : Booted pin w e b₀) (uart : ∀ t, e.uartStatus t = 0x60)
    (user : (Kernel.Spec.Execution.traceWith e sig b₀ k).cpu.CPL = 3) :
    Writes (Kernel.Spec.Execution.obsWith e sig b₀) k ≠ [] := by
  obtain ⟨k₀, hle, hcpl, hmin⟩ :=
    exists_first (fun j => (Kernel.Spec.Execution.traceWith e sig b₀ j).cpu.CPL = 3) k user
  have hfirst : FirstUser (Kernel.Spec.Execution.traceWith e sig b₀) k₀ := ⟨hcpl, hmin⟩
  have hcov : Kernel.Spec.Execution.CoveredPrefix e sig b₀ k₀ := FirstUser.covered hfirst
  have hm : Kernel.Proofs.Refinement.Match e sig b₀ :=
    Kernel.Proofs.Refinement.Replays.matchRun matchedReplays hb
  have huser' : (Kernel.Proofs.Checked.Execution.traceWith e sig b₀ k₀).cpu.CPL = 3 := by
    rw [← hm.state hcov]
    exact hcpl
  have hne := readyWrites_checked hb uart huser'
  intro empty
  apply hne
  unfold Writes prefixEvents at empty ⊢
  refine List.flatMap_eq_nil_iff.mpr fun t ht => ?_
  have hlt : t < k₀ := List.mem_range.mp ht
  rw [← hm.obs (hcov.mono (Nat.succ_le_of_lt hlt))]
  exact List.flatMap_eq_nil_iff.mp empty t (List.mem_range.mpr (Nat.lt_of_lt_of_le hlt hle))

end Kernel.Proofs.Direct.Console
