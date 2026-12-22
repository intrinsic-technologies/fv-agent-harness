import Kernel.Proofs.AssemblyMatchedTargets
import Kernel.Proofs.AssemblyExecLive
import Kernel.Proofs.VisitTxSendRow
import Kernel.Proofs.RunGuardFirst
import Kernel.Proofs.AssemblySliceAdmin
import Kernel.Spec.Guarantees.ProcessView.Images

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessLaunch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.Assembly Kernel.Proofs.Direct.Assembly.Slice
open RunGuardCold (FirstStop adminPath)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {k : Nat}

private theorem family : NetRun.DenialVisit.MatchedFamily :=
  ⟨SlotModel.ProcessRun.Family.execLive, SlotModel.NetRow.VisitTx.txLive⟩

private theorem replay (boot : Booted pin w e b) : Refinement.Match e sig b :=
  Refinement.Replays.matchRun (Refinement.GuardRule.replays family.guards) boot

omit [Kernel.Proofs.NetworkConfig] in
theorem topology_congr {lm : KernelLinkMap} {s t : TraceStates}
    (same : ∀ j ≤ k, s j = t j) (h : Transport.initialTopology lm s k) :
    Transport.initialTopology lm t k := by
  have orig : ∀ i : Fin 16, Transport.original lm s k i → Transport.original lm t k i := by
    intro i ⟨small,start,le,first,keep⟩
    refine ⟨small,start,le,⟨?_,fun j lt => ?_⟩,fun j lo hi => ?_⟩
    · rw [← same start le]; exact first.1
    · rw [← same j (by omega)]; exact first.2 j lt
    · rw [← same j hi]; exact keep j lo hi
  have now := same k (Nat.le_refl k)
  obtain ⟨⟨o0,act,cur⟩,page,roles,fds,pipes,files⟩ := h
  refine ⟨⟨orig 0 o0,?_,?_⟩,?_,?_,?_,?_,?_⟩
  · unfold Transport.active; rw [← now]; exact act
  · rw [← now]; exact cur
  · rw [← now]; exact page
  · intro i
    have r := roles i
    split
    · rename_i small
      simp only [small, ↓reduceIte] at r
      refine ⟨orig i r.1,?_⟩
      rw [← now]; exact r.2
    · rename_i small
      simp only [small, ↓reduceIte] at r
      rw [← now]; exact r
  · rw [← now]; exact fds
  · rw [← now]; exact pipes
  · rw [← now]; exact files

theorem chosen (boot : Booted pin w e b) (first : FirstUser (traceWith e sig b) k) :
    Kernel.Proofs.Checked.FirstUser (Checked.Execution.traceWith e sig b) k ∧
    Chosen FirstStop w e sig b k (Checked.Execution.traceWith e sig b k) ∧
    ∀ j ≤ k, traceWith e sig b j = Checked.Execution.traceWith e sig b j := by
  have sim := replay (sig := sig) boot
  have cov := first.covered
  have same : ∀ j ≤ k, traceWith e sig b j = Checked.Execution.traceWith e sig b j :=
    fun _ le => sim.state (cov.mono le)
  have cfirst : Kernel.Proofs.Checked.FirstUser (Checked.Execution.traceWith e sig b) k := by
    refine ⟨?_,fun j lt => ?_⟩
    · rw [← same k (Nat.le_refl k)]; exact first.1
    · rw [← same j (Nat.le_of_lt lt)]; exact first.2 j lt
  have start : Assembly.Startup FirstStop w e sig b := (adminStartup boot (adminPath boot sig)).toPrefix
  obtain ⟨l,_,hi,exit,_,_,checks⟩ :=
    start.traceBound (b₀ := b) rfl Checked.Execution.covered_zero (Nat.zero_le (k+1))
  rcases Nat.lt_or_eq_of_le hi with early | rfl
  · have done := exit.resolve_left (Nat.ne_of_lt early)
    have user := done.1.cpu.ready.slot.user.cpl
    have ge : k ≤ l := Nat.le_of_not_lt fun lt => cfirst.2 l lt user
    have eq : l = k := by omega
    subst eq
    exact ⟨cfirst,done,same⟩
  · have kernel := (checks k (Nat.zero_le _) (Nat.lt_succ_self _)).2.kernel
    have bad := kernel.symm.trans cfirst.1
    contradiction

theorem topology (boot : Booted pin w e b) (first : FirstUser (traceWith e sig b) k) :
    Transport.initialTopology ProcessView.link (traceWith e sig b) k := by
  obtain ⟨_,done,same⟩ := chosen boot first
  exact topology_congr (fun j le => (same j le).symm) done.2.first.topology

theorem firstUser (boot : Booted pin w e b) (first : FirstUser (traceWith e sig b) k) :
    ProcessView.User (traceWith e sig b) k 0 :=
  ⟨first.1,(topology boot first).1.2.1⟩

end Kernel.Proofs.Direct.ProcessLaunch
