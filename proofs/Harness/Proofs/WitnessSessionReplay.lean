import Harness.Proofs.WitnessSession

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 16384
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.Witness

open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Execution
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions Kernel.Spec.Statement Harness.Spec.Runtime
open Device Disclosure Low

variable {r : KernelRun} {k n : Nat} {q : Report}

theorem replay (kernel : Kernel) (cov : r.Covered n) :
    ∃ q : Report, q.Fits r n ∧ ∀ ps : List Pulse, ps.length = n →
      Tracks (driver r q) r 0 (driver r q).init ps ∧
      (driver r q).render ps = observations r n := by
  obtain ⟨x,fit⟩ := reporting kernel r n cov
  refine ⟨x,fit,?_⟩
  intro ps len
  subst n
  have table : Script (driver r x) r (fun _ => False) 0 (driver r x).init ps :=
    script kernel _ ps rfl (startSync rfl) (by rw [Nat.zero_add]; exact cov)
  have steps := table.tracks kernel (fun _ bad => bad.elim) rfl
    (by rw [Nat.zero_add]; exact fit) (startSync rfl) (by rw [Nat.zero_add]; exact cov)
  exact ⟨steps,steps.all rfl rfl (fun i lt => stepOK kernel r i (cov.mono lt)) fit⟩

private theorem entry_pc {w : Kernel.Spec.World.InitialWorld} {e : PlatformEnv}
    {a : KernelArtifact} {b : PlatformState} {m : Ram} (h : bootStateWithRam a w e m = some b) :
    b.cpu.RIP = a.kernelEntryRip ∧ b.cpu.CPL = 0 := by
  unfold bootStateWithRam at h
  split at h
  · contradiction
  split at h
  · contradiction
  cases h
  exact ⟨rfl,rfl⟩

theorem start_pc (r : KernelRun) :
    (r.state 0).cpu.RIP = 0x208000 ∧ (r.state 0).cpu.CPL = 0 :=
  entry_pc (a := large) (w := r.world) (e := r.env) (b := r.initial)
    (m := Device.Boot.backing r.world.layout r.world.bootHandoff.byte) r.boot.2.2

end JobChannel.HTTPS.Agent.Witness
