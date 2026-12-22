import Harness.Proofs.PublicDriverExecution

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
namespace JobChannel.HTTPS.Agent.Device
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World Kernel.Spec.Layout
open Harness.Spec.Runtime Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution Kernel.Spec.Guarantees Kernel.Spec.Statement

open Kernel.Spec.PacketFilter
variable {s t : PlatformState} {b : Bus} {r : KernelRun} {n : Nat}
  {e : PlatformEnv} {o : StepObs} {x : BitVec 64}

theorem cfg_fixed (r : KernelRun) (n : Nat) :
    (r.state n).nic.cfg = Boot.card r.world.deviceMac :=
  (nicCfg_invariant r n).trans (congrArg NicState.cfg (Boot.launch r).nic)

theorem actual (_kernel : Kernel) (r : KernelRun) (n : Nat) :
    ∃ b, Attached (r.state n) b ∧ b.cfg = Boot.card r.world.deviceMac := by
  let s := r.state n
  exact ⟨⟨s.nic.cfg, s.nic.dev, s.stepNum, s.rxCursor, Nic.mask s.nic.cfg s.cpu.external⟩,
    ⟨rfl, rfl, rfl, rfl⟩, cfg_fixed r n⟩

theorem raised_ram (r : KernelRun) (n : Nat) :
    (before r n).cpu.external = (r.state n).cpu.external := by
  rw [before_eq]
  cases r.signals n with
  | none => rfl
  | some sig => cases sig <;> rfl

theorem cpuNext {v : X86.State Ram}
    (cpu : (processor r.env (before r n)).1 = some (.next v)) :
    Platform.step r.env (before r n) = .next (r.state (n + 1)) (r.obs n) := by
  apply r.next
  change RetiresAt r.env (before r n)
  unfold RetiresAt Platform.step
  unfold processor at cpu
  dsimp only
  rw [cpu]
  exact ⟨_, _, rfl⟩

private theorem retire_eq {e : PlatformEnv} {b : PlatformState} {v : X86.State Ram}
    {rd : List PortReadEvent} {wr : List PortWriteEvent} {log : List Uart.Write}
    {t : PlatformState} {o : StepObs}
    (h : retire e b v rd wr log = .next t o) :
    t.cpu.external =
      (Ena.deliverAsyncRx b.nic.cfg
        (Ena.applyBar0Writes b.nic.cfg b.nic.dev v.external (e.nicInput b.stepNum)).nic
        (Ena.applyBar0Writes b.nic.cfg b.nic.dev v.external (e.nicInput b.stepNum)).ram
        (e.rxFrames b.stepNum) (e.nicInput b.stepNum)).ram ∧
    o.deviceJournal =
      Ena.deviceJournal b.nic.cfg b.nic.dev v.external (e.rxFrames b.stepNum) (e.nicInput b.stepNum) := by
  unfold retire Platform.deviceJournal at h
  cases h
  exact ⟨rfl, rfl⟩

theorem outside (kernel : Kernel) (cov : r.Covered n) {v : X86.State Ram}
    (cpu : (processor r.env (before r n)).1 = some (.next v))
    (off : ¬(Boot.card r.world.deviceMac).writable x) :
    (r.state (n + 1)).cpu.external[x]? = v.external[x]? := by
  have step := cpuNext cpu
  have cov1 : r.Covered (n + 1) :=
    covered_succ_iff.mpr ⟨cov, fun gap => gap.not_retires ⟨_, _, step⟩⟩
  have hwrites := kernel.confinement.device.writes _ _ _ _ r.boot n cov1
  have hstep := step
  unfold Platform.step at hstep
  unfold processor at cpu
  dsimp only at hstep
  rw [cpu] at hstep
  obtain ⟨hram, hjour⟩ := retire_eq hstep
  rw [hram, Ena.deviceJournal_replays]
  apply Ena.replayWrites_untouched
  intro w hw haddr
  have hnic : NicMemory large r.world w.addr := (hwrites w (hjour.symm ▸ hw)).1
  have hwr : (before r n).nic.cfg.writable w.addr := (nicCfg_before_writable r n w.addr).mpr hnic
  have hcfg : (before r n).nic.cfg = Boot.card r.world.deviceMac := by
    have hr : (before r n).nic.cfg = (r.state n).nic.cfg := by
      rw [before_eq]; rcases r.signals n with _ | (_ | _) <;> rfl
    exact hr.trans (cfg_fixed r n)
  rw [hcfg, haddr] at hwr
  exact off hwr

theorem ordinary (kernel : Kernel) (cov : r.Covered n) {v : X86.State Ram}
    (cpu : (processor r.env (before r n)).1 = some (.next v))
    (lo : x.toNat < 0x1600000) :
    (r.state (n + 1)).cpu.external[x]? = v.external[x]? :=
  outside kernel cov cpu (fun hit => Nat.not_le_of_gt lo (Boot.siteBounds hit).1)

end JobChannel.HTTPS.Agent.Device
