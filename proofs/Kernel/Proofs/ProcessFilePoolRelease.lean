import Kernel.Proofs.ProcessFilePoolReleaseSpec
import Kernel.Proofs.ProcessFilePoolSchedule

namespace Kernel.Proofs.Direct.ProcessFilePool

open Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open ProcessView.Files (File Inode generation)
set_option autoImplicit false

variable {s : TraceStates} {i j k : Nat} {x y : PlatformState} {u : Inode}

theorem Present.prior (live : Present y u)
    (eq : generation y.cpu.external u = generation x.cpu.external u) : Present x u :=
  live.imp_right fun nz z => nz (eq.trans z)

theorem WhileLive.surviving (keep : WhileLive s i j) : Surviving s i j := by
  intro live fd o u held
  have saved := keep live held
  exact ⟨fun _ lo hi => (saved _ lo hi).1,fun _ => saved⟩

theorem Surviving.ofRelease (desc : Descriptions s i j) (gen : Generations s i j) :
    Surviving s i j := by
  intro _ fd o u held
  exact ⟨desc held,fun active l lo hi => ⟨desc held l lo hi,gen u active l lo hi⟩⟩

theorem Surviving.trans (ij : i ≤ j) (jk : j ≤ k)
    (a : Surviving s i j) (c : Surviving s j k) : Surviving s i k := by
  intro live fd o u held
  obtain ⟨early,pre⟩ := a (fun r lo hi => live r lo (Nat.le_trans hi jk)) held
  obtain ⟨late,post⟩ := c (fun r lo hi => live r (Nat.le_trans ij lo) hi)
    (early j ij (Nat.le_refl j))
  constructor
  · intro l lo hi
    exact (Nat.le_total l j).elim (early l lo) (fun h => late l h hi)
  intro active
  have tail := post active
  have mid := active.prior (tail k jk (Nat.le_refl k)).2
  exact (pre mid).trans tail ij

theorem Surviving.finish (ij : i ≤ j) (endLive : Occupied (s j))
    (step : Surviving s i j) : WhileLive s i j := by
  intro alive fd o u held
  obtain ⟨files,kept⟩ := step alive held
  exact kept (endLive (files j ij (Nat.le_refl j)))

end Kernel.Proofs.Direct.ProcessFilePool
