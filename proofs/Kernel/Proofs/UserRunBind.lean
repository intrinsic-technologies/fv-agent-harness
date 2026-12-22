import Kernel.Proofs.UserRunCheck
import Kernel.Proofs.IngressRunUser
import Kernel.Proofs.RunMacEarly

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.UserRun
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Checked.Execution Kernel.Spec.PageTable RunSecurity
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {I : Invariant} {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {k : Nat} {b c y : PlatformState} {i : Fin 16} {t : BusCpu}

omit [Kernel.Proofs.NetworkConfig] in
theorem Source.mappings (src : Source i c) : ∀ j, userMappingsConfined c j :=
  fun j => SlotMap.Holds.confined (s := c) (src.slot.image.slots j).holds

theorem Checked.mmio (h : Checked w e sig b k c i) (hw : valid w)
    (step : BusStep e (raiseSignal (sig k) c) t) :
    CpuNoMmioReads w e (raiseSignal (sig k) c) :=
  h.attempt.noMmio hw step

omit [Kernel.Proofs.NetworkConfig] in
theorem StoreBound.mac (h : StoreBound i e c) (hw : valid w) :
    RunMac.Skip (storesAt e c) := by
  have slot : ∀ j : Fin 6, c6iMetalLayout.kernelCode.contains (MacLog.addr j) := by decide
  have flag : ∀ j : Fin 4, c6iMetalLayout.kernelCode.contains (MacLog.flagAddr j) := by decide
  exact ⟨fun j _ hit => h.excludes hit (stable_away hw (.inl (slot j))).1,
    fun j _ hit => h.excludes hit (stable_away hw (.inl (flag j))).1⟩

open RunIngress in
theorem Checked.ingress {rx : Rx} {J : Strengthening} (h : Checked w e sig b k c i)
    (ctx : Context I (Stage (RunIngress.Outside J)) w e rx sig b k c y)
    (pre : PrivateBacked c.cpu.external) :
    (retiredMemory e (raiseSignal (sig k) c)).isSome =
      (retiredMemory (withRx e rx) (raiseSignal (sig k) y)).isSome ∧
      ∀ t u, BusStep e (raiseSignal (sig k) c) t →
        BusStep (withRx e rx) (raiseSignal (sig k) y) u →
        Effects (Stage (RunIngress.Outside J)) w e rx sig b k c y t u :=
  ctx.userStep h.source.slot pre h.attempt h.kind

end Kernel.Proofs.Direct.UserRun
