import Kernel.Proofs.LoaderBoundaryColdLogged
import Kernel.Proofs.ConsoleRunCheckedCall
import Kernel.Proofs.ConsoleRunScrubCaller
import Kernel.Proofs.IngressRunStartupHorizon
import Kernel.Proofs.IngressRunMacPrefix

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunIngress
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 320000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {rx : Rx}
  {b x y z : PlatformState} {k : Nat} {I : Invariant} {o : StepObs}
  {t u v : BusCpu} {eff : Effect}

omit [Kernel.Proofs.NetworkConfig] in
theorem loaderPublic (p : Addr) (hp : LoaderBoundary.Footprint p) : ¬ Excluded p := by
  rcases hp with support | area
  · exact support_public p support
  intro hit
  unfold RoleLoader.Area at area
  rcases UserRun.excluded_cases hit with dma | frame
  · change 0x1600000 ≤ p.toNat ∧ p.toNat < 0x1a00000 at dma
    omega
  change 0x1208fd8 ≤ p.toNat ∧ p.toNat < 0x1209000 at frame
  omega

theorem Context.loaderEffects (ctx : Context I FilterControl w e rx sig b k x y)
    (pre : PrivateBacked x.cpu.external)
    (hit : LoaderBoundary.Issued e (raiseSignal (sig k) x) v eff)
    (left : BusStep e (raiseSignal (sig k) x) t)
    (right : BusStep (withRx e rx) (raiseSignal (sig k) y) u) :
    Effects FilterControl w e rx sig b k x y t u := by
  apply ctx.splitFilter left right
  intro normal
  have same : CpuEq x y := normal.elim And.left And.left
  have eq := RunSecurity.bus_unique hit.uniform.1 left
  subst v
  have keep : Frame Excluded x.cpu.external t.external.ram := by
    have fr := hit.frame
    rw [(raised_fields (sig k) x).2.2.2.2.1] at fr
    exact fr.mono fun p hp loc => loaderPublic p (.inputs (.inl loc.input)) hp
  have replay : PublicIssue e (raiseSignal (sig k) x) t :=
    fun st agree => hit.uniform.2 st loaderPublic agree
  have twin := ctx.pair.twinOfReplay same keep right replay
  apply ctx.cpuTwin same left right twin (pre.frame keep)
  rcases normal with together | ⟨_,free⟩
  · exact .inl (ctx.together together left right twin)
  refine .inr (.inl ⟨twin.cpuEq e rx (sig k),?_⟩)
  have fixed := congrArg (fun q => q.Event_Blocked.NMI_BLOCKED) hit.raw.fixed
  have flags := (raised_fields (sig k) x).2.2.2.2.2.2.2.2.1
  exact fixed.trans ((congrArg (·.NMI_BLOCKED) flags).trans free)

theorem Context.loaderTick (ctx : Context I FilterControl w e rx sig b k x y)
    (pre : PrivateBacked x.cpu.external) (edge : Edge e sig k x z o)
    (step : LoaderBoundary.ColdEvidence w e sig k x z o) :
    x.cpu.CPL = 0 ∧ PrivateBacked z.cpu.external ∧ AtTick w e rx sig b k x y := by
  have ring : x.cpu.CPL = 0 := (step.step ctx.left.initial.1).1.1.1.priv
  have back : PrivateBacked z.cpu.external := by
    rcases step.1.1.1.2 with (⟨_,_,issue⟩ | pause) | high
    · exact fun p hp => SlotModel.HighCert.replayPresent edge
        (MacLog.Replays.realizes issue.uniform.1 issue.raw) p (pre p hp)
    · exact quietBacked pause.quiet pre edge
    exact fun p hp => SlotModel.HighCert.replayPresent edge high.replays p (pre p hp)
  refine ⟨ring,back,?_,?_⟩
  · intro user
    rw [ring] at user
    contradiction
  intro t u left right
  rcases step.1.1.1.2 with (⟨_,_,issue⟩ | pause) | high
  · exact ctx.loaderEffects pre issue left right
  · exact ctx.quietEffects pre pause.quiet left right
  cases high with
  | issue wit => exact ctx.bootMemoryEffects pre wit Copy.Agree.low left right
  | enter ready trip => exact ctx.quietEffects pre (.enter ready.toReady trip) left right
  | leave _ trip => exact ctx.quietEffects pre (.leave trip) left right

end Kernel.Proofs.Direct.RunIngress
