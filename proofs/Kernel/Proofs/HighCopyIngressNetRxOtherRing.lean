import Kernel.Proofs.AssemblyRxSeed
import Kernel.Proofs.AssemblyVisitInvariant
import Kernel.Proofs.IngressRunMaskPlan
import Kernel.Proofs.MacLogState

namespace Kernel.Proofs.Direct.RunIngress.RxCopy
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Proofs.Checked.Ena
set_option autoImplicit false

variable {e : PlatformEnv} {sig : SignalSchedule} {b y z : PlatformState} {v h : Nat}
  {live : List RxCompletion} {o : StepObs}

theorem runningTick (run : RunService.Running e sig b v h live y)
    (tick : RingTick e sig b v y z o) :
    ∃ h' live', RunService.Running e sig b (v+1) h' live' z := by
  obtain ⟨edge,safe | rep⟩ := tick
  · obtain ⟨_,run2⟩ := (run.edge edge safe).1
    exact ⟨_,_,run2⟩
  · obtain ⟨t,_,_,_,_,bus,rfl,store,word,desc,run'⟩ := rep
    obtain ⟨_,run2⟩ := run'.repost bus store word desc
    exact ⟨_,_,run2⟩

theorem runningSpan {s0 k : Nat} {x0 x : PlatformState} {h0 : Nat} {live0 : List RxCompletion}
    (path : Span e sig (RingTick e sig b) s0 x0 k x)
    (run : RunService.Running e sig b s0 h0 live0 x0) :
    ∃ h live, RunService.Running e sig b k h live x := by
  induction path with
  | zero => exact ⟨_,_,run⟩
  | snoc _ _ tick ih =>
    obtain ⟨h1,live1,run1⟩ := ih
    exact runningTick run1 tick

end Kernel.Proofs.Direct.RunIngress.RxCopy

namespace Kernel.Proofs.Direct.RunService
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Proofs.Checked.Ena Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
set_option autoImplicit false

variable {e : PlatformEnv} {sig : SignalSchedule} {b x : PlatformState} {k : Nat}

theorem PostedRing.running (src : PostedRing e sig b k x) : ∃ h live, Running e sig b k h live x := by
  obtain ⟨_,_,_,_,run,_,path⟩ := src.ringFrom
  exact RunIngress.RxCopy.runningSpan path run

end Kernel.Proofs.Direct.RunService

namespace Kernel.Proofs.Direct.RunIngress
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Layout
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {rx : Rx}
  {b x y : PlatformState} {i : Nat}

variable [Kernel.Proofs.NetworkConfig]

omit [Kernel.Proofs.NetworkConfig] in
theorem flagPublic (j : Fin 4) : ¬ Excluded (MacLog.flagAddr j) := by
  have fa : (MacLog.flagAddr j).toNat = 0x62a9d8 + j.val := by
    change (BitVec.ofNat 64 0x62a9d8 + BitVec.ofNat 64 j.val).toNat = _
    rw [← BitVec.ofNat_add,addr_nat (by omega)]
  have hj := j.isLt
  rintro (⟨dma,_⟩ | ⟨stack,lo⟩ | ⟨lo,_,_⟩)
  · have d : 0x1600000 ≤ (MacLog.flagAddr j).toNat ∧ (MacLog.flagAddr j).toNat < 0x1a00000 := dma
    omega
  · have l : 0x1209000 - 40 ≤ (MacLog.flagAddr j).toNat := lo
    omega
  · have l : 0x1605000 ≤ (MacLog.flagAddr j).toNat := lo
    omega

theorem Context.otherRunning {I : Invariant} {J : Strengthening}
    (ctx : Context I J w e rx sig b i x y)
    (vis : NetRun.DenialVisit.VisitInvariant w (withRx e rx) sig b i y)
    (up : ¬ Tx.nicOffline KernelLinkMap.pinned x) :
    ∃ h live, RunService.Running (withRx e rx) sig b i h live y := by
  have same : ramReadU32 y.cpu.external MacLog.flag = ramReadU32 x.cpu.external MacLog.flag :=
    MacLog.flag_frame fun j => (ctx.pair.ram.1 _ (flagPublic j)).symm
  have up' : ¬ Tx.nicOffline KernelLinkMap.pinned y := fun off => up (same.symm.trans off)
  exact (vis.posted up').1.running

end Kernel.Proofs.Direct.RunIngress
