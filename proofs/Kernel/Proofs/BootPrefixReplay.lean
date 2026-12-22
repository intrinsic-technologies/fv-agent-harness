import Kernel.Proofs.BootBook
import Kernel.Proofs.BootResume
import Kernel.Proofs.NmiTracked

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.BootPair
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.GrubBoot (Suffix)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

variable {w : InitialWorld} {s : GrubBoot.State} {source tail : PlatformEnv}
  {start model x y z : PlatformState} {sig : SignalSchedule} {i j k n : Nat} {o : StepObs}

theorem Context.checkedRetirement
    (h : Context w s source tail start model sig (fun _ _ _ => True) k x y)
    (check : ReplayCheck w tail (raiseSignal (sig k) y)) :
    ∃ u v, Retirement w s start.cpu.external source tail sig (fun _ _ _ => True) k x y u v := by
  cases check with
  | issue proof =>
    obtain ⟨op,site,guard⟩ := proof.site
    exact h.issueRetirement proof.boundary.toCpuBoundary proof.clear site
      site.trace guard (fun _ _ _ _ _ => trivial)
  | enter ready ctx pending => exact ⟨_,_,h.enterRetirement ready ctx pending trivial⟩
  | leave paused => exact ⟨_,_,h.leaveRetirement paused h.boot.2.1 trivial⟩

theorem Context.replay (h : Context w s source tail start model sig (fun _ _ _ => True) k x y)
    (check : ReplayCheck w tail (raiseSignal (sig k) y)) :
    Context w s source tail start model sig (fun _ _ _ => True) (k+1)
      (traceWith source sig start (k+1)) (traceWith tail sig model (k+1)) ∧
    Effects w source tail start model sig k := by
  obtain ⟨_,_,ret⟩ := h.checkedRetirement check
  exact h.advance ret

structure PrefixReplay (w : InitialWorld) (s : GrubBoot.State) (source tail : PlatformEnv)
    (start model : PlatformState) (sig : SignalSchedule) (n : Nat) : Prop where
  path : Nmi.Path w tail sig model n
  context : ∀ k ≤ n, Context w s source tail start model sig (fun _ _ _ => True) k
    (traceWith source sig start k) (traceWith tail sig model k)
  effects : ∀ k < n, Effects w source tail start model sig k

theorem PrefixReplay.matched (h : PrefixReplay w s source tail start model sig n) (le : k ≤ n) :
    MatchedBoundary source start tail model sig k := by
  have ctx := h.context k le
  have path := Nmi.cold (Nmi.subpath h.path le)
  refine ⟨ctx.modelCovered,iff_of_false ?_ (path.noGap ctx.boot)⟩
  intro gap
  have same : (traceWith source sig start k).cpu.CPL = (traceWith tail sig model k).cpu.CPL :=
    congrArg (·.CPL) ctx.rel.cpu
  rw [gap_at_user gap,path.ring ctx.boot] at same
  contradiction

theorem PrefixReplay.reads (h : PrefixReplay w s source tail start model sig n) (lt : k < n) :
    CpuNoMmioReads w source (steppedWith source sig start k) :=
  (h.effects k lt).2.2 (Nmi.atStep h.path lt).cold.noMmio

end Kernel.Proofs.Direct.BootPair
