import Kernel.Proofs.BootPairDevice

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.BootPair
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.GrubBoot (Suffix Joins)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

variable {w : InitialWorld} {source tail : PlatformEnv} {s : GrubBoot.State} {original : Ram}
  {x y model : PlatformState} {u v : BusCpu} {dev : BootNic} {sig : SignalSchedule} {k : Nat}

variable {start : PlatformState} {J : Relation}

structure Context (w : InitialWorld) (s : GrubBoot.State) (source tail : PlatformEnv)
    (start model : PlatformState) (sig : SignalSchedule) (J : Relation)
    (k : Nat) (x y : PlatformState) : Prop where
  suffix : Suffix source tail s
  boot : Booted pin w tail model
  covered : CoveredPrefix source sig start k
  modelCovered : CoveredPrefix tail sig model k
  left : traceWith source sig start k = x
  right : traceWith tail sig model k = y
  rel : Rel w s start.cpu.external x y
  extra : J k x y
  cfg : y.nic.cfg = model.nic.cfg
  index : y.stepNum = k
  clock : y.tsc = tail.clock.sample k

theorem Context.init (suffix : Suffix source tail s) (boot : Booted pin w tail model)
    (initial : Rel w s start.cpu.external start model) (extra : J 0 start model) :
    Context w s source tail start model sig J 0 start model :=
  ⟨suffix,boot,covered_zero,covered_zero,rfl,rfl,initial,extra,rfl,
    (entry boot).step,(entry boot).ticks⟩

theorem Context.raised (h : Context w s source tail start model sig J k x y) :
    steppedWith source sig start k = raiseSignal (sig k) x ∧
    steppedWith tail sig model k = raiseSignal (sig k) y :=
  ⟨congrArg (raiseSignal (sig k)) h.left,congrArg (raiseSignal (sig k)) h.right⟩

theorem Context.config (h : Context w s source tail start model sig J k x y) :
    (raiseSignal (sig k) x).nic.cfg.dma = c6iMetalLayout.nicDma ∧
    (raiseSignal (sig k) x).nic.cfg.mmioBase = w.nicMmioBase := by
  rw [(raised_fields (sig k) x).1,h.rel.nic,h.cfg]
  exact ⟨(entry h.boot).dma,(entry h.boot).bar⟩

structure Retirement (w : InitialWorld) (s : GrubBoot.State) (original : Ram)
    (source tail : PlatformEnv) (sig : SignalSchedule) (J : Relation)
    (k : Nat) (x y : PlatformState) (u v : BusCpu) : Prop where
  left : BusStep source (raiseSignal (sig k) x) u
  right : BusStep tail (raiseSignal (sig k) y) v
  bus : BusPair w s original u v
  mmio : CpuNoMmioReads w tail (raiseSignal (sig k) y) →
    CpuNoMmioReads w source (raiseSignal (sig k) x)
  extra : J (k+1) (complete source (raiseSignal (sig k) x) u).1
    (complete tail (raiseSignal (sig k) y) v).1

def Effects (w : InitialWorld) (source tail : PlatformEnv) (start model : PlatformState)
    (sig : SignalSchedule) (k : Nat) : Prop :=
  obsWith source sig start k = obsWith tail sig model k ∧
    storesAt source (steppedWith source sig start k) = storesAt tail (steppedWith tail sig model k) ∧
    (CpuNoMmioReads w tail (steppedWith tail sig model k) →
      CpuNoMmioReads w source (steppedWith source sig start k))

theorem Context.advance (h : Context w s source tail start model sig J k x y)
    (ret : Retirement w s start.cpu.external source tail sig J k x y u v) :
    Context w s source tail start model sig J (k+1)
      (traceWith source sig start (k+1)) (traceWith tail sig model (k+1)) ∧
    Effects w source tail start model sig k := by
  have left : Edge source sig k x _ _ := ret.left.retire
  have right : Edge tail sig k y _ _ := ret.right.retire
  obtain ⟨lc,lx,lo⟩ := left.actual h.left h.covered
  obtain ⟨rc,ry,ro⟩ := right.actual h.right h.modelCovered
  obtain ⟨idx,clk⟩ := right.clock h.index h.clock
  obtain ⟨dma,bar⟩ := h.config
  obtain ⟨rel,obs⟩ := (h.rel.raise (sig k)).complete h.suffix ret.bus dma bar
  constructor
  · rw [lx,ry]
    exact ⟨h.suffix,h.boot,lc,rc,lx,ry,rel,ret.extra,right.timing.2.2.1.trans h.cfg,idx,clk⟩
  · unfold Effects
    rw [h.raised.1,h.raised.2,lo,ro,ret.left.stores,ret.right.stores]
    exact ⟨obs,congrArg List.reverse ret.bus.stores,ret.mmio⟩

structure Local (w : InitialWorld) (s : GrubBoot.State) (source tail : PlatformEnv)
    (start model : PlatformState) (sig : SignalSchedule) (J : Relation) : Prop where
  init : J 0 start model
  gap : ∀ {k x y}, Context w s source tail start model sig J k x y →
    (UserGap source (raiseSignal (sig k) x) ↔ UserGap tail (raiseSignal (sig k) y))
  step : ∀ {k x y}, Context w s source tail start model sig J k x y →
    CoveredPrefix source sig start (k+1) → CoveredPrefix tail sig model (k+1) →
    ∃ u v, Retirement w s start.cpu.external source tail sig J k x y u v

theorem Local.matched (rule : Local w s source tail start model sig J)
    (h : Context w s source tail start model sig J k x y) :
    MatchedBoundary source start tail model sig k := by
  refine ⟨h.modelCovered,?_⟩
  rw [h.raised.1,h.raised.2]
  exact rule.gap h

theorem Local.advance (rule : Local w s source tail start model sig J)
    (h : Context w s source tail start model sig J k x y)
    (cov : CoveredPrefix source sig start (k+1)) :
    Context w s source tail start model sig J (k+1)
      (traceWith source sig start (k+1)) (traceWith tail sig model (k+1)) ∧
    Effects w source tail start model sig k := by
  have next : CoveredPrefix tail sig model (k+1) :=
    covered_succ_iff.mpr ⟨h.modelCovered,
      fun gap => cov k (Nat.lt_succ_self _) ((rule.matched h).2.mpr gap)⟩
  obtain ⟨_,_,ret⟩ := rule.step h cov next
  exact h.advance ret

end Kernel.Proofs.Direct.BootPair
