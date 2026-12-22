import Kernel.Proofs.BootBook
import Kernel.Proofs.BootResume
import Kernel.Proofs.BootPair

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.BootPair

open X86 X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.GrubBoot (Suffix)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {w : InitialWorld} {source tail : PlatformEnv} {s : GrubBoot.State}
  {start model x y : PlatformState} {sig : SignalSchedule} {k : Nat}
  {original : Ram} {J : Relation} {pc : Addr} {op : Form}

def Attempt (w : InitialWorld) (s : GrubBoot.State) (original : Ram)
    (source tail : PlatformEnv) (x y : PlatformState) : Prop :=
  (UserGap source x ∧ UserGap tail y) ∨
  ∃ u v, BusStep source x u ∧ BusStep tail y v ∧ BusPair w s original u v ∧
    (CpuNoMmioReads w tail y → CpuNoMmioReads w source x)

omit [Kernel.Proofs.NetworkConfig] in
theorem Attempt.gap (a : Attempt w s original source tail x y) :
    UserGap source x ↔ UserGap tail y := by
  rcases a with ⟨left,right⟩ | ⟨_,_,left,right,_⟩
  · exact iff_of_true left right
  · exact iff_of_false (RunSecurity.noGap left) (RunSecurity.noGap right)

def ModelReplay (w : InitialWorld) (tail : PlatformEnv) (sig : SignalSchedule)
    (k : Nat) (y : PlatformState) : Prop :=
  ∀ {s source start model J x}, Context w s source tail start model sig J k x y →
    Attempt w s start.cpu.external source tail (raiseSignal (sig k) x) (raiseSignal (sig k) y)

omit [Kernel.Proofs.NetworkConfig] in
theorem Rel.inputSuffix (h : Rel w s original x y) (suffix : Suffix source tail s) :
    input source x = {input tail y with
      traceEventsRev := (input tail y).traceEventsRev ++ s.cpu.traceEventsRev
      external := {(input tail y).external with ram := x.cpu.external}} := by
  unfold input
  rw [h.status suffix]
  unfold busOf
  rw [← h.trace]
  exact congrArg (fun cpu : X86.State Ram =>
    {cpu with external := Uart.Bus.mk x.cpu.external (tail.uartStatus y.stepNum) [] []}) h.cpu

def Tagged [Bindings] (v : BusCpu) : Prop :=
  ∃ msg t, X86.Machine.step v = some (.failed (.externalFailure msg) t) ∧
    msg.startsWith "unimplemented feature: " = true

omit [Kernel.Proofs.NetworkConfig] in
theorem Rel.tagged (h : Rel w s original x y) (suffix : Suffix source tail s)
    (user : y.cpu.CPL = 3) (cs : y.cpu.CS.selector.extractLsb' 0 2 = 3)
    (tag : letI : Bindings := bindAt tail y
           ∀ (m : Ram) (older : Events), AgreeOn (DeclaredMemory Kernel.Spec.PinnedKernel.pinnedKernel w) m y.cpu.external →
             Tagged {input tail y with
               traceEventsRev := (input tail y).traceEventsRev ++ older
               external := {(input tail y).external with ram := m}}) :
    Attempt w s original source tail x y := by
  left
  constructor
  · apply (userGap_iff_raw source x).mpr
    refine ⟨Eq.trans (congrArg (·.CPL) h.cpu) user,?_,?_⟩
    · exact Eq.trans (congrArg (fun z => z.CS.selector.extractLsb' 0 2) h.cpu) cs
    · change @Tagged (mkStepBindings source.staticBindings x.tsc) (input source x)
      rw [h.bindings suffix,h.inputSuffix suffix]
      exact tag _ _ h.mem
  · apply (userGap_iff_raw tail y).mpr
    refine ⟨user,cs,?_⟩
    have g := tag y.cpu.external [] (fun _ _ => rfl)
    rw [List.append_nil] at g
    exact g

theorem ModelReplay.site (ready : CpuBoundary w tail y)
    (clear : ¬ Resume.Pending (raiseSignal (sig k) y))
    (site : Site pc op) (ip : y.cpu.RIP = pc) (guard : op.guard (view y)) :
    ModelReplay w tail sig k y := by
  intro s source start model J x h
  have eq := view_raise (sig k) y
  have atSite : (raiseSignal (sig k) y).cpu.RIP = pc := (congrArg View.pc eq).trans ip
  obtain ⟨u,v,left,right,pair,mmio⟩ :=
    h.issue (ready.raise _) clear (atSite.symm ▸ site) site.trace (eq.symm ▸ guard)
  exact .inr ⟨u,v,left,right,pair,fun _ => mmio⟩

theorem ModelReplay.deliver (ready : CpuBoundary w tail y)
    (ctx : Nmi.ContextAt tail y) (go : Resume.Pending (raiseSignal (sig k) y)) :
    ModelReplay w tail sig k y := by
  intro s source start model J x h
  obtain ⟨u,left,right,pair,mmio⟩ := h.enter (ready.raise _) (Nmi.Context.raise ctx _) go
  exact .inr ⟨u,_,left,right,pair,fun _ => mmio⟩

theorem ModelReplay.restore {prev : X86.State Ram}
    (paused : Nmi.Paused tail prev (input tail y)) : ModelReplay w tail sig k y := by
  intro s source start model J x h
  obtain ⟨u,left,right,pair,mmio⟩ := h.leave (paused.raise _) h.boot.2.1
  exact .inr ⟨u,_,left,right,pair,fun _ => mmio⟩

theorem localOfReplay
    (replay : ∀ k, CoveredPrefix tail sig model k →
      ModelReplay w tail sig k (traceWith tail sig model k)) :
    Local w s source tail start model sig (fun _ _ _ => True) := by
  refine ⟨trivial,?_,?_⟩
  · intro k x y h
    have r : ModelReplay w tail sig k (traceWith tail sig model k) := replay k h.modelCovered
    rw [h.right] at r
    exact (r h).gap
  · intro k x y h cov _
    have r : ModelReplay w tail sig k (traceWith tail sig model k) := replay k h.modelCovered
    rw [h.right] at r
    rcases r h with ⟨gap,_⟩ | ⟨u,v,left,right,pair,mmio⟩
    · rw [← h.raised.1] at gap
      exact (cov k (Nat.lt_succ_self _) gap).elim
    · exact ⟨u,v,left,right,pair,mmio,trivial⟩

theorem rulesOfReplay
    (replay : ∀ sig k, CoveredPrefix tail sig model k →
      ModelReplay w tail sig k (traceWith tail sig model k)) :
    Rules w s source tail start model :=
  fun signals => ⟨_,localOfReplay (replay (shiftSchedule s.index signals))⟩

end Kernel.Proofs.Direct.BootPair
