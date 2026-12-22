import Kernel.Proofs.BootPairContext
import Kernel.Proofs.NmiLeave

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.BootPair
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Machine.Hardware X86.Runtime.Syntax

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

variable {w : InitialWorld} {s : GrubBoot.State} {source tail : PlatformEnv}
variable {start model : PlatformState} {sig : SignalSchedule} {J : Relation}
variable {k : Nat} {x y : PlatformState} {prev : X86.State Ram} {original : Ram}

omit [Kernel.Proofs.NetworkConfig] in
private theorem regionDeclared {p : Addr} (hp : InterruptReplay.Region p) :
    DeclaredMemory Kernel.Spec.PinnedKernel.pinnedKernel w p := by
  suffices c6iMetalLayout.kernelCode.contains p ∨ c6iMetalLayout.bootTables.contains p ∨
      c6iMetalLayout.pageTables.contains p by
    rcases this with code | boot | tables
    · exact .inl code
    · exact .inr (.inl boot)
    · exact .inr (.inr (.inl tables))
  change (0x200000 ≤ p.toNat ∧ p.toNat < 0x1200000) ∨
    (0x1200000 ≤ p.toNat ∧ p.toNat < 0x1600000) ∨
    (0x1a00000 ≤ p.toNat ∧ p.toNat < 0x21a00000)
  rcases hp with support | descriptors | saved
  · unfold Support imm inText inRO Inputs InitialArg Workspace inData BootPT.area inBSS ModuleInput at support
    omega
  · unfold Descriptors.Area at descriptors
    omega
  · rw [InterruptFrame.inside] at saved
    omega

omit [Kernel.Proofs.NetworkConfig] in
private theorem regionFrame (rel : Rel w s original x y) :
    Frame InterruptReplay.Region y.cpu.external x.cpu.external :=
  fun p hp => rel.mem p (regionDeclared hp)

omit [Kernel.Proofs.NetworkConfig] in
private theorem busInput (rel : Rel w s original x y) (source tail : PlatformEnv) :
    input source x = {input tail y with
      traceEventsRev := x.cpu.traceEventsRev, external := (input source x).external} :=
  congrArg (fun cpu : X86.State Ram => {cpu with external := (input source x).external}) rel.cpu

omit [Kernel.Proofs.NetworkConfig] in
private theorem sameFixed (rel : Rel w s original x y) :
    fixedPart x.cpu = fixedPart y.cpu := by
  rw [rel.cpu]
  rfl

private theorem sourceReady (rel : Rel w s original x y) (suffix : GrubBoot.Suffix source tail s)
    (ready : CpuBoundary w tail y) : CpuBoundary w source x := by
  have f := regionFrame rel
  have eq := sameFixed rel
  subst suffix
  refine ⟨ready.world,ready.code.frame (f.mono fun _ hp => .inl (.inl hp)),?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro p hp
    rw [f p (.inl (.inr (.inr hp)))]
    exact ready.present p hp
  · intro tick
    exact EntryCore.transfer (inst := mkStepBindings source.staticBindings tick)
      (s := input (source.shift s.index s.cpu.oracle) y) (t := input source x)
      (ready.atTime tick) eq (f.mono fun _ hp => .inl (.inr (.inl hp)))
  · exact executionReady_of_fixedPart ready.run
      (congrArg (fun cpu => {cpu with Current_Event := Asynchronous_Event_Type.No_Event}) eq)
  · exact Eq.trans (congrArg (fun cpu => cpu.AET_EVENT_CTRL.ENABLE) eq) ready.aet
  · exact Eq.trans (congrArg interruptFlag rel.cpu) ready.masked
  · exact Eq.trans (congrArg (fun cpu => cpu.Event_Blocked.NMI_BLOCKED) eq) ready.free
  · exact Eq.trans (congrArg (·.VMX_Operation_Mode) eq) ready.vmx
  · have ev : x.cpu.Current_Event = y.cpu.Current_Event := congrArg (·.Current_Event) eq
    rw [ev]
    exact ready.event

omit [Kernel.Proofs.NetworkConfig] in
private theorem sourceContext (rel : Rel w s original x y) (ctx : Nmi.ContextAt tail y) :
    Nmi.ContextAt source x := by
  have f := regionFrame rel
  have eq := sameFixed rel
  exact Nmi.Context.transfer (s := input tail y) (t := input source x) ctx eq
    (f.mono fun _ hp => .inr (.inl hp)) (InterruptReplay.backed ctx.backed f)

omit [Kernel.Proofs.NetworkConfig] in
private theorem historyInput [inst : Bindings] {v : BusCpu} (h : CpuInput v) (events : Events) :
    CpuInput {v with traceEventsRev := events} := by
  let t := {v with traceEventsRev := events}
  have core : Core inst t := Core.transfer_eq (s := v) h.armed.model rfl rfl
  have q := h.armed.ready
  have cpu := h.armed.cpu
  have f := core.machine.env.features t
  exact ⟨⟨⟨cpu.cs,cpu.efer,cpu.cr4,cpu.debug,cpu.aet⟩,
    ⟨q.event,q.active,q.sti,q.movss,q.singleStep,q.taskSwitch,q.breakpoint,q.busLock,
      q.tf,q.rf,q.repeatClear,q.msr⟩,⟨f _,f _,f _,f _,f _,f _⟩,core⟩,h.code,h.present⟩

omit [Kernel.Proofs.NetworkConfig] in
private theorem sourcePaused (rel : Rel w s original x y) (suffix : GrubBoot.Suffix source tail s)
    (paused : Nmi.Paused tail prev (input tail y)) :
    Nmi.Paused source prev (input source x) := by
  have alt := paused.other (input source x).external (regionFrame rel)
  rw [busInput rel source tail]
  subst suffix
  refine ⟨?_,Nmi.Context.transfer alt.context rfl (Frame.refl _) alt.context.backed,
    alt.restore.same rfl rfl rfl,alt.masked,alt.rip,alt.block,alt.event,alt.kernel⟩
  intro tick
  letI : Bindings := mkStepBindings source.staticBindings tick
  exact historyInput (alt.cpu tick) x.cpu.traceEventsRev

omit [Kernel.Proofs.NetworkConfig] in
private theorem pushedMemory (b : X86.State Ram) (u v : Uart.Bus)
    (same : AgreeOn (DeclaredMemory Kernel.Spec.PinnedKernel.pinnedKernel w) u.ram v.ram) :
    AgreeOn (DeclaredMemory Kernel.Spec.PinnedKernel.pinnedKernel w) (InterruptFrame.pushed b u).ram
      (InterruptFrame.pushed b v).ram := by
  intro p hp
  by_cases hit : NmiFrameBytes awsInterruptProfile p
  · exact (InterruptFrame.saved b u).agree (InterruptFrame.saved b v) p hit
  · exact (InterruptFrame.frame b u p hit).trans
      ((same p hp).trans (InterruptFrame.frame b v p hit).symm)

omit [Kernel.Proofs.NetworkConfig] in
private theorem pushedStores (b : X86.State Ram) (u v : Uart.Bus)
    (same : u.storesRev = v.storesRev) :
    (InterruptFrame.pushed b u).storesRev = (InterruptFrame.pushed b v).storesRev := by
  have eq : (InterruptFrame.pushed b u).storesRev.reverse =
      (InterruptFrame.pushed b v).storesRev.reverse := by
    rw [InterruptFrame.chronological,InterruptFrame.chronological,same]
  have rev := congrArg List.reverse eq
  rw [List.reverse_reverse,List.reverse_reverse] at rev
  exact rev

omit [Kernel.Proofs.NetworkConfig] in
private theorem enterBus (rel : Rel w s original x y) (source tail : PlatformEnv) :
    BusPair w s original (Nmi.enter (input source x)) (Nmi.enter (input tail y)) := by
  have push : (Nmi.enter (input source x)).external =
      InterruptFrame.pushed y.cpu (input source x).external := by
    rw [Nmi.enter_bus]
    have same := congrArg (fun cpu => InterruptFrame.pushed cpu (input source x).external) rel.cpu
    exact same
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · let added := List.replicate 5 ("isa.memory","store") ++ List.replicate 4 ("isa.memory","load")
    change added ++ x.cpu.traceEventsRev =
      (added ++ y.cpu.traceEventsRev) ++ s.cpu.traceEventsRev
    rw [rel.trace]
    exact (List.append_assoc added y.cpu.traceEventsRev s.cpu.traceEventsRev).symm
  · rw [busInput rel source tail]
    rfl
  · rw [push,Nmi.enter_bus,InterruptFrame.quiet,InterruptFrame.quiet]
    rfl
  · rw [push,Nmi.enter_bus]
    exact pushedStores _ _ _ rfl
  · rw [push,Nmi.enter_bus]
    exact pushedMemory _ _ _ rel.mem
  · rw [push]
    intro p hp
    have away : ¬ NmiFrameBytes awsInterruptProfile p :=
      fun saved => hp (regionDeclared (.inr (.inr saved)))
    exact (InterruptFrame.frame y.cpu (input source x).external p away).trans (rel.outside p hp)

omit [Kernel.Proofs.NetworkConfig] in
private theorem leaveBus (rel : Rel w s original x y) (source tail : PlatformEnv)
    (prev : X86.State Ram) :
    BusPair w s original (Nmi.returnedCpu prev (input source x))
      (Nmi.returnedCpu prev (input tail y)) := by
  refine ⟨?_,?_,rfl,rfl,rel.mem,rel.outside⟩
  · let added := List.replicate 7 ("isa.memory","load")
    change added ++ x.cpu.traceEventsRev =
      (added ++ y.cpu.traceEventsRev) ++ s.cpu.traceEventsRev
    rw [rel.trace]
    exact (List.append_assoc added y.cpu.traceEventsRev s.cpu.traceEventsRev).symm
  · rw [busInput rel source tail]
    rfl

private theorem entered (h : Context w s source tail start model sig J k x y)
    (ready : CpuBoundary w tail (raiseSignal (sig k) y))
    (ctx : Nmi.ContextAt tail (raiseSignal (sig k) y))
    (pending : Resume.Pending (raiseSignal (sig k) y)) :
    let u := Nmi.enter (input source (raiseSignal (sig k) x))
    let v := Nmi.enter (input tail (raiseSignal (sig k) y))
    BusStep source (raiseSignal (sig k) x) u ∧ BusStep tail (raiseSignal (sig k) y) v ∧
      BusPair w s start.cpu.external u v ∧ CpuNoMmioReads w source (raiseSignal (sig k) x) := by
  have rel := h.rel.raise (sig k)
  have left := Nmi.uniform_enter (sourceReady rel h.suffix ready) (sourceContext rel ctx)
    (Eq.trans (congrArg (·.Current_Event) rel.cpu) pending)
  exact ⟨left.1,(Nmi.uniform_enter ready ctx pending).1,enterBus rel source tail,
    left.noMmio ready.world⟩

private theorem returned (h : Context w s source tail start model sig J k x y)
    (paused : Nmi.Paused tail prev (input tail (raiseSignal (sig k) y)))
    (env : EnvValid c6iMetalLayout tail) :
    let u := Nmi.returnedCpu prev (input source (raiseSignal (sig k) x))
    let v := Nmi.returnedCpu prev (input tail (raiseSignal (sig k) y))
    BusStep source (raiseSignal (sig k) x) u ∧ BusStep tail (raiseSignal (sig k) y) v ∧
      BusPair w s start.cpu.external u v ∧ CpuNoMmioReads w source (raiseSignal (sig k) x) := by
  have rel := h.rel.raise (sig k)
  have sourceEnv : EnvValid c6iMetalLayout source := by
    have suffix := h.suffix
    subst suffix
    exact env
  have left := Nmi.uniform_leave (sourcePaused rel h.suffix paused) sourceEnv
  exact ⟨left.1,(Nmi.uniform_leave paused env).1,leaveBus rel source tail prev,
    left.noMmio h.boot.1⟩

theorem Context.enter (h : Context w s source tail start model sig J k x y)
    (ready : CpuBoundary w tail (raiseSignal (sig k) y))
    (ctx : Nmi.ContextAt tail (raiseSignal (sig k) y))
    (pending : Resume.Pending (raiseSignal (sig k) y)) :
    let v := Nmi.enter (input tail (raiseSignal (sig k) y))
    ∃ u, BusStep source (raiseSignal (sig k) x) u ∧ BusStep tail (raiseSignal (sig k) y) v ∧
      BusPair w s start.cpu.external u v ∧ CpuNoMmioReads w source (raiseSignal (sig k) x) :=
  ⟨Nmi.enter (input source (raiseSignal (sig k) x)),entered h ready ctx pending⟩

theorem Context.leave (h : Context w s source tail start model sig J k x y)
    (paused : Nmi.Paused tail prev (input tail (raiseSignal (sig k) y)))
    (env : EnvValid c6iMetalLayout tail) :
    let v := Nmi.returnedCpu prev (input tail (raiseSignal (sig k) y))
    ∃ u, BusStep source (raiseSignal (sig k) x) u ∧ BusStep tail (raiseSignal (sig k) y) v ∧
      BusPair w s start.cpu.external u v ∧ CpuNoMmioReads w source (raiseSignal (sig k) x) :=
  ⟨Nmi.returnedCpu prev (input source (raiseSignal (sig k) x)),returned h paused env⟩

theorem Context.enterRetirement (h : Context w s source tail start model sig J k x y)
    (ready : CpuBoundary w tail (raiseSignal (sig k) y))
    (ctx : Nmi.ContextAt tail (raiseSignal (sig k) y))
    (pending : Resume.Pending (raiseSignal (sig k) y))
    (extra : let u := Nmi.enter (input source (raiseSignal (sig k) x))
             let v := Nmi.enter (input tail (raiseSignal (sig k) y))
             J (k+1) (complete source (raiseSignal (sig k) x) u).1
               (complete tail (raiseSignal (sig k) y) v).1) :
    Retirement w s start.cpu.external source tail sig J k x y
      (Nmi.enter (input source (raiseSignal (sig k) x)))
      (Nmi.enter (input tail (raiseSignal (sig k) y))) := by
  obtain ⟨left,right,bus,mmio⟩ := entered h ready ctx pending
  exact ⟨left,right,bus,fun _ => mmio,extra⟩

theorem Context.leaveRetirement (h : Context w s source tail start model sig J k x y)
    (paused : Nmi.Paused tail prev (input tail (raiseSignal (sig k) y)))
    (env : EnvValid c6iMetalLayout tail)
    (extra : let u := Nmi.returnedCpu prev (input source (raiseSignal (sig k) x))
             let v := Nmi.returnedCpu prev (input tail (raiseSignal (sig k) y))
             J (k+1) (complete source (raiseSignal (sig k) x) u).1
               (complete tail (raiseSignal (sig k) y) v).1) :
    Retirement w s start.cpu.external source tail sig J k x y
      (Nmi.returnedCpu prev (input source (raiseSignal (sig k) x)))
      (Nmi.returnedCpu prev (input tail (raiseSignal (sig k) y))) := by
  obtain ⟨left,right,bus,mmio⟩ := returned h paused env
  exact ⟨left,right,bus,fun _ => mmio,extra⟩

end Kernel.Proofs.Direct.BootPair
