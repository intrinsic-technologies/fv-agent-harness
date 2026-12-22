import Kernel.Proofs.ServiceSimulation
import Kernel.Spec.GrubBoot.Preparation

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.BootPair
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.GrubBoot (Suffix Joins)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

variable {w : InitialWorld} {source tail : PlatformEnv} {s : GrubBoot.State} {original : Ram}
  {x y model : PlatformState} {u v : BusCpu} {dev : BootNic} {sig : SignalSchedule} {k : Nat}

structure Rel (w : InitialWorld) (s : GrubBoot.State) (original : Ram)
    (x y : PlatformState) : Prop where
  index : x.stepNum = s.index + y.stepNum
  tsc : x.tsc = y.tsc
  cursor : x.rxCursor = y.rxCursor
  nic : x.nic = y.nic
  trace : x.cpu.traceEventsRev = y.cpu.traceEventsRev ++ s.cpu.traceEventsRev
  cpu : x.cpu = {y.cpu with traceEventsRev := x.cpu.traceEventsRev, external := x.cpu.external}
  mem : AgreeOn (DeclaredMemory Kernel.Spec.PinnedKernel.pinnedKernel w) x.cpu.external y.cpu.external
  outside : AgreeOutside (DeclaredMemory Kernel.Spec.PinnedKernel.pinnedKernel w) x.cpu.external original

structure BusPair (w : InitialWorld) (s : GrubBoot.State) (original : Ram)
    (u v : BusCpu) : Prop where
  trace : u.traceEventsRev = v.traceEventsRev ++ s.cpu.traceEventsRev
  cpu : u = {v with traceEventsRev := u.traceEventsRev, external := u.external}
  uart : u.external.writesRev = v.external.writesRev
  stores : u.external.storesRev = v.external.storesRev
  mem : AgreeOn (DeclaredMemory Kernel.Spec.PinnedKernel.pinnedKernel w) u.external.ram v.external.ram
  outside : AgreeOutside (DeclaredMemory Kernel.Spec.PinnedKernel.pinnedKernel w) u.external.ram original

omit [Kernel.Proofs.NetworkConfig] in
theorem Rel.raise (h : Rel w s original x y) (signal : Option AsyncSignal) :
    Rel w s original (raiseSignal signal x) (raiseSignal signal y) := by
  have cpu := congrArg (raiseCpuSignal signal) h.cpu
  rcases signal with _ | (_ | _) <;>
    exact ⟨h.index,h.tsc,h.cursor,h.nic,h.trace,cpu,h.mem,h.outside⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem valid_tail {L : LayoutConfig} (suffix : Suffix source tail s) (env : EnvValid L source) :
    EnvValid L tail := by
  subst suffix
  exact env

omit [Kernel.Proofs.NetworkConfig] in
theorem Rel.time (h : Rel w s original x y) (suffix : Suffix source tail s) (n : Nat) :
    tscAfter source x n = tscAfter tail y n := by
  subst suffix
  rw [tscAfter,tscAfter,h.tsc,h.index,Nat.add_assoc]
  rfl

omit [Kernel.Proofs.NetworkConfig] in
theorem Rel.status (h : Rel w s original x y) (suffix : Suffix source tail s) :
    source.uartStatus x.stepNum = tail.uartStatus y.stepNum := by
  subst suffix
  rw [h.index]
  rfl

omit [Kernel.Proofs.NetworkConfig] in
theorem Rel.bindings (h : Rel w s original x y) (suffix : Suffix source tail s) :
    mkStepBindings source.staticBindings x.tsc = mkStepBindings tail.staticBindings y.tsc := by
  subst suffix
  rw [h.tsc]
  rfl

omit [Kernel.Proofs.NetworkConfig] in
theorem Rel.nicInput (h : Rel w s original x y) (suffix : Suffix source tail s) :
    source.nicInput x.stepNum = tail.nicInput y.stepNum := by
  subst suffix
  rw [h.index]
  rfl

omit [Kernel.Proofs.NetworkConfig] in
theorem Rel.rxFrames (h : Rel w s original x y) (suffix : Suffix source tail s) :
    source.rxFrames x.stepNum = tail.rxFrames y.stepNum := by
  subst suffix
  rw [h.index]
  rfl

omit [Kernel.Proofs.NetworkConfig] in
theorem portEvents {α : Type} (channel : String) (mk : UInt16 → Nat → UInt32 → α)
    (before after older : List (String × String)) :
    extractNewPortEvents channel mk (before ++ older).length (after ++ older) =
      extractNewPortEvents channel mk before.length after := by
  unfold extractNewPortEvents
  simp only [List.length_append,Nat.add_sub_add_right]
  rw [List.take_append_of_le_length (Nat.sub_le _ _)]

omit [Kernel.Proofs.NetworkConfig] in
theorem Rel.ports (h : Rel w s original x y) (bus : BusPair w s original u v) :
    extractNewPortReads x.cpu.traceEventsRev.length u.traceEventsRev =
      extractNewPortReads y.cpu.traceEventsRev.length v.traceEventsRev ∧
    extractNewPortWrites x.cpu.traceEventsRev.length u.traceEventsRev =
      extractNewPortWrites y.cpu.traceEventsRev.length v.traceEventsRev := by
  rw [h.trace,bus.trace]
  exact ⟨portEvents _ _ _ _ _,portEvents _ _ _ _ _⟩

def actual (source : PlatformEnv) (s : GrubBoot.State) (dev : BootNic) : PlatformState :=
  { cpu := {s.cpu with external := dev.ram}, nic := dev.nic,
    tsc := source.clock.sample s.index, stepNum := s.index }

omit [Kernel.Proofs.NetworkConfig] in
theorem valid_entryWorld {L : LayoutConfig} {cfg : Kernel.Spec.PacketFilter.FilterConfig}
    (hw : w.ValidFor L cfg) (m : Ram) (s : GrubBoot.State) :
    (GrubBoot.entryWorld w m s).ValidFor L cfg := by
  have h := hw.1
  exact ⟨⟨h.layoutValid,h.layoutIsC6iMetal,h.nicMmioBaseValid,h.serviceElfValid,
    h.toolsElfValid,h.controllerElfValid,h.inodeIdsNodup,
    h.inodePathsNodup,h.dirsEmpty,h.regularFilesValid,h.regularFilesDisjoint⟩,hw.2⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem boot_device_exists (hw : valid w) (s : GrubBoot.State) :
    ∃ dev, bootNic c6iMetalLayout w.deviceMac w.nicMmioBase s.cpu.external = some dev := by
  obtain ⟨d,boot,_⟩ := boot_device hw s.cpu.external
  rw [hw.2.1] at boot
  exact ⟨d,boot⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem reset_nic {d : BootNic} {m n : Ram} {L : LayoutConfig}
    (left : bootNic L w.deviceMac w.nicMmioBase m = some dev)
    (right : bootNic L w.deviceMac w.nicMmioBase n = some d) : dev.nic = d.nic := by
  unfold bootNic at left right
  cases cfgEq : enaConfigAt w.deviceMac w.nicMmioBase L.nicDma with
  | none => rw [cfgEq] at left; contradiction
  | some cfg =>
    rw [cfgEq,Option.map_some] at left right
    have hl := Option.some.inj left
    have hr := Option.some.inj right
    subst dev d
    exact congrArg (NicState.mk cfg) ((Service.initialized cfg (zeroPhysRange Uart.page m)).1.trans
      (Service.initialized cfg (zeroPhysRange Uart.page n)).1.symm)

theorem Rel.initial (suffix : Suffix source tail s) (hb : Booted pin w tail model)
    (device : bootNic c6iMetalLayout w.deviceMac w.nicMmioBase s.cpu.external = some dev)
    (cpu : s.cpu = {model.cpu with traceEventsRev := s.cpu.traceEventsRev, external := s.cpu.external})
    (mem : AgreeOn (DeclaredMemory Kernel.Spec.PinnedKernel.pinnedKernel w) dev.ram model.cpu.external) :
    Rel w s dev.ram (actual source s dev) model := by
  have en := entry hb
  obtain ⟨d,boot,nic,_⟩ := en.memory
  rw [hb.1.2.1] at boot
  refine ⟨?_,?_,en.cursor.symm,(reset_nic (w := w) device boot).trans nic.symm,?_,?_,mem,fun _ _ => rfl⟩
  · change s.index = s.index + model.stepNum
    rw [en.step,Nat.add_zero]
  · subst suffix
    exact en.ticks.symm
  · change s.cpu.traceEventsRev = model.cpu.traceEventsRev ++ s.cpu.traceEventsRev
    rw [en.trace,List.nil_append]
  · exact congrArg (fun z : X86.State Ram => {z with external := dev.ram}) cpu

end Kernel.Proofs.Direct.BootPair
