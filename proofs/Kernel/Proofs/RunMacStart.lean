import Kernel.Proofs.MacLog
import Kernel.Proofs.NicExecLive
import Kernel.Proofs.NmiTracked

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunMac
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions MacLog

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1100000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c : PlatformState} {k n : Nat} {o : StepObs} {t : BusCpu}

def LocalStore (p : Addr) : Prop := Workspace p ∨ NmiFrameBytes awsInterruptProfile p

structure Log (e : PlatformEnv) (a : PlatformState) : Prop where
  replay : Replays e a
  bound : ∀ p v, (p,v) ∈ storesAt e a → LocalStore p

theorem replayCheck (he : EnvValid c6iMetalLayout e) (h : BootPair.ReplayCheck w e a) :
    Replays e a := by
  cases h with
  | issue proof =>
    obtain ⟨bd,clear,op,site,g⟩ := proof
    obtain ⟨_,_,bus,raw⟩ := Verified.issue site.checked bd clear site.bytes g
    exact .realizes bus raw
  | enter bd ctx pending =>
    exact .pushes (Nmi.uniform_enter bd ctx pending).1 a.cpu (Nmi.enter_bus e a)
  | leave paused => exact .unchanged (Nmi.uniform_leave paused he).1 rfl

theorem cold (he : EnvValid c6iMetalLayout e) (h : Nmi.Tracked w e sig k a c o) :
    Log e (raiseSignal (sig k) a) :=
  ⟨replayCheck he h.replay,h.cold.stores⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem issued {d : Effect} (h : Live.Issued e a t d) : Log e a := by
  refine ⟨.realizes h.uniform.1 h.raw,?_⟩
  intro p v mem
  rw [h.uniform.1.stores,h.raw.bus,(Write.log h.allowed _).1] at mem
  change (p,v) ∈ (d.write.journal.reverse ++ []).reverse at mem
  simp only [List.append_nil,List.reverse_reverse] at mem
  exact .inl (Write.dest h.allowed mem)

theorem quiet (h : NicExec.Quiet w e sig k a c o) : Log e (raiseSignal (sig k) a) := by
  cases h with
  | issue _ step =>
    obtain ⟨_,raw,_⟩ := step.issued
    exact issued raw
  | enter _ trip =>
    let x := raiseSignal (sig k) a
    have saved := Nmi.enter_bus e x
    refine ⟨.pushes trip.uniformEnter.1 x.cpu saved,?_⟩
    have sub := perm_nmiFrameAddresses_subset (prof := awsInterruptProfile) (by decide)
      (by decide) (InterruptReplay.enter_stores x.cpu trip.uniformEnter.1 saved)
    exact fun p v mem => .inr (sub p v mem)
  | leave trip =>
    refine ⟨.unchanged trip.uniformLeave.1 rfl,?_⟩
    rw [InterruptReplay.leave_stores trip.uniformLeave.1 rfl]
    exact fun _ _ mem => nomatch mem

omit [Kernel.Proofs.NetworkConfig] in
theorem Log.protected (h : Log e a) : Protected (storesAt e a) := by
  intro i v mem
  rcases h.bound _ _ mem with ws | intr
  · exact Workspace.code (cfg_imm i) ws
  · have lo := cfg_imm i
    unfold imm inText inRO at lo
    rw [InterruptFrame.inside] at intr
    omega

omit [Kernel.Proofs.NetworkConfig] in
theorem Log.device (h : Log e a) (hw : valid w) (bus : BusStep e a t) :
    Frame (NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w) a.cpu.external t.external.ram := by
  obtain ⟨m,ret,journal⟩ := h.replay
  have eq := Option.some.inj (bus.ram.symm.trans ret)
  intro p hp
  have empty : select (storesAt e a) p = [] := by
    apply select.empty.mpr
    intro v mem
    rcases h.bound _ _ mem with ws | intr
    · exact Workspace.device hw hp ws
    · exact InterruptFrame.off_nic hw intr hp
  unfold Journal at journal
  rw [eq,journal,read_replay,empty]
  rfl

omit [Kernel.Proofs.NetworkConfig] in
theorem Log.preserve (h : Log e (raiseSignal (sig k) a)) (hw : valid w)
    (pre : Service.Cold w a) (edge : Edge e sig k a c o) : Service.Cold w c := by
  obtain ⟨t,bus,rfl,rfl⟩ := retired_iff.mp edge
  exact Service.preserve (e := e) (t := t) hw (pre.raise _) (h.device hw bus)

theorem reset (hb : Booted pin w e b) (path : Nmi.Path w e sig b n) :
    Service.Cold w (traceWith e sig b n) :=
  path.fold (fun _ x => Service.Cold w x) (Service.boot hb)
    (fun _ _ _ _ prev edge h => (cold hb.2.1 h).preserve hb.1 prev edge)

end Kernel.Proofs.Direct.RunMac
