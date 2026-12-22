import Kernel.Proofs.KeyWipePairHistoryCore
import Kernel.Proofs.EntryRestoreHandoffTiming
import Kernel.Proofs.EntryRestoreRepScheduled

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.KeyHandoff
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Spec.PageTable (privatePage)
open EntryRestore
open EntryRestore.Rep.Wipe (Timing)
open scoped X86.Runtime.Syntax X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w w' : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
variable {a b b' c d x y z : PlatformState} {i j j' k m n : Nat}
variable {o r : StepObs} {p q : Prop}

variable {task : Rep.Wipe} {op : Form} {Q : View → Prop}

namespace HandoffStep

theorem ofQuiet (h : NicExec.Quiet w e sig i a c o) (edge : Edge e sig i a c o) :
    HandoffStep e sig i a c o :=
  ⟨edge,h.tracked.quiet,h.tracked.uart,h.nextRing,h.retired⟩

theorem guarded (h : NicExec.Guarded w e sig i a c o) (edge : Edge e sig i a c o) :
    HandoffStep e sig i a c o :=
  ofQuiet h.1 edge

theorem repDevice (pre : Live.Ready w e (Rep.normalized a)) {p : Addr}
    (hit : a.nic.cfg.writable p) : NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w p := by
  have dma : a.nic.cfg.dma = c6iMetalLayout.nicDma := pre.dma
  have bar : a.nic.cfg.mmioBase = w.nicMmioBase := pre.bar
  unfold Ena.Config.writable Ena.Config.bar0Range at hit
  rw [dma,bar] at hit
  exact hit

theorem rep (h : Rep.Wipe.Checked w e sig task i a c o) (edge : Edge e sig i a c o) :
    HandoffStep e sig i a c o := by
  refine ⟨edge,h.tracked.quiet,h.tracked.uart,?_,?_⟩
  · cases h with
    | ordinary wit => exact ((wit.cur.raise _).ready wit.raised wit.svc).cpu.core.priv
    | enter _ _ t => exact t.landing.1
    | leave _ _ t => exact t.ready.cpu.core.priv
  · cases h with
    | ordinary wit =>
      refine ⟨_,wit.step.ram,wit.frame.mono ?_⟩
      exact fun _ hp hit => (Rep.Wipe.separated hit wit.ready.cpu.world).2.1
        (repDevice wit.ready hp)
    | enter _ pre t =>
      have fr := RunNmi.enter_nic pre.cpu.world e (raiseSignal (sig i) a)
      rw [(raised_fields _ a).2.2.2.2.1] at fr
      exact ⟨_,t.uniformEnter.1.ram,fr.mono fun _ hp => repDevice pre hp⟩
    | @leave _ k _ _ _ _ _ _ _ t =>
      refine ⟨_,t.uniformLeave.1.ram,?_⟩
      change Frame _ a.cpu.external (raiseSignal (sig (k+1)) a).cpu.external
      rw [(raised_fields _ a).2.2.2.2.1]
      exact .refl _

end HandoffStep

structure HandoffRun (e : PlatformEnv) (sig : SignalSchedule)
    (n i : Nat) (a : PlatformState) (j : Nat) (c : PlatformState) : Prop where
  path : Span e sig (HandoffStep e sig) i a j c
  timing : Timing sig i (Resume.Pending a) n j
  clear : 0 < n → ¬ Resume.Pending c

namespace HandoffRun

omit [Kernel.Proofs.NetworkConfig] in
theorem empty (h : HandoffRun e sig 0 i a j c) : i = j ∧ a = c := by
  have eq : i = j := by cases h.timing; rfl
  refine ⟨eq,?_⟩
  have inv := h.path.fold (fun k b => i ≤ k ∧ (i = k → a = b))
    ⟨Nat.le_refl _,fun _ => rfl⟩ (fun _ _ _ _ prior _ _ =>
      ⟨Nat.le.step prior.1,fun bad => False.elim (by have := prior.1; omega)⟩)
  exact inv.2 eq

end HandoffRun

end Kernel.Proofs.Direct.KeyHandoff
