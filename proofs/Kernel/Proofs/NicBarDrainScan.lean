import Kernel.Proofs.NicBarDrainCounter
import Kernel.Proofs.NicBarDrainIteration
import Kernel.Proofs.EgressRunStartup

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicBar.Drain
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Proofs.Checked.Ena
open Kernel.Spec.Platform Kernel.Spec.World Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Statement
open EntryRestore.Nic.Link (counter)
open EntryRestore.Handoff (StringStep)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

structure Scan (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (op : UInt8) (i : Nat) (x : PlatformState) (j : Nat) (y : PlatformState)
    : Prop extends Kept w e sig i x j y where
  ready : Ready w e y
  keep : KeepsRegs (1 :: changed op) x.cpu.GPR y.cpu.GPR
  string : StringStep x y
  cfg : y.nic.cfg = x.nic.cfg
  same : persistent y.nic.dev = persistent x.nic.dev
  mem : Frame adminMemory x.cpu.external y.cpu.external
  credits : y.nic.dev.ctrl.credits = x.nic.dev.ctrl.credits
  edges : Span e sig ControlEdge i x j y
  rx : ∀ {b}, RunService.BootRx e sig b i x → RunService.BootRx e sig b j y

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {x y a : PlatformState} {i j k n h : Nat} {op : UInt8} {up : Bool}
  {p pc more stop : Addr}

theorem Scan.trans (left : Scan w e sig op i x k a) (right : Scan w e sig op k a j y) :
    Scan w e sig op i x j y :=
  ⟨left.toKept.trans right.toKept,right.ready,left.keep.trans right.keep,
    left.string.trans right.string,right.cfg.trans left.cfg,right.same.trans left.same,
    left.mem.trans right.mem,right.credits.trans left.credits,left.edges.trans right.edges,
    fun rx => right.rx (left.rx rx)⟩

theorem Scan.iteration (run : Header.Iteration w e sig p pc more stop op h up i x j y)
    (keep : KeepsRegs (changed op) x.cpu.GPR y.cpu.GPR) : Scan w e sig op i x j y :=
  ⟨.iteration run,run.ready,keep.mono (by intro t ht; exact List.mem_cons_of_mem _ ht),
    run.string,run.control.cfg,run.control.same,run.control.mem,run.credits,run.control.edges,
    fun rx => run.rx rx⟩

theorem Scan.count (run : Counted w e sig p stop n i x j y) (state : EventState h up x) :
    Scan w e sig op i x j y := by
  obtain ⟨span,credits⟩ := state.throughQuiet run.path
  refine ⟨.ordinary run.toGroupSpan,run.ready,run.keep.mono ?_,run.string,
    span.cfg,span.same,span.mem,credits,span.edges,fun rx => run.toGroupSpan.rx rx⟩
  intro t ht
  simp [changed] at ht ⊢
  grind

theorem Scan.base (run : Scan w e sig op i x j y) (code : Header.Sites p op) :
    y.cpu.GPR[5] = x.cpu.GPR[5] ∧ y.cpu.GPR[15] = x.cpu.GPR[15] := by
  constructor
  · exact run.keep 5 (by decide) (by rcases code.which with rfl|rfl <;> decide)
  · exact run.keep 15 (by decide) (by rcases code.which with rfl|rfl <;> decide)

theorem Counted.head (run : Counted w e sig p stop n i x j y) (code : Header.Sites p op) :
    y.cpu.GPR[counter op] = x.cpu.GPR[counter op] :=
  run.keep _ (counter op).isLt (by rcases code.which with rfl|rfl <;> decide)

end Kernel.Proofs.Direct.NicBar.Drain
