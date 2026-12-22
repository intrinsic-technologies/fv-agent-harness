import Kernel.Proofs.NicBarDrainSaved

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicBar.Drain
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout
open Kernel.Spec.Platform Kernel.Spec.World Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Statement
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

def outside (w : InitialWorld) (a : Addr) : Prop :=
  Resume.StableByte w a ∧ ¬ Window 0x123ffa4 4 a

def noBar : Check := fun _ _ _ o => o.mmioWrites = []

structure Kept (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (i : Nat) (x : PlatformState) (j : Nat) (y : PlatformState) : Prop where
  frame : Frame (outside w) x.cpu.external y.cpu.external
  quiet : Span e sig noBar i x j y

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {x a y : PlatformState} {i j k h : Nat} {op : UInt8} {up : Bool}
  {p pc test more stop : Addr}

omit [Kernel.Proofs.NetworkConfig] in
theorem Kept.trans (left : Kept w e sig i x k a) (right : Kept w e sig k a j y) :
    Kept w e sig i x j y := ⟨left.frame.trans right.frame,left.quiet.trans right.quiet⟩

theorem Kept.ordinary (run : GroupSpan w e sig i x j y) : Kept w e sig i x j y :=
  ⟨run.frame.mono fun _ h => h.1,run.path.map fun _ _ _ _ _ step => step.tracked.quiet.2.2⟩

theorem Kept.load {f : Form} (run : NicAdmin.LoadResult w e sig pc f i x j y) :
    Kept w e sig i x j y := by
  obtain ⟨t,s,o,rfl,pauses,_,_,wit⟩ := run.last
  exact ⟨run.frame.mono fun _ h => h.1,
    (pauses.map (Q := noBar) fun _ _ _ _ _ irq => irq.quiet.tracked.quiet.2.2).snoc
      wit.edge wit.tracked.quiet.2.2⟩

theorem Kept.payload (run : PayloadPass w e sig pc more op h up i x j y) :
    Kept w e sig i x j y := by
  obtain ⟨_,_,load,tail⟩ := run.path
  exact ⟨run.frame,(Kept.load load).quiet.trans (tail.path.map
    fun _ _ _ _ _ step => step.1.tracked.quiet.2.2)⟩

theorem Kept.probe (run : Header.Probe w e sig p op h up i x j y) :
    Kept w e sig i x j y := by
  obtain ⟨_,_,owner,last⟩ := run.history
  obtain ⟨_,_,part,load⟩ := owner.path
  exact ((Kept.ordinary part).trans (.load load)).trans (.ordinary last.toGroupSpan)

theorem Kept.group (run : GroupResult w e sig pc test more stop op h up i x j y) :
    Kept w e sig i x j y := by
  obtain ⟨_,_,part,_,last⟩ := run.path
  apply (Kept.ordinary part).trans
  rcases last with ⟨_,_,tail⟩|⟨_,_,(⟨tail,_⟩|pass)⟩
  · exact .ordinary tail
  · exact .ordinary tail
  · exact .payload pass

theorem Kept.iteration (run : Header.Iteration w e sig p pc more stop op h up i x j y) :
    Kept w e sig i x j y := by
  obtain ⟨_,_,probe,rest⟩ := run.path
  apply (Kept.probe probe).trans
  rcases rest with ⟨last,_⟩|⟨_,_,read,group⟩
  · exact .ordinary last
  obtain ⟨_,_,part,load⟩ := read.path
  exact ((Kept.ordinary part).trans (.load load)).trans (.group group)

end Kernel.Proofs.Direct.NicBar.Drain
