import Kernel.Proofs.NicExecFlagReady
import Kernel.Proofs.NicExecPosition

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicExec
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b c : PlatformState} {pc next : Addr} {v : BitVec 32} {i j : Nat} {o : StepObs}

def FlagStep (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (pc : Addr) (v : BitVec 32) : Check :=
  fun k x y obs => NicBar.Interruption w e sig k x y obs ∨ FlagWitness w e sig pc v k x y obs

theorem FlagStep.tracked (h : FlagStep w e sig pc v i b c o) : Live.Tracked w e sig i b c o :=
  h.elim NicBar.Interruption.tracked FlagWitness.tracked

theorem FlagStep.beforeConsole (h : FlagStep w e sig pc v i b c o) : BeforeConsole i b c o :=
  h.elim (fun irq => irq.quiet.beforeConsole) fun wr => ⟨wr.ring,wr.tracked.uart,wr.root⟩

theorem FlagStep.noTx (h : FlagStep w e sig pc v i b c o) : EgressRun.QuietTx i b c o := by
  unfold EgressRun.QuietTx Tx.txDoorbellWrites
  rw [h.tracked.quiet.2.2,List.filter_nil]

theorem FlagStep.uniform (h : FlagStep w e sig pc v i b c o) :
    ∃ t, InterruptReplay.Uniform e (raiseSignal (sig i) b) t :=
  h.elim (fun irq => irq.quiet.uniform) FlagWitness.uniform

structure FlagResult (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (pc next : Addr) (v : BitVec 32) (i : Nat) (b : PlatformState) (j : Nat)
    (c : PlatformState) : Prop where
  ready : Live.Ready w e c
  rip : c.cpu.RIP = next
  regs : c.cpu.GPR = b.cpu.GPR
  flags : c.cpu.RFLAGS = b.cpu.RFLAGS
  flag : (ramReadU32 c.cpu.external MacLog.flag).toBitVec = v
  stable : Frame (Resume.StableByte w) (memStore b.cpu.external 0x62a9d8 v) c.cpu.external
  last : ∃ k a o, j = k+1 ∧ Span e sig (NicBar.Interruption w e sig) i b k a ∧
    Matches (view b) (view a) ∧ Frame (Resume.StableByte w) b.cpu.external a.cpu.external ∧
    Edge e sig k a c o ∧ FlagWitness w e sig pc v k a c o

theorem FlagResult.frame (h : FlagResult w e sig pc next v i b j c) :
    Frame (fun p => NicAdmin.Protected w p ∧ ¬ Window 0x62a9d8 4 p)
      b.cpu.external c.cpu.external :=
  ((flagKeep b.cpu.external v).mono fun _ hp => hp.2).trans (h.stable.mono fun _ hp => hp.1.1)

end Kernel.Proofs.Direct.NicExec
