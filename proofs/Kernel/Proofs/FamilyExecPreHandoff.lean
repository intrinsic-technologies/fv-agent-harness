import Kernel.Proofs.SysTransitionPidCut
import Kernel.Proofs.ProcessRunExecDenied
import Kernel.Proofs.KernelTables.ImageElf
import Kernel.Proofs.FsSyscallAvoidFollow

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.Direct.ProcessRun
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

def strOffset (ss : List (List UInt8)) (n : Nat) : Nat :=
  ((ss.take n).map (·.length + 1)).sum

def StrBuf (m : Ram) (ss : List (List UInt8)) : Prop :=
  ∀ n s, ss[n]? = some s →
    memLoad m (0x211b20 + BitVec.ofNat 64 (8*n)) 64 = BitVec.ofNat 64 (strOffset ss n) ∧
    (∀ j c, s[j]? = some c →
      c ≠ 0 ∧ peek m (0x210b20 + BitVec.ofNat 64 (strOffset ss n + j)) = some c) ∧
    peek m (0x210b20 + BitVec.ofNat 64 (strOffset ss n + s.length)) = some 0

structure Vectors (m : Ram) (argv envp : List (List UInt8)) : Prop where
  argc : memLoad m 0x210b10 32 = BitVec.ofNat 32 argv.length
  envc : memLoad m 0x210b14 32 = BitVec.ofNat 32 envp.length
  len : memLoad m 0x210b18 64 = BitVec.ofNat 64 (strOffset (argv ++ envp) (argv ++ envp).length)
  small : argv.length + envp.length ≤ 32
  fits : strOffset (argv ++ envp) (argv ++ envp).length ≤ 0x1000
  strings : StrBuf m (argv ++ envp)

def InodeSource (m : Ram) (n : Nat) : Prop :=
  n < 256 ∧ memLoad m 0x123fec0 32 = 1 ∧ memLoad m 0x123fec4 32 = BitVec.ofNat 32 n ∧
  memLoad m 0x123fec8 64 = 0 ∧
  memLoad m 0x123fed0 64 = memLoad m (0x222ae8 + BitVec.ofNat 64 (0x2068*n)) 64

def ExecValidated (m : Ram) : Prop :=
  Kernel.Proofs.KernelObjects.ElfLoader.ValidatedElf m
    (Kernel.Proofs.KernelObjects.ElfLoader.elfSrcSize m 0x123fec0) 0x123fea8

def ExecArgs (m : Ram) : Prop := ∃ argv envp, Vectors m argv envp

def ExecFrame (rs : Regs) (m0 m : Ram) : Prop :=
  ∀ a, Window 0x123fee8 0x38 a → peek m a = peek (execStack rs m0) a

def ExecPreScratch (q : Addr) : Prop :=
  Window 0x1220000 0x1fee8 q ∨ Window 0x210b10 0x1110 q ∨ Window 0x629300 0x640 q

structure Ready (i : Fin 16) (rs : Regs) (m : Ram) (z : View) : Prop where
  pc : z.pc = 0x201c1e
  sp : z.regs[4] = 0x123fea0
  bp : z.regs[5] = 0x123ff10
  proc : z.regs[3] = entryAddr i
  zero : z.regs[0] = 0 ∧ z.regs[15] = 0
  frame : ExecFrame rs m z.ram
  ret : memLoad z.ram 0x123ff18 64 = 0x200cae
  source : ∃ n, InodeSource z.ram n
  valid : ExecValidated z.ram
  args : ExecArgs z.ram
  scratch : Frame (fun q => ¬ ExecPreScratch q) m z.ram

def ExecPreTick (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun t a c o => SysTransition.History.Step w e sig t a c o ∨
    Kernel.Proofs.Registry.PC.Avoid.Step Kernel.Proofs.Registry.PC.Journal.kept w e sig t a c o

def ExecPreCut (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState)
    (k : Nat) (i : Fin 16) (ip : Addr) (l : Nat) (d : PlatformState) : Prop :=
  k+1+1 ≤ l ∧ ∃ k' a, Span e sig (SysTransition.PidStep w e sig) (k+1) (traceWith e sig b (k+1)) k' a ∧
    SysTransition.AtDispatchEntry w e sig b k i ip k' a ∧
    Span e sig (ExecPreTick w e sig) k' a l d ∧
    CoveredPrefix e sig b l ∧ traceWith e sig b l = d ∧ Selected w e i d ∧
    UserAccess.OrdinaryData d.cpu ∧ UserRun.Conditions w sig l d ∧
    Ready i (view a).regs (view a).ram (view d) ∧
    Frame (fun q => Inputs q ∧ SysTransition.OutsideCall i q ∧ ¬ ExecPreScratch q)
      (traceWith e sig b k).cpu.external d.cpu.external

end Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre
