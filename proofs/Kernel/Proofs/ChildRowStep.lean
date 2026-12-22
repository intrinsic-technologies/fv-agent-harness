import Kernel.Proofs.ChildRow
import Kernel.Proofs.ProcessPipeCallConsume

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ChildRow
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.Direct.PrepCopy
open Kernel.Proofs.Direct.ProcessPipeCall (headOp countOp)
set_option autoImplicit false

def Cells (s : TraceStates) (p : Fin 16) (t : Nat) : Prop :=
  ∀ i, i < 4096 → cell s p (t+1) i = cell s p t i

structure Quiet (s : TraceStates) (p : Fin 16) (t : Nat) : Prop where
  cnt : word s p (t+1) 16 = word s p t 16
  hd : word s p (t+1) 12 = word s p t 12
  cells : Cells s p t

structure Advance (s : TraceStates) (p : Fin 16) (t n : Nat) : Prop where
  cnt : word s p (t+1) 16 = word s p t 16
  hd : word s p (t+1) 12 = (word s p t 12 + n) % 4096
  cells : Cells s p t
  pos : 0 < n
  le : n ≤ word s p t 16
  cap : n ≤ 4096

structure Lower (s : TraceStates) (p : Fin 16) (t n : Nat) : Prop where
  hd : word s p (t+1) 12 = word s p t 12
  cells : Cells s p t
  cnt : word s p (t+1) 16 = word s p t 16 - n

structure Put (s : TraceStates) (p : Fin 16) (t : Nat) : Prop where
  cnt : word s p (t+1) 16 = word s p t 16
  hd : word s p (t+1) 12 = word s p t 12
  cells : ∃ i, word s p t 16 + i < 4096 ∧ ∀ j, j < 4096 →
    j ≠ ((word s p t 12 + word s p t 16) % 4096 + i) % 4096 →
    cell s p (t+1) j = cell s p t j

structure Raise (s : TraceStates) (p : Fin 16) (t : Nat) : Prop where
  hd : word s p (t+1) 12 = word s p t 12
  cells : Cells s p t
  grow : word s p t 16 ≤ word s p (t+1) 16
  bound : word s p (t+1) 16 ≤ 4096

def HeadStep (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (p : Fin 16) (n : Nat) : Check := fun t a c o =>
  ∃ D J x, SlotModel.HighCert.TrapWitness D J w e sig t a c o x 0x20265b headOp ∧
    x.regs[12] = Pipe.countAddr p ∧
    x.regs[0].setWidth 32 = Pipe.newHead p n x.ram ∧
    0 < n ∧ n ≤ (Pipe.count x.ram p).toNat ∧ n ≤ 4096

def CountStep (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (p : Fin 16) (n : Nat) : Check := fun t a c o =>
  ∃ D J x, SlotModel.HighCert.TrapWitness D J w e sig t a c o x 0x202660 countOp ∧
    x.regs[12] = Pipe.countAddr p ∧ x.regs[3] = bump n ∧
    n ≤ (Pipe.count x.ram p).toNat

def CountPath (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (p : Fin 16) (n : Nat) : Check := fun t a c o =>
  SlotModel.Trap.Interruption w e sig t a c o ∨ CountStep w e sig p n t a c o

def CountPlan (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (p : Fin 16) (n t : Nat) (a : PlatformState) : Prop :=
  Resume.Plan e sig (CountPath w e sig p n) t a
    (fun _ c => c.cpu.RIP = 0x202664 ∧ c.cpu.Event_Blocked.NMI_BLOCKED = false)

inductive Consume (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (t : Nat) (p : Fin 16) : Prop where
  | head {n : Nat} {o : StepObs} :
      HeadStep w e sig p n t (traceWith e sig b t) (traceWith e sig b (t+1)) o →
      CountPlan w e sig p n (t+1) (traceWith e sig b (t+1)) → Consume w e sig b t p
  | lower {n u : Nat} {r o : StepObs} :
      HeadStep w e sig p n u (traceWith e sig b u) (traceWith e sig b (u+1)) r →
      Span e sig (SlotModel.Trap.Interruption w e sig)
        (u+1) (traceWith e sig b (u+1)) t (traceWith e sig b t) →
      CountStep w e sig p n t (traceWith e sig b t) (traceWith e sig b (t+1)) o →
      Consume w e sig b t p

def Tick (s : TraceStates) (p : Fin 16) (t : Nat) (src read : Prop) : Prop :=
  Quiet s p t ∨ (src ∧
    (((s t).cpu.CPL = 0 ∧ (s t).cpu.RIP = 0x2028a2 ∧ Put s p t) ∨
     ((s t).cpu.CPL = 0 ∧ (s t).cpu.RIP = 0x2028b4 ∧
      (s t).cpu.GPR[0].toNat = (base p + 16).toNat ∧ Raise s p t) ∨ read))

def RowsAt (src : Prop) (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState)
    (t : Nat) : Prop :=
  ∀ k, k ≤ t → (traceWith e sig b k).cpu.CPL = 3 → (traceWith e sig b t).cpu.CPL ≠ 3 →
    ∀ p, Live (traceWith e sig b) p k (t+1) →
      Tick (traceWith e sig b) p t src (∃ w, Consume w e sig b t p)

def LocalRowEdge (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (j : Nat) (start : PlatformState) : Check := fun t a c _ =>
  ∀ b, traceWith e sig b j = start → CoveredPrefix e sig b j →
    traceWith e sig b t = a → traceWith e sig b (t+1) = c →
    ∀ p, Tick (traceWith e sig b) p t True (Consume w e sig b t p)

end Kernel.Proofs.Direct.ChildRow
