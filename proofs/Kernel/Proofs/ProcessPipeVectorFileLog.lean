import Kernel.Proofs.ProcessPipeVectorFilePlan
import Kernel.Proofs.ProcessFilesWriteLeafSelect
import Kernel.Proofs.FamilyVectorIOWriteTop

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessPipeVector
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open SlotModel.VectorIO (Env NoDev pick)
open SlotModel.VectorIO.Writev (Caller AtCopy)
open ProcessFiles.WriteLeaf (Report Body Result)
set_option autoImplicit false

abbrev Reports := InitialWorld → Fin 16 → Report

def Supplies (Q : Reports) : Prop :=
  ∀ {w i o x}, valid w →
    SlotModel.DwordCompare.Write.Source w i (0x123fda0 - 48) 0x202a43 x →
    Body w (i ≠ 0) i (0x123fda0 - 48) 0x202a43 x o (Q w i)

def Outside (w : InitialWorld) (p : Addr) : Prop :=
  Resume.StableByte w p ∧ ¬ SlotModel.StackCopy.KStack p

structure Copied (w : InitialWorld) (i : Fin 16) (t : Addr) (a c : PlatformState) : Prop where
  caller : Caller t 0x200cae (view a)
  env : Env i t (view a)
  small : (view a).regs[1].toNat ≤ 16
  frame : Frame (Outside w) a.cpu.external c.cpu.external
  table : ∃ y z, AtCopy t (view a) y ∧
    UserCopy.Bulk.Result false i (view a).regs[2] (t+64) ((view a).regs[1] <<< 4)
      (t-16) 0x2029ff y z ∧ z.regs[0] = 0 ∧ Frame Inputs z.ram c.cpu.external

structure Element (Q : Reports) (w : InitialWorld) (e : PlatformEnv)
    (i : Fin 16) (o : Fin 128) (t : Addr) (a c : PlatformState) (k : Nat)
    (prev d f : PlatformState) : Prop where
  lt : k < (view a).regs[1].toNat
  frame : Frame (Outside w) prev.cpu.external d.cpu.external
  src : SlotModel.DwordCompare.Write.Source w i (t-48) 0x202a43 (view d)
  fd : (view d).regs[6] = (view a).regs[6]
  base : (view d).regs[2] = memLoad c.cpu.external (t+64 + bump (16*k)) 64
  len : (view d).regs[1] = memLoad c.cpu.external (t+64 + bump (16*k) + 8) 64
  result : SlotModel.HighCert.TrapResult NoDev w e d
    (Result w (view d) i (t-48) 0x202a43 o (Q w i)) f

inductive Earlier (Q : Reports) (w : InitialWorld) (e : PlatformEnv) (i : Fin 16)
    (o : Fin 128) (t : Addr) (a c : PlatformState) : Nat → Addr → PlatformState → Prop
  | start : Earlier Q w e i o t a c 0 0 c
  | next {k acc prev d f} : Earlier Q w e i o t a c k acc prev →
      Element Q w e i o t a c k prev d f → (view f).regs[0].msb = false →
      (view d).regs[1].toNat ≤ (view f).regs[0].toNat →
      Earlier Q w e i o t a c (k+1) (acc + (view f).regs[0]) f

def finishValue (acc v : Addr) : Addr := if v.msb then pick acc v else acc + v

def Payload (Q : Reports) : FileReport := fun w e _ i o _ a _ b =>
  0 < (view b).regs[0].toInt →
    ∃ c k acc prev d f, Copied w i 0x123fda0 a c ∧
      Earlier Q w e i o 0x123fda0 a c k acc prev ∧ acc.toNat ≤ k * 4096 ∧
      Element Q w e i o 0x123fda0 a c k prev d f ∧
      (view b).regs[0] = finishValue acc (view f).regs[0] ∧
      Frame (Outside w) f.cpu.external b.cpu.external

def PayloadPlans : Prop := ∀ {Q : Reports}, Supplies Q → FilePlan (Payload Q)

end Kernel.Proofs.Direct.ProcessPipeVector
