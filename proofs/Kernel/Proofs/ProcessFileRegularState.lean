import Kernel.Proofs.ProcessFileRegular

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles.Regular
open X86 X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World Kernel.Spec.Statement
open Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
open SlotModel.SysTransition (IssuedCall)
open Kernel.Proofs.KernelObjects.Ramfs
open Kernel.Proofs.KernelObjects.FdPipe (openFile)
open SlotModel.DwordCompare.Write (position)
open ProcessView.Files (Description Inode)
set_option autoImplicit false

structure NextUser (s : TraceStates) (j l : Nat) : Prop where
  order : j < l
  user : (s l).cpu.CPL = 3
  away : ∀ k, j < k → k < l → (s k).cpu.CPL ≠ 3

def AtStart (P : Ram → Prop) : Prop :=
  ∀ {w e sig b j}, Booted pin w e b →
    Kernel.Proofs.Checked.FirstUser (traceWith e sig b) j →
    P (traceWith e sig b j).cpu.external

def AtUser (P : Ram → Prop) : Prop :=
  ∀ {w e sig b j}, Booted pin w e b → CoveredPrefix e sig b j →
    (traceWith e sig b j).cpu.CPL = 3 → P (traceWith e sig b j).cpu.external

def Framed (P : Ram → Prop) : Prop :=
  ∀ {m n}, Frame FsRun.Records m n → P m → P n

def CallRow (P : Ram → Prop) (which : Nat → Prop) : Prop :=
  ∀ {w e sig b j i n ip l}, PhysicalEntry LiveQueueVisits w e sig b j i →
    IssuedCall w e sig b j i n ip → which (regRax (traceWith e sig b j).cpu).toNat →
    CoveredPrefix e sig b l → NextUser (traceWith e sig b) j l →
    P (traceWith e sig b j).cpu.external → P (traceWith e sig b l).cpu.external

def TrapRow (P : Ram → Prop) : Prop :=
  ∀ {w e sig b j i l}, PhysicalEntry LiveQueueVisits w e sig b j i →
    UserRun.AtTrap w sig (j+1) i (traceWith e sig b (j+1)) →
    CoveredPrefix e sig b l → NextUser (traceWith e sig b) j l →
    P (traceWith e sig b j).cpu.external → P (traceWith e sig b l).cpu.external

def Node (m : Ram) (u : Inode) : Prop :=
  inoMode m u.val &&& 0xf000 = 0x8000 ∨
    (inoMode m u.val &&& 0xf000 = 0x4000 ∧ inoSize m u.val = 0)

def Row (m : Ram) (k : Description) (u : Inode) : Prop :=
  (ofKind m k.val = 1 →
    inoMode m u.val &&& 0xf000 = 0x8000 ∧ (position m k).toNat < 2^63) ∧
  (ofKind m k.val = 2 → inoMode m u.val &&& 0xf000 = 0x4000)

structure Tables (m : Ram) : Prop where
  nodes : ∀ u : Inode, u = 0 ∨ inoId m u.val ≠ 0 → Node m u
  rows : ∀ k : Description, (openFile m k).refs ≠ 0 →
    ∀ u : Inode, (ofObj m k.val).toNat = u.val → Row m k u

def Handler (select : Nat → Prop) : Prop := CallRow Tables select

def Fault : Prop := TrapRow Tables

def UserTables : Prop := AtUser Tables

end Kernel.Proofs.Direct.ProcessFiles.Regular
