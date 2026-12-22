import Kernel.Proofs.ProcessFilePoolHeaders
import Kernel.Proofs.ProcessOutsidePipeBody

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Pipe2.Pool
open X86 X86.Helpers X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Transport
open Kernel.Proofs.Direct.LoaderBoundary (AvoidCert Avoids)
open Kernel.Proofs.Registry.PC.Avoid (OtherCert markOther)
open Kernel.Proofs.Direct.ProcessFilePool (Headers Slots IncludeHeaders)
open Kernel.Proofs.Direct.FsRun.Create (refs used)
open Kernel.Proofs.Direct.ProcessOutside
open Kernel.Proofs.KernelObjects.FdPipe (procAddr slotAddr)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1700000
set_option pp.structureInstances false
local notation "lm" => Direct.FsRun.lm

def Used (m : Ram) (p : Addr) : Prop :=
  (∃ f : Fin 32, memLoad m (fdAddr lm 1 f) 16 ≠ 0 ∧
    Window (0x20d210 + 912 + 776 + 4*f.val) 2 p) ∨
  ∃ j : Fin 128, refs m j.val ≠ 0 ∧ Window (0x211d60 + 24*j.val) 12 p

theorem Used.headers {m : Ram} {p : Addr} (h : Used m p) : Headers p := by
  rcases h with ⟨f,_,win⟩ | ⟨j,_,win⟩
  · left
    unfold Slots Window
    unfold Window at win
    omega
  right
  unfold Window at win
  omega

def Region (m : Ram) (U : Fin 4 → Prop) (p : Addr) : Prop :=
  Pipe.Release U p ∨ Used m p

def protect (P : Addr → Prop) := IncludeHeaders (Pipe.extend P)
abbrev Release (U : Fin 4 → Prop) := IncludeHeaders (Pipe.Release U)
abbrev All := IncludeHeaders Pipe.All

variable {m : Ram} {U : Fin 4 → Prop} {n : Nat} {x : View} {Q : View → Prop}

theorem allOf {p : Addr} (h : Release U p) : All p :=
  h.elim (fun hp => .inl (Pipe.allOf hp)) Or.inr

theorem ofJournal (h : OtherCert (protect (fun p =>
    Registry.PC.Journal.kept p ∨ Window 0x62a9c0 22 p)) n x Q) :
    OtherCert (Release U) n x Q := by
  apply h.mono
  rintro p ((((r | f) | pas) | inode) | row)
  · exact .inl (.inl (.inl (.inl (FsRecovery.Close.ReleaseP.kept r))))
  · exact .inl (.inl (.inl (.inr f)))
  · exact .inl (.inl (.inr pas))
  · exact .inl (.inr inode)
  exact .inr row

theorem narrow (h : OtherCert (Release U) n x Q) : OtherCert (Region m U) n x Q :=
  h.mono fun _ hp => hp.elim Or.inl (fun row => .inr row.headers)

theorem fromAll (h : OtherCert All n x Q) : OtherCert (Region m U) n x Q :=
  narrow (h.mono fun _ hp => allOf hp)

theorem header {q : Nat} {U : Fin 4 → Prop} {a : Addr} {n : Nat} {v : BitVec n}
    (hq : q < 16)
    (lo : 0x212960 + 0x1018*q ≤ a.toNat) (hi : a.toNat + n/8 ≤ 0x212960 + 0x1018*q + 20)
    (out : ∀ r : Fin 4, r.val = q → ¬ U r) :
    Avoids (Release U) (Write.store a v).journal := by
  apply IncludeHeaders.store (Pipe.header hq lo hi out) (by omega)
  rintro p win (cell | row)
  · unfold Slots Window at cell
    unfold Window at win
    omega
  unfold Window at win
  omega

theorem high {a : Addr} {n : Nat} {v : BitVec n}
    (mac : Separate a (n/8) 0x62a9c6 6) (flag : Separate a (n/8) 0x62a9d8 4)
    (check : decide (0x62a9e2 ≤ a.toNat ∧ a.toNat + n/8 ≤ 2^64) = true) :
    Avoids All (Write.store a v).journal := by
  obtain ⟨lo,hi⟩ := of_decide_eq_true check
  apply IncludeHeaders.store (Pipe.high mac flag check) hi
  rintro p win (cell | row)
  · unfold Slots Window at cell
    unfold Window at win
    omega
  unfold Window at win
  omega

end Kernel.Proofs.Direct.SlotModel.FsRun.Pipe2.Pool

set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

copy_replay Kernel.Proofs.FilePoolPipe [
  Kernel.Proofs.Direct.NetRun.DenialVisit.Widen =>
    Kernel.Proofs.Direct.SlotModel.FsRun.Pipe2.Pool.protect,
  Kernel.Proofs.Direct.SlotModel.VisitDescriptor.PF.ReleaseAll.of =>
    Kernel.Proofs.Direct.SlotModel.FsRun.Pipe2.Pool.allOf,
  Kernel.Proofs.Direct.SlotModel.VisitDescriptor.PF.ReleaseP.ofJournal =>
    Kernel.Proofs.Direct.SlotModel.FsRun.Pipe2.Pool.ofJournal,
  Kernel.Proofs.Direct.SlotModel.VisitDescriptor.PF.avoid_pipeRow =>
    Kernel.Proofs.Direct.SlotModel.FsRun.Pipe2.Pool.header,
  Kernel.Proofs.Direct.SlotModel.VisitDescriptor.PF.avoid_high =>
    Kernel.Proofs.Direct.SlotModel.FsRun.Pipe2.Pool.high
] in Kernel.Proofs.Direct.SlotModel.VisitDescriptor.PF.frontA
  Kernel.Proofs.Direct.SlotModel.VisitDescriptor.PF.flagsBad
  Kernel.Proofs.Direct.SlotModel.VisitDescriptor.PF.scansA
  Kernel.Proofs.Direct.SlotModel.VisitDescriptor.PF.outsA
  Kernel.Proofs.Direct.SlotModel.VisitDescriptor.PF.probeHeaderA
  Kernel.Proofs.Direct.SlotModel.VisitDescriptor.PF.saveReaderA
  Kernel.Proofs.Direct.SlotModel.VisitDescriptor.PF.saveWriterA
  Kernel.Proofs.Direct.SlotModel.VisitDescriptor.PF.enteredA
  Kernel.Proofs.Direct.SlotModel.VisitDescriptor.PF.prepCall
  Kernel.Proofs.Direct.SlotModel.VisitDescriptor.PF.resultA
