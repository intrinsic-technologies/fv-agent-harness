import Kernel.Proofs.ProcessFilesReadAdvance
import Kernel.Proofs.ProcessFilesReadBuffer

namespace Kernel.Proofs.Direct.SlotModel.SysRead
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Transport
open Kernel.Proofs.Direct.ProcessFiles (Delivered BufferData bufferArgs)
open Kernel.Proofs.Direct.SlotModel.SysTransition (phys_kstack)
open Kernel.Proofs.FileReplay.Kernel.Proofs.Direct.SlotModel.StackCopyU.Local.Kernel.Proofs.Direct.SlotModel.SysRead.Secure (guardFileX)
open Kernel.Proofs.FileReplay.Kernel.Proofs.Direct.SlotModel.StackCopyU.Local.Kernel.Proofs.Direct.SlotModel.StackCopyS.Local.Kernel.Proofs.Direct.SlotModel.SysRead.Secure (fetch_fileTC)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
local notation "lm" => KernelLinkMap.pinned

variable {w : InitialWorld} {C : Prop} {s ret : Addr} {x y z : View} {i : Fin 16} {j : Fin 128}

theorem bufferWithData (hw : valid w) (h : Caller s ret x) (st : Stack s) (ctx : Resident x.ram i)
    (arg : x.regs[7] = proc lm i) (src : FsRun.Read.Source w x (inode x.ram j))
    (g : FileReady s ret j x y) :
    ReadTrack w C i (5+(readCost x j+5)) y
      (fun t => FileBuffer i s ret j x t ∧ BufferData x j t.ram) := by
  have pc : y.pc = 0x2026ba := g.pc.trans (ite_eq_left rfl)
  refine HighCert.FileTrack.bind (Kernel.Proofs.FileReplay.Kernel.Proofs.Direct.SlotModel.StackCopyU.Local.Kernel.Proofs.Direct.SlotModel.StackCopyS.Local.Kernel.Proofs.Direct.SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.SysTransition.PhysLocal.Kernel.Proofs.Direct.SlotModel.SysRead.call_fileTameP (j := j) st pc g.sp g.ptrReg) ?_
  intro z c
  refine HighCert.FileTrack.bind (fetch_fileTC hw st ctx src g c) ?_
  intro u r
  exact HighCert.FileTrack.ofStack (bufferArgs h st src g c r arg) phys_kstack

def ReadCommit (i : Fin 16) (j : Fin 128) (s ret : Addr) (x z : View) : Prop :=
  FileResult i j s ret x z ∧ (0 ≤ z.regs[0].toInt → Delivered x j i z.ram)

theorem commitWithData (hw : valid w) (Ci : C → i ≠ 0) (h : Caller s ret x) (st : Stack s)
    (ctx : Resident x.ram i) (arg : x.regs[7] = proc lm i)
    (src : FsRun.Read.Source w x (inode x.ram j)) :
    ∃ k, ∀ {y : View}, y.pc = 0x202672 → Args s x j y →
      ReadTrack w C i k y (ReadCommit i j s ret x) := by
  by_cases bad : mode x.ram j = 1
  · refine ⟨13,?_⟩
    intro y pc a
    refine (HighCert.FileTrack.ofStack (Kernel.Proofs.FileReplay.Kernel.Proofs.Direct.SlotModel.StackCopyU.Local.Kernel.Proofs.Direct.SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.SysRead.write_only h st pc a bad) phys_kstack).weaken ?_
    rintro z ⟨back,mem⟩
    refine ⟨?_,?_⟩
    · rw [FileResult,ite_eq_left bad]
      exact Stopped.spilled h st back mem
    rw [back.result]
    intro pos
    exact False.elim ((by decide : ¬ 0 ≤ Direct.FsRun.BadFd.ebadf.toInt) pos)
  obtain ⟨k,run⟩ := guardFileX h st ctx arg (openFileAddr lm j.val) (bump (count x))
  by_cases ok : permitted x i (count x) = 0
  · obtain ⟨n,go⟩ := copyWithData hw Ci h st ctx j
    refine ⟨4+(k+((5+(readCost x j+5))+n)),?_⟩
    intro y pc a
    refine HighCert.FileTrack.bind (HighCert.FileTrack.ofStack (Kernel.Proofs.FileReplay.Kernel.Proofs.Direct.SlotModel.StackCopyU.Local.Kernel.Proofs.Direct.SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.SysRead.before_file h st pc a bad) phys_kstack) ?_
    intro z b
    refine HighCert.FileTrack.bind (HighCert.FileTrack.ofStack (run b) phys_kstack) ?_
    intro u g
    change Guarded true s ret (openFileAddr lm j.val) (bump (count x))
      (permitted x i (count x)) x u at g
    rw [ok] at g
    refine HighCert.FileTrack.bind (bufferWithData hw h st ctx arg src g) ?_
    rintro v ⟨f,data⟩
    refine (go f data).weaken ?_
    rintro t ⟨r,p⟩
    exact ⟨by rw [FileResult,ite_eq_right bad,ite_eq_left ok]; exact r,p⟩
  · refine ⟨4+(k+8),?_⟩
    intro y pc a
    refine HighCert.FileTrack.bind (HighCert.FileTrack.ofStack (Kernel.Proofs.FileReplay.Kernel.Proofs.Direct.SlotModel.StackCopyU.Local.Kernel.Proofs.Direct.SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.SysRead.before_file h st pc a bad) phys_kstack) ?_
    intro z b
    refine HighCert.FileTrack.bind (HighCert.FileTrack.ofStack (run b) phys_kstack) ?_
    intro u g
    refine (HighCert.FileTrack.ofStack (Kernel.Proofs.FileReplay.Kernel.Proofs.Direct.SlotModel.StackCopyU.Local.Kernel.Proofs.Direct.SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.SysRead.Guarded.rejected g h st ok) phys_kstack).weaken ?_
    intro t r
    refine ⟨by rw [FileResult,ite_eq_right bad,ite_eq_right ok]; exact r,?_⟩
    rw [r.back.result]
    exact fun pos => False.elim ((by decide : ¬ 0 ≤ Direct.UserCopy.Leaf.fault.toInt) pos)

end Kernel.Proofs.Direct.SlotModel.SysRead
