import Kernel.Proofs.UserMapRunLayout
import Kernel.Proofs.FsRunEnds
import Kernel.Proofs.TrapLandingDispatch
import Kernel.Proofs.FsRunPool
import Kernel.Proofs.KernelObjects.Ramfs.Invariants
import Kernel.Proofs.RegistryRun
import Kernel.Proofs.UserFaultCaller
import Kernel.Proofs.UserRunFrame

namespace Kernel.Proofs.Direct.SlotModel.FaultDispatch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.KernelObjects.FdPipe Kernel.Proofs.SymbolRegions
open Kernel.Proofs.Direct.ProcessRun (fieldAddr)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
set_option pp.structureInstances false
set_option pp.maxSteps 320

variable {m n : Ram} {p : Addr} {x y : View} {i : Fin 16} {j : Fin 32} {v : Int}

def records (p : Addr) : Prop := 0x20d000 ≤ p.toNat ∧ p.toNat < 0x629300

theorem records.input (h : records p) : Trap.Inputs p := by
  left
  by_cases lo : p.toNat < 0x20d210
  · exact .inr (.inr (.inl ⟨h.1,lo⟩))
  · exact Workspace.input (.inl ⟨by omega, Nat.lt_trans h.2 (by decide)⟩)

theorem records.stable (h : records p) : UserRun.Stable i p := by
  left
  change 0x200000 ≤ p.toNat ∧ p.toNat < 0x1200000
  unfold records at h
  omega

theorem records.handler (h : TrapLanding.Handler v x y) : Frame records x.ram y.ram := by
  apply h.frame.mono
  intro p hp
  unfold records at hp
  unfold Window
  omega

theorem AtExit.records (h : AtExit i j x y) : Frame records x.ram y.ram := by
  apply h.frame.mono
  intro p hp
  refine ⟨hp.input,?_⟩
  unfold FaultDispatch.records at hp
  unfold Window
  omega

theorem AtSchedule.records (h : AtSchedule x y) : Frame records x.ram y.ram :=
  h.frame.mono fun _ hp => hp.input

theorem records.tables (fr : Frame records m n) : X86Proofs.Refine.AgreeOn Registry.tables m n := by
  have lo : ∀ r ∈ Registry.tables, 0x20d000 ≤ r.start := by decide
  intro r hr k hk
  refine (fr _ ⟨?_,Registry.table_byte hr hk⟩).symm
  have bound := Registry.tables_below r hr
  rw [addr_nat (by omega)]
  exact Nat.le_trans (lo _ hr) (Nat.le_add_right _ _)

theorem records.file (fr : Frame records m n) (a : Fin 128) :
    openFile n a = openFile m a := by
  have same (off : Nat) (ho : off ≤ 8) :
      memLoad n (Linked.fileField a off) 32 = memLoad m (Linked.fileField a off) 32 := by
    apply fr.load
    unfold Inside records
    rw [Linked.fileField_toNat (by omega)]
    exact ⟨by omega,by omega,fun _ lo hi => ⟨by omega,by omega⟩⟩
  rw [Linked.openFile_eq,Linked.openFile_eq,same 0 (by decide),same 4 (by decide),same 8 (by decide)]

theorem records.pipe (fr : Frame records m n) (a : Fin 16) :
    pipeHeader n a = pipeHeader m a := by
  have same (off : Nat) (ho : off ≤ 16) :
      memLoad n (Linked.pipeField a off) 32 = memLoad m (Linked.pipeField a off) 32 := by
    apply fr.load
    unfold Inside records
    rw [Linked.pipeField_toNat (by omega)]
    exact ⟨by omega,by omega,fun _ lo hi => ⟨by omega,by omega⟩⟩
  rw [Linked.pipeHeader_eq,Linked.pipeHeader_eq,same 0 (by decide),same 4 (by decide),
    same 8 (by decide),same 12 (by decide),same 16 (by decide)]

theorem records.ends (fr : Frame records m n) (old : FsRun.Ends m) : FsRun.Ends n := by
  apply old.keep
  · intro a
    rw [records.file fr]
    exact ⟨Iff.rfl,rfl,rfl⟩
  · intro a
    rw [records.pipe fr]
    exact ⟨rfl,rfl,rfl⟩

theorem records.cwd (fr : Frame records m n) (a : Fin 16) :
    memLoad n (fieldAddr a 724) 32 = memLoad m (fieldAddr a 724) 32 := by
  apply fr.load
  unfold Inside records
  rw [Direct.ProcessRun.field_nat a (by decide)]
  exact ⟨by omega,by omega,fun _ lo hi => ⟨by omega,by omega⟩⟩

structure Resources (i : Fin 16) (m : Ram) : Prop where
  layout : UserMap.LayoutWords m
  paging : Paging.LayoutWords m
  cwd : (memLoad m (fieldAddr i 724) 32).toNat < 256
  fd : FdTables m
  balanced : FsRun.Balanced m
  ends : FsRun.Ends m
  ramfs : KernelObjects.Ramfs.RamfsInv FsRun.poolWords m

theorem Resources.frame (h : Resources i m) (fr : Frame records m n) : Resources i n := by
  have same := records.tables fr
  refine ⟨h.layout.frame (fr.mono ?_),h.paging.frame (fr.mono ?_),?_,
    h.fd.stable (same.of_subset Registry.fd_support),Registry.balanced_of_tables h.balanced same,
    records.ends fr h.ends,h.ramfs.of_agreeOn (same.of_subset Registry.ramfs_support)⟩
  · intro p hp
    unfold UserMap.layoutArea Window at hp
    unfold records
    omega
  · intro p hp
    unfold inData at hp
    unfold records
    omega
  · rw [records.cwd fr]
    exact h.cwd

end Kernel.Proofs.Direct.SlotModel.FaultDispatch
