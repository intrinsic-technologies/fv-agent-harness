import Kernel.Proofs.FsRecoverySysCloseChannels
import Kernel.Proofs.SlotModelTables

namespace Kernel.Proofs.Direct.SlotModel.FsRecovery.Close
open X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Transport
open Kernel.Proofs.KernelObjects.FdPipe.Linked
open Kernel.Proofs.Direct.FsRun (Records TableBytes linked_pipe pipe_nat)
set_option autoImplicit false
set_option maxHeartbeats 310000
set_option maxRecDepth 8192
local notation "lm" => KernelLinkMap.pinned

variable {m n : Ram} {off : Nat} {p : Fin 16} {w : InitialWorld} {e : PlatformEnv}
  {sig : SignalSchedule} {k : Nat} {b c : PlatformState} {o : StepObs} {op : Form}

theorem used_count (m : Ram) (p : Fin 4) :
    ramReadU32 m (pipeAddr lm p.val) = 1 ↔ count m p.val 0 = 1 := by
  have base := pipe_nat (p := p.val) (by omega)
  rw [count,linked_pipe,BitVec.add_zero]
  have val := read_dword m (pipeAddr lm p.val) (by rw [base]; omega)
  constructor
  · intro h
    exact BitVec.eq_of_toNat_eq (val.trans (congrArg UInt32.toNat h))
  intro h
  exact UInt32.toNat_inj.mp (val.symm.trans (congrArg BitVec.toNat h))

theorem NoAllocation.away {a : Addr} {width : Nat} (m : Ram) (v : BitVec width)
    (low : a.toNat + width / 8 ≤ 2^64)
    (sep : ∀ q : Fin 4, a.toNat + width / 8 ≤ 0x212960 + 0x1018*q.val ∨
      0x212960 + 0x1018*q.val + 4 ≤ a.toNat) : NoAllocation m (memStore m a v) := by
  intro q h
  rw [used_count,count] at h ⊢
  have bounds := pipeField_toNat (i := q.val) (off := 0) (by omega)
  have disjoint := sep q
  rw [load_apart _ low (by omega) (by omega)] at h
  exact h

theorem NoAllocation.decrement (m : Ram) (p : Fin 16) (which : off = 4 ∨ off = 8) :
    NoAllocation m (reduce m p.val off) := by
  have loc := pipeField_toNat (i := p.val) (off := off) (by omega)
  unfold reduce
  exact NoAllocation.away _ _ (by omega) (fun _ => by omega)

theorem NoAllocation.clear_used (m : Ram) (p : Fin 16) :
    NoAllocation m (memStore m (pipeField p.val 0) 0#32) := by
  intro q h
  rw [used_count,count] at h ⊢
  by_cases eq : q.val = p.val
  · rw [eq,memLoad_memStore_same _ _ _ (by decide) (by decide)] at h
    contradiction
  have dest := pipeField_toNat (i := p.val) (off := 0) (by omega)
  have read := pipeField_toNat (i := q.val) (off := 0) (by omega)
  rw [load_apart _ (by omega) (by omega) (by omega)] at h
  exact h

theorem NoAllocation.clear_cursors (m : Ram) (p : Fin 16) :
    NoAllocation m (memStore m (pipeField p.val 12) 0#64) := by
  have loc := pipeField_toNat (i := p.val) (off := 12) (by omega)
  exact NoAllocation.away _ _ (by omega) (fun _ => by omega)

theorem NoAllocation.pipe (m : Ram) (p : Fin 16) (which : off = 4 ∨ off = 8) :
    NoAllocation m (pipeMemory m p.val off) := by
  have dec := NoAllocation.decrement m p which
  simp only [pipeMemory]
  split
  · exact (dec.trans (.clear_used _ p)).trans (.clear_cursors _ p)
  exact dec

end Kernel.Proofs.Direct.SlotModel.FsRecovery.Close
