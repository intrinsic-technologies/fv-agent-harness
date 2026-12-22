import Kernel.Proofs.ProcessClockAccess
import Kernel.Proofs.ProcessPipeCallCommit
import Kernel.Proofs.PrepQuietReadPipeRun

namespace Kernel.Proofs.Direct.ProcessPipeCall
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World Kernel.Spec.Statement
open Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.ProcessView hiding Frame
open Kernel.Proofs.Direct.SlotModel.FsRecovery.Close (read_dword)
open Kernel.Proofs.Direct.PrepCopy
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 550000

variable {s : TraceStates} {j l t n : Nat} {i : Fin 16} {p : Rings.Pipe} {wr : Bool}
  {x y : View} {sp ret va : Addr} {m : Ram} {w : InitialWorld}

theorem inaccessible (tree : UserState.Tree (s j).cpu.external i)
    (tables : Frame (SlotInit.pages i) (s j).cpu.external m)
    (small : n ≤ 4096) (bad : UserCopy.Access.result m wr i va (bump n) ≠ 0) :
    ¬ Accessible (s j) i va.toNat n wr := by
  intro good
  apply bad
  rw [UserCopy.Access.result_frame tables,UserCopy.Access.result]
  by_cases empty : bump n = 0
  · rw [ite_eq_left empty]
  have pos : 0 < n := Nat.pos_of_ne_zero (fun eq => empty (by rw [eq]; rfl))
  obtain ⟨fit,allowed⟩ :=
    (SlotModel.ProcessClock.allowedIff (va := va) tree pos wr).mpr good
  have len : (bump n).toNat = n := addr_nat (by omega)
  have bound : va.toNat + (bump n).toNat < 2^64 := by rw [len]; exact fit
  rw [ite_eq_right empty,ite_eq_right (Nat.not_le.mpr bound),
    UserCopy.Leaf.result_eq _ _ _ (UserCopy.Access.nonempty empty bound)]
  exact ite_eq_left allowed

theorem writersZero (h : SlotModel.SysRead.writers (s t).cpu.external (row p) = 0) :
    ramReadU32 (s t).cpu.external (Rings.base p + 8) = 0 := by
  rw [baseEq]
  apply UInt32.toBitVec_inj.mp
  apply BitVec.eq_of_toNat_eq
  have low := (SlotModel.SysRead.writer_area (row p)).1
  have eq := read_dword (s t).cpu.external _ low
  exact eq.symm.trans (congrArg BitVec.toNat h)

theorem readersZero (h : SlotModel.DwordCompare.Write.readers (s t).cpu.external (row p) = 0) :
    ramReadU32 (s t).cpu.external (Rings.base p + 4) = 0 := by
  rw [baseEq,Pipe.base_delta,BitVec.add_comm 0x212960,BitVec.add_assoc]
  apply UInt32.toBitVec_inj.mp
  apply BitVec.eq_of_toNat_eq
  have low := (SlotModel.DwordCompare.Write.pipeField (row p) 0x212964
    (by decide) (by decide)).1
  have eq := read_dword (s t).cpu.external _ low
  exact eq.symm.trans (congrArg BitVec.toNat h)

theorem readAttempt (h : SlotModel.SysRead.PipeResult i (row p) sp ret x y)
    (before : j < t) (after : t < l) (mem : x.ram = (s t).cpu.external)
    (len : x.regs[1] = (s j).cpu.GPR[2]) (va : x.regs[2] = (s j).cpu.GPR[6])
    (tree : UserState.Tree (s j).cpu.external i)
    (tables : Frame (SlotInit.pages i) (s j).cpu.external x.ram) :
    (0 < SlotModel.SysRead.amount x (row p) ∧
      SlotModel.SysRead.Piped i (row p) sp ret (SlotModel.SysRead.amount x (row p)) x y) ∨
    SlotModel.SysRead.Stopped sp ret y.regs[0] x y ∧
      (y.regs[0] = SlotModel.DwordCompare.Write.block ∨
        ((s l).cpu.GPR[0] = y.regs[0] → NoTransfer s i j l p false)) := by
  have count : Rings.count s t p = SlotModel.SysRead.available x.ram (row p) := by
    rw [countEq,mem] <;> rfl
  unfold SlotModel.SysRead.PipeResult at h
  split at h
  · rename_i empty
    refine .inr ⟨by rw [h.back.result]; exact h,.inr fun eq => .inl ⟨eq.trans h.back.result,
      .inl ?_⟩⟩
    rw [← len,empty]
    rfl
  rename_i nz
  split at h
  · rename_i none
    refine .inr ⟨by rw [h.back.result]; exact h,?_⟩
    have out := h.back.result
    unfold SlotModel.SysRead.emptyResult at out
    split at out
    · rename_i gone
      rw [mem] at gone
      exact .inr fun eq => .inl ⟨eq.trans out,.inr
        ⟨rfl,t,before,after,count.trans none,writersZero gone⟩⟩
    · exact .inl out
  rename_i ne
  split at h
  · exact .inl ⟨SlotModel.SysRead.amount_pos nz ne,h⟩
  rename_i bad
  refine .inr ⟨by rw [h.back.result]; exact h,.inr fun eq => .inr (.inl
    ⟨eq.trans h.back.result,t,before,after,?_⟩)⟩
  have no := inaccessible tree tables (SlotModel.SysRead.amount_le x (row p))
    (va := x.regs[2]) (wr := true) bad
  rw [va,SlotModel.SysRead.amount,SlotModel.SysRead.count,len,← count,Nat.min_comm] at no
  exact no

open Kernel.Proofs.Direct.SlotModel.DwordCompare.Write

end Kernel.Proofs.Direct.ProcessPipeCall
