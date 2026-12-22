import Kernel.Proofs.ProcessFilePoolPipeFrame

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

variable {m : Ram} {U : Fin 4 → Prop} {x : View}

theorem avoidUsed {n : Nat} {a : Addr} {v : BitVec n}
    (old : Avoids Pipe.All (Write.store a v).journal)
    (bound : a.toNat + n/8 ≤ 2^64)
    (away : ∀ p, Window a.toNat (n/8) p → ¬ Used m p) :
    Avoids (Region m U) (Write.store a v).journal := by
  have extra : Avoids (Used m) (Write.store a v).journal := .store old.1 away bound
  exact ⟨old.1,fun p b mem hp =>
    hp.elim (fun h => old.2 p b mem (Pipe.allOf h)) (extra.2 p b mem)⟩

theorem storeRow {j n : Nat} {a : Addr} {v : BitVec n}
    (hj : j < 128) (vacant : refs m j = 0)
    (lo : 0x211d60 + 24*j ≤ a.toNat) (hi : a.toNat + n/8 ≤ 0x211d60 + 24*j + 24) :
    Avoids (Region m U) (Write.store a v).journal := by
  apply avoidUsed (Pipe.file (by omega) (by omega)) (by omega)
  rintro p win (⟨f,_,cell⟩ | ⟨k,live,row⟩)
  · unfold Window at cell win
    omega
  have ne : k.val ≠ j := by
    intro eq
    rw [eq] at live
    exact live vacant
  unfold Window at row win
  omega

theorem hitA (initial : Ram) {w : Bool} {j p : Nat} {y : View} (hi : j < 128)
    (h : Direct.FsRun.Create.Checked x w j y) (free : Direct.FsRun.Create.refs x.ram j = 0)
    (vacant : refs initial j = 0)
    (idx : x.regs[9] = bump p)
    (source : if w then x.regs[8] = 0x400000001 else x.regs[2] = 0x300000001) :
    OtherCert (Region initial U) 7 y (Direct.FsRun.Create.Allocated x j p w) := by
  have base := Direct.FsRun.file_nat (j := j) hi
  have area : Inside Workspace (openFileAddr lm j) 24 :=
    ⟨by omega,by omega,fun b l u => .inl ⟨by omega,by omega⟩⟩
  have e8 : (openFileAddr lm j + 8#64).toNat = (openFileAddr lm j).toNat + 8 := addr_sum _ 8 (by omega)
  have e12 : (openFileAddr lm j + 12#64).toNat = (openFileAddr lm j).toNat + 12 :=
    addr_sum _ 12 (by omega)
  have e16 : (openFileAddr lm j + 16#64).toNat = (openFileAddr lm j).toNat + 16 :=
    addr_sum _ 16 (by omega)
  have pipe := (h.rest 9 (by decide) (by decide)).trans idx
  have zero : y.regs[15] = 0 := by rw [h.word,free]; rfl
  cases w
  · have pc : y.pc = 0x202488 := h.pc.trans (ite_eq_left free)
    have value := (h.rest 2 (by decide) (by decide)).trans
      (show x.regs[2] = 0x300000001 from source)
    apply AvoidCert.atPc pc
    slot_avoid_step (markOther _ _ FsRun.Create.ip202488 rfl Kernel.Proofs.Registry.PC.Mx.unchanged rfl) with [h.ptr,value,h.ram]
    · simpa using area.sub 0 8 (by decide)
    · exact storeRow hi vacant (by omega) (by omega)
    slot_avoid_step (markOther _ _ FsRun.Create.ip20248b rfl Kernel.Proofs.Registry.PC.Mx.unchanged rfl) with
      [SlotModel.Form.store32X,h.ptr,pipe,Direct.FsRun.Create.low32]
    · exact area.sub 8 4 (by decide)
    · exact storeRow hi vacant (by rw [e8]; omega) (by rw [e8]; omega)
    slot_avoid_step (markOther _ _ FsRun.Create.ip20248f rfl Kernel.Proofs.Registry.PC.Mx.unchanged rfl) with
      [SlotModel.Form.storeImm32,h.ptr]
    · exact area.sub 12 4 (by decide)
    · exact storeRow hi vacant (by rw [e12]; omega) (by rw [e12]; omega)
    slot_avoid_step (markOther _ _ FsRun.Create.ip202497 rfl Kernel.Proofs.Registry.PC.Mx.unchanged rfl) with [h.ptr]
    · exact area.sub 16 8 (by decide)
    · exact storeRow hi vacant (by rw [e16]; omega) (by rw [e16]; omega)
    slot_avoid_step (markOther _ _ FsRun.Create.ip20249f rfl Kernel.Proofs.Registry.PC.Mx.unchanged rfl) with [h.index]
    slot_avoid_step (markOther _ _ FsRun.Create.ip2024a2 rfl Kernel.Proofs.Registry.PC.Mx.unchanged rfl) with [PrepMap.test32X,zero]
    refine AvoidCert.jcc (markOther _ _ FsRun.Create.ip2024a5 rfl Kernel.Proofs.Registry.PC.Mx.unchanged rfl) 0x2024be 0x2024a7
      (by decide +kernel) rfl (by decide) rfl ?_
    all_goals try direct_normalize
    apply AvoidCert.done
    refine ⟨?_,?_,?_,rfl⟩
    · rfl
    · simp
    · intro k hk freeReg
      have a : 3 ≠ k := fun eq => freeReg (by simp [eq])
      have b : k ∉ [11,14,15] := fun mem => freeReg (List.mem_cons_of_mem _ mem)
      simpa [a] using h.rest k hk b
  · have pc : y.pc = 0x2024d8 := h.pc.trans (ite_eq_left free)
    have value := (h.rest 8 (by decide) (by decide)).trans
      (show x.regs[8] = 0x400000001 from source)
    apply AvoidCert.atPc pc
    slot_avoid_step (markOther _ _ FsRun.Create.ip2024d8 rfl Kernel.Proofs.Registry.PC.Mx.unchanged rfl) with [h.ptr,value,h.ram]
    · simpa using area.sub 0 8 (by decide)
    · exact storeRow hi vacant (by omega) (by omega)
    slot_avoid_step (markOther _ _ FsRun.Create.ip2024db rfl Kernel.Proofs.Registry.PC.Mx.unchanged rfl) with
      [SlotModel.Form.store32X,h.ptr,pipe,Direct.FsRun.Create.low32]
    · exact area.sub 8 4 (by decide)
    · exact storeRow hi vacant (by rw [e8]; omega) (by rw [e8]; omega)
    slot_avoid_step (markOther _ _ FsRun.Create.ip2024df rfl Kernel.Proofs.Registry.PC.Mx.unchanged rfl) with
      [SlotModel.Form.storeImm32,h.ptr]
    · exact area.sub 12 4 (by decide)
    · exact storeRow hi vacant (by rw [e12]; omega) (by rw [e12]; omega)
    slot_avoid_step (markOther _ _ FsRun.Create.ip2024e7 rfl Kernel.Proofs.Registry.PC.Mx.unchanged rfl) with [h.ptr]
    · exact area.sub 16 8 (by decide)
    · exact storeRow hi vacant (by rw [e16]; omega) (by rw [e16]; omega)
    slot_avoid_step (markOther _ _ FsRun.Create.ip2024ef rfl Kernel.Proofs.Registry.PC.Mx.unchanged rfl) with [h.index]
    slot_avoid_step (markOther _ _ FsRun.Create.ip2024f2 rfl Kernel.Proofs.Registry.PC.Mx.unchanged rfl) with [PrepMap.test32X,zero]
    refine AvoidCert.jcc32 (markOther _ _ FsRun.Create.ip2024f5 rfl Kernel.Proofs.Registry.PC.Mx.unchanged rfl) 0x202423 0x2024fb
      (by decide +kernel) (by decide) (by decide) rfl ?_
    all_goals try direct_normalize
    apply AvoidCert.done
    refine ⟨?_,?_,?_,rfl⟩
    · rfl
    · simp
    · intro k hk freeReg
      have a : 3 ≠ k := fun eq => freeReg (by simp [eq])
      have b : k ∉ [11,14,15] := fun mem => freeReg (List.mem_cons_of_mem _ mem)
      simpa [a] using h.rest k hk b

end Kernel.Proofs.Direct.SlotModel.FsRun.Pipe2.Pool
