import Kernel.Proofs.FsSyscallPipe2Lift
import Kernel.Proofs.FsSyscallPipe2Entry
import Kernel.Proofs.FsRunCreate
import Kernel.Proofs.FsSyscallPutPipe
import Kernel.Proofs.FsSyscallPutRefs

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Pipe2
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Transport
open Kernel.Proofs.Direct.LoaderBoundary (AvoidCert Avoids)
open Kernel.Proofs.Registry.PC.Mx (mark unchanged)
open Kernel.Proofs.Direct.SlotModel.FsRecovery.Close (ReleaseAll ReleaseP avoid_fileArea)
open Kernel.Proofs.Direct.SlotModel.SysSeek.Body (avoid_high)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
local notation "lm" => Direct.FsRun.lm

variable {x : View} {q : Nat} {U : Fin 4 → Prop}

theorem Avoids.sub {P Q : Addr → Prop} {xs : List (Addr × UInt8)} (h : Avoids P xs)
    (sub : ∀ p, Q p → P p) : Avoids Q xs :=
  ⟨h.1,fun p v mem hq => h.2 p v mem (sub p hq)⟩

theorem avoid_pipeRow {a : Addr} {n : Nat} {v : BitVec n} (hq : q < 16)
    (lo : 0x212960 + 0x1018*q ≤ a.toNat) (hi : a.toNat + n/8 ≤ 0x212960 + 0x1018*q + 20)
    (out : ∀ r : Fin 4, r.val = q → ¬ U r) :
    Avoids (ReleaseP U) (Write.store a v).journal := by
  refine .store (.store ?_ ?_) ?_ (by omega)
  · unfold Separate
    simp only [BitVec.reduceToNat]
    omega
  · unfold Separate
    simp only [BitVec.reduceToNat]
    omega
  · rintro p hp (⟨k,role⟩ | ⟨r,hr,used⟩)
    · have := k.isLt
      unfold Window at hp role
      omega
    · by_cases same : r.val = q
      · exact out r same hr
      · have := r.isLt
        unfold BootRow Window at hp used
        omega

theorem enterA (pc : x.pc = 0x2023f0) (sp : x.regs[4] = 0x123fec8) :
    ACert 10 x (Direct.FsRun.Create.Entered 0x123fea8 x) := by
  apply AvoidCert.atPc pc
  slot_avoid_step (mark _ _ FsRun.Create.ip2023f0 rfl unchanged) with [sp]
  · slot_guard [sp]
  · exact avoid_high (by decide) (by decide) (by decide)
  slot_avoid_step (mark _ _ FsRun.Create.ip2023f1 rfl unchanged) with [sp]
  slot_avoid_step (mark _ _ FsRun.Create.ip2023f4 rfl unchanged) with [sp]
  · slot_guard [sp]
  · exact avoid_high (by decide) (by decide) (by decide)
  slot_avoid_step (mark _ _ FsRun.Create.ip2023f6 rfl unchanged) with [sp]
  · slot_guard [sp]
  · exact avoid_high (by decide) (by decide) (by decide)
  slot_avoid_step (mark _ _ FsRun.Create.ip2023f8 rfl unchanged) with [sp]
  · slot_guard [sp]
  · exact avoid_high (by decide) (by decide) (by decide)
  slot_avoid_step (mark _ _ FsRun.Create.ip2023f9 rfl unchanged) with [Direct.Form.imm64]
  slot_avoid_step (mark _ _ FsRun.Create.ip202403 rfl unchanged) with [Direct.Form.imm64]
  slot_avoid_step (mark _ _ FsRun.Create.ip20240d rfl unchanged) with [Direct.Form.imm64]
  slot_avoid_step (mark _ _ FsRun.Create.ip202417 rfl unchanged) with [PrepCert.Form.xor32X]
  refine AvoidCert.jump (mark _ _ FsRun.Create.ip20241a rfl unchanged) 0x20243b
    (by decide +kernel) (by decide) rfl ?_
  apply AvoidCert.done
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_⟩
  · simp
  · simp
  · simp
  · simp
  · simp
  · intro j hj free
    simp at free
    obtain ⟨a,b,c,d,e,f⟩ := free
    simp [Ne.symm a,Ne.symm b,Ne.symm c,Ne.symm d,Ne.symm e,Ne.symm f]
  · simp [Direct.FsRun.Create.saved]

theorem ip202455F : Site 0x202455 (FsRecovery.Fork.storeImm32 (.base 3 .none) 1) :=
  ⟨FsRecovery.Fork.storeImm32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    FsRecovery.Fork.storeImm32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem headerA (pc : x.pc = 0x20244e) (hq : q < 16)
    (off : x.regs[11] = Direct.FsRun.Create.delta q) (counters : x.regs[1] = 0x100000001)
    (out : ∀ r : Fin 4, r.val = q → ¬ U r) :
    Kernel.Proofs.Registry.PC.Avoid.Cert (ReleaseP U) 7 x (fun y => y.pc = 0x202480 ∧
      y.regs[11] = 0x211d60 ∧ y.regs[14] = 0 ∧ KeepsRegs [3,11,14] x.regs y.regs ∧
      y.ram = Direct.FsRun.writeHeader x.ram (pipeAddr lm q)) := by
  have base := Direct.FsRun.pipe_nat hq
  have area : Inside Workspace (pipeAddr lm q) 20 :=
    ⟨by omega,by omega,fun b l u => .inl ⟨by omega,by omega⟩⟩
  have four : Direct.FsRun.Create.delta q + 0x212964#64 = pipeAddr lm q + 4 := by
    rw [← Direct.FsRun.Create.pipe_address,BitVec.add_assoc]; rfl
  have twelve : Direct.FsRun.Create.delta q + 0x21296c#64 = pipeAddr lm q + 12 := by
    rw [← Direct.FsRun.Create.pipe_address,BitVec.add_assoc]; rfl
  have n4 : (pipeAddr lm q + 4#64).toNat = (pipeAddr lm q).toNat + 4 := addr_sum _ 4 (by omega)
  have n12 : (pipeAddr lm q + 12#64).toNat = (pipeAddr lm q).toNat + 12 := addr_sum _ 12 (by omega)
  apply AvoidCert.atPc pc
  slot_avoid_step (mark _ _ FsRun.Create.ip20244e rfl unchanged) with
    [off,Direct.FsRun.Create.pipe_address]
  slot_avoid_step (mark _ _ ip202455F rfl unchanged) with [FsRecovery.Fork.storeImm32]
  · simpa using area.sub 0 4 (by decide)
  · exact avoid_pipeRow hq (by omega) (by omega) out
  slot_avoid_step (mark _ _ FsRun.Create.ip20245b rfl unchanged) with [off,four,counters]
  · exact area.sub 4 8 (by decide)
  · exact avoid_pipeRow hq (by rw [n4]; omega) (by rw [n4]; omega) out
  slot_avoid_step (mark _ _ FsRun.Create.ip202462 rfl unchanged) with [off,twelve]
  · exact area.sub 12 8 (by decide)
  · exact avoid_pipeRow hq (by rw [n12]; omega) (by rw [n12]; omega) out
  slot_avoid_step (mark _ _ FsRun.Create.ip20246d rfl unchanged) with [Direct.Form.imm32X]
  slot_avoid_step (mark _ _ FsRun.Create.ip202473 rfl unchanged) with [PrepCert.Form.xor32X]
  slot_avoid_step (mark _ _ FsRun.Create.ip202476 rfl unchanged) with [Direct.Form.nop]
  apply AvoidCert.done
  refine ⟨rfl,?_,?_,?_,rfl⟩
  · simp
  · simp
  · intro j hj free
    simp at free
    obtain ⟨u,v,w⟩ := free
    simp [Ne.symm u,Ne.symm v,Ne.symm w]

theorem hitA {w : Bool} {j p : Nat} {y : View} (hi : j < 128)
    (h : Direct.FsRun.Create.Checked x w j y) (free : Direct.FsRun.Create.refs x.ram j = 0)
    (idx : x.regs[9] = bump p)
    (source : if w then x.regs[8] = 0x400000001 else x.regs[2] = 0x300000001) :
    ACert 7 y (Direct.FsRun.Create.Allocated x j p w) := by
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
    slot_avoid_step (mark _ _ FsRun.Create.ip202488 rfl unchanged) with [h.ptr,value,h.ram]
    · simpa using area.sub 0 8 (by decide)
    · exact avoid_fileArea (by omega) (by omega)
    slot_avoid_step (mark _ _ FsRun.Create.ip20248b rfl unchanged) with
      [SlotModel.Form.store32X,h.ptr,pipe,Direct.FsRun.Create.low32]
    · exact area.sub 8 4 (by decide)
    · exact avoid_fileArea (by rw [e8]; omega) (by rw [e8]; omega)
    slot_avoid_step (mark _ _ FsRun.Create.ip20248f rfl unchanged) with
      [SlotModel.Form.storeImm32,h.ptr]
    · exact area.sub 12 4 (by decide)
    · exact avoid_fileArea (by rw [e12]; omega) (by rw [e12]; omega)
    slot_avoid_step (mark _ _ FsRun.Create.ip202497 rfl unchanged) with [h.ptr]
    · exact area.sub 16 8 (by decide)
    · exact avoid_fileArea (by rw [e16]; omega) (by rw [e16]; omega)
    slot_avoid_step (mark _ _ FsRun.Create.ip20249f rfl unchanged) with [h.index]
    slot_avoid_step (mark _ _ FsRun.Create.ip2024a2 rfl unchanged) with [PrepMap.test32X,zero]
    refine AvoidCert.jcc (mark _ _ FsRun.Create.ip2024a5 rfl unchanged) 0x2024be 0x2024a7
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
    slot_avoid_step (mark _ _ FsRun.Create.ip2024d8 rfl unchanged) with [h.ptr,value,h.ram]
    · simpa using area.sub 0 8 (by decide)
    · exact avoid_fileArea (by omega) (by omega)
    slot_avoid_step (mark _ _ FsRun.Create.ip2024db rfl unchanged) with
      [SlotModel.Form.store32X,h.ptr,pipe,Direct.FsRun.Create.low32]
    · exact area.sub 8 4 (by decide)
    · exact avoid_fileArea (by rw [e8]; omega) (by rw [e8]; omega)
    slot_avoid_step (mark _ _ FsRun.Create.ip2024df rfl unchanged) with
      [SlotModel.Form.storeImm32,h.ptr]
    · exact area.sub 12 4 (by decide)
    · exact avoid_fileArea (by rw [e12]; omega) (by rw [e12]; omega)
    slot_avoid_step (mark _ _ FsRun.Create.ip2024e7 rfl unchanged) with [h.ptr]
    · exact area.sub 16 8 (by decide)
    · exact avoid_fileArea (by rw [e16]; omega) (by rw [e16]; omega)
    slot_avoid_step (mark _ _ FsRun.Create.ip2024ef rfl unchanged) with [h.index]
    slot_avoid_step (mark _ _ FsRun.Create.ip2024f2 rfl unchanged) with [PrepMap.test32X,zero]
    refine AvoidCert.jcc32 (mark _ _ FsRun.Create.ip2024f5 rfl unchanged) 0x202423 0x2024fb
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

theorem saveReaderA {j : Nat} (pc : x.pc = 0x2024be) (ptr : x.regs[7] = 0x123fee0)
    (idx : x.regs[3] = bump j) :
    ACert 4 x (fun y => y.pc = 0x2024d0 ∧ y.regs[11] = 0x211d60 ∧ y.regs[14] = 0 ∧
      KeepsRegs [11,14] x.regs y.regs ∧ y.ram = memStore x.ram 0x123fee0 (BitVec.ofNat 32 j)) := by
  apply AvoidCert.atPc pc
  slot_avoid_step (mark _ _ FsRun.Create.ip2024be rfl unchanged) with
    [ptr,idx,Direct.FsRun.Create.low32]
  · slot_guard [ptr]
  · exact avoid_high (by decide) (by decide) (by decide)
  slot_avoid_step (mark _ _ FsRun.Create.ip2024c0 rfl unchanged) with [Direct.Form.imm32X]
  slot_avoid_step (mark _ _ FsRun.Create.ip2024c6 rfl unchanged) with [PrepCert.Form.xor32X]
  slot_avoid_step (mark _ _ FsRun.Create.ip2024c9 rfl unchanged) with [Direct.Form.nop]
  apply AvoidCert.done
  refine ⟨rfl,?_,?_,?_,rfl⟩
  · simp
  · simp
  · intro k hk free
    simp at free
    simp [Ne.symm free.1,Ne.symm free.2]

theorem saveWriterA {j : Nat} (pc : x.pc = 0x202423) (ptr : x.regs[6] = 0x123fee4)
    (idx : x.regs[3] = bump j) (zero : x.regs[10] = 0) :
    ACert 4 x (fun y => y.pc = 0x202512 ∧ y.regs[0] = 0 ∧
      KeepsRegs [0] x.regs y.regs ∧ y.ram = memStore x.ram 0x123fee4 (BitVec.ofNat 32 j)) := by
  have test (af : Bool) (u : BitVec 32) : condHolds 4#4 (testSpec af u u) = (u == 0) := by
    change (u &&& u == 0) = _
    rw [BitVec.and_self]
  apply AvoidCert.atPc pc
  slot_avoid_step (mark _ _ FsRun.Create.ip202423 rfl unchanged) with
    [ptr,idx,Direct.FsRun.Create.low32]
  · slot_guard [ptr]
  · exact avoid_high (by decide) (by decide) (by decide)
  slot_avoid_step (mark _ _ FsRun.Create.ip202425 rfl unchanged) with [PrepMap.test32X,zero]
  refine AvoidCert.jcc32 (mark _ _ FsRun.Create.ip202428 rfl unchanged) 0x202510 0x20242e
    (by decide +kernel) (by decide) (by decide) rfl ?_
  all_goals try direct_normalize
  simp only [test]
  try simp only [beq_self_eq_true,ite_true]
  slot_avoid_step (mark _ _ FsRun.Create.ip202510 rfl unchanged) with [Direct.Form.xor32]
  apply AvoidCert.done
  refine ⟨rfl,?_,?_,rfl⟩
  · simp
  · intro k hk free
    simp at free
    simp [Ne.symm free]

section Count
open Kernel.Proofs.KernelObjects.FdPipe (ofileAddr)
open Kernel.Proofs.KernelObjects.FdPipe.PipeCreate (freeCount)
variable {m m' : Ram}

theorem count_zero : ∀ {n : Nat}, freeCount m n = 0 → ∀ i < n, memLoad m (ofileAddr i) 32 ≠ 0
  | 0, _, i, hi => absurd hi (Nat.not_lt_zero _)
  | n+1, h, i, hi => by
    rw [freeCount] at h
    by_cases e : i = n
    · subst e
      intro z
      rw [ite_eq_left z] at h
      omega
    · split at h
      · omega
      · exact count_zero (by omega) i (by omega)

theorem first_free : ∀ {n : Nat}, 0 < freeCount m n →
    ∃ j, j < n ∧ memLoad m (ofileAddr j) 32 = 0 ∧ ∀ i < j, memLoad m (ofileAddr i) 32 ≠ 0
  | 0, h => by simp [freeCount] at h
  | n+1, h => by
    rw [freeCount] at h
    by_cases c : 0 < freeCount m n
    · obtain ⟨j,hj,z,b⟩ := first_free c
      exact ⟨j,by omega,z,b⟩
    · have c0 : freeCount m n = 0 := by omega
      have z : memLoad m (ofileAddr n) 32 = 0 := by
        by_cases ne : memLoad m (ofileAddr n) 32 = 0
        · exact ne
        · rw [ite_eq_right ne] at h
          omega
      exact ⟨n,by omega,z,count_zero c0⟩

theorem count_eq : ∀ {n : Nat},
    (∀ i, i < n → memLoad m' (ofileAddr i) 32 = memLoad m (ofileAddr i) 32) →
    freeCount m' n = freeCount m n
  | 0, _ => rfl
  | n+1, same => by
    rw [freeCount,freeCount,count_eq (fun i hi => same i (by omega)),same n (by omega)]

theorem count_take {j N : Nat}
    (same : ∀ i, i < N → i ≠ j → memLoad m' (ofileAddr i) 32 = memLoad m (ofileAddr i) 32)
    (free : memLoad m (ofileAddr j) 32 = 0) (taken : memLoad m' (ofileAddr j) 32 ≠ 0) :
    ∀ {n : Nat}, j < n → n ≤ N → freeCount m' n + 1 = freeCount m n
  | 0, h, _ => absurd h (Nat.not_lt_zero _)
  | n+1, h, hN => by
    rw [freeCount,freeCount]
    by_cases e : n = j
    · subst e
      rw [count_eq (fun i hi => same i (by omega) (by omega)),ite_eq_right taken,ite_eq_left free]
    · rw [same n (by omega) e]
      have := count_take same free taken (n := n) (by omega) (by omega)
      omega

theorem second_free {j N : Nat}
    (same : ∀ i, i < N → i ≠ j → memLoad m' (ofileAddr i) 32 = memLoad m (ofileAddr i) 32)
    (free : memLoad m (ofileAddr j) 32 = 0) (taken : memLoad m' (ofileAddr j) 32 ≠ 0)
    (hj : j < N) (two : 2 ≤ freeCount m N) :
    ∃ k, k < N ∧ memLoad m' (ofileAddr k) 32 = 0 ∧ ∀ i < k, memLoad m' (ofileAddr i) 32 ≠ 0 := by
  have := count_take same free taken hj (Nat.le_refl _)
  exact first_free (by omega)
end Count

end Kernel.Proofs.Direct.SlotModel.FsRun.Pipe2
