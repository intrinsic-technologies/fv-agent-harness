import Kernel.Proofs.FsRunJournalRule

namespace Kernel.Proofs.Direct.FsRun.Journal.Create
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Transport
open Kernel.Proofs.Direct.NicExec (GuardCert SafeJournal)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
open Kernel.Proofs.Direct.FsRun.Create

macro "fs_store " site:term:max " with " "[" facts:term,* "]" : tactic => `(tactic|
  (refine GuardCert.issue $site ?_ ?_ (fun _ => ?_) (fun _ => ?_)
   case refine_1 => first | rfl | (direct_regs [$facts,*]; done)
   case refine_3 =>
     direct_regs [$facts,*]
     apply SafeJournal.store <;> unfold Separate <;> simp [BitVec.toNat_add]
     all_goals first | (rw [Nat.mod_eq_of_lt] <;> omega) | omega
   all_goals try direct_regs [$facts,*]))

variable {x y : View} {w : Bool} {j p : Nat}

theorem header (pc : x.pc = 0x20244e) (hi : p < 16)
    (off : x.regs[11] = delta p) (counters : x.regs[1] = 0x100000001) :
    GuardCert 7 x (fun y => y.pc = 0x202480 ∧ y.regs[11] = 0x211d60 ∧ y.regs[14] = 0 ∧
      KeepsRegs [3,11,14] x.regs y.regs ∧ y.ram = writeHeader x.ram (pipeAddr lm p)) := by
  have := pipe_nat hi
  have area : Inside Workspace (pipeAddr lm p) 20 :=
    ⟨by omega,by omega,fun b l u => .inl ⟨by omega,by omega⟩⟩
  have four : delta p + 0x212964#64 = pipeAddr lm p + 4 := by
    rw [← pipe_address,BitVec.add_assoc]; rfl
  have twelve : delta p + 0x21296c#64 = pipeAddr lm p + 12 := by
    rw [← pipe_address,BitVec.add_assoc]; rfl
  apply GuardCert.atPc pc
  journal_reg_step ip20244e with [off,pipe_address]
  fs_store ip202455 with [Form.legacyStoreImm32]
  · simpa using area.sub 0 4 (by decide)
  fs_store ip20245b with [Form.store64,off,four,counters]
  · exact area.sub 4 8 (by decide)
  fs_store ip202462 with [Form.storeImm,off,twelve]
  · exact area.sub 12 8 (by decide)
  journal_reg_step ip20246d with [Form.imm32X]
  journal_reg_step ip202473 with [PrepCert.Form.xor32X]
  journal_direct_step ip202476 with []
  apply GuardCert.done
  refine ⟨rfl,?_,?_,?_,rfl⟩
  · simp
  · simp
  · intro j hj free
    simp at free
    obtain ⟨u,v,w⟩ := free
    simp [Ne.symm u,Ne.symm v,Ne.symm w]

theorem reader_hit (hi : j < 128) (h : Checked x false j y) (free : refs x.ram j = 0)
    (idx : x.regs[9] = bump p)
    (source : if false then x.regs[8] = 0x400000001 else x.regs[2] = 0x300000001) :
    GuardCert 7 y (Allocated x j p false) := by
  have := file_nat hi
  have area : Inside Workspace (openFileAddr lm j) 24 :=
    ⟨by omega,by omega,fun b l u => .inl ⟨by omega,by omega⟩⟩
  have pipe := (h.rest 9 (by decide) (by decide)).trans idx
  have zero : y.regs[15] = 0 := by rw [h.word,free]; rfl
  have pc : y.pc = 0x202488 := h.pc.trans (ite_eq_left free)
  have value := (h.rest 2 (by decide) (by decide)).trans
    (show x.regs[2] = 0x300000001 from source)
  apply GuardCert.atPc pc
  fs_store ip202488 with [Form.store64,h.ptr,value,h.ram]
  · simpa using area.sub 0 8 (by decide)
  fs_store ip20248b with [Form.storeImm32,Form.store32X,h.ptr,pipe,low32]
  · exact area.sub 8 4 (by decide)
  fs_store ip20248f with [Form.storeImm32,Form.store32X,h.ptr]
  · exact area.sub 12 4 (by decide)
  fs_store ip202497 with [Form.storeImm,h.ptr]
  · exact area.sub 16 8 (by decide)
  journal_reg_step ip20249f with [Form.move,h.index]
  journal_reg_step ip2024a2 with [PrepMap.test32X,zero]
  journal_direct_jcc ip2024a5 to 0x2024be else 0x2024a7
  apply GuardCert.done
  refine ⟨rfl,?_,?_,rfl⟩
  · simp
  · intro k hk freeReg
    have a : 3 ≠ k := fun eq => freeReg (by simp [eq])
    have b : k ∉ [11,14,15] := fun mem => freeReg (List.mem_cons_of_mem _ mem)
    simpa [a] using h.rest k hk b

theorem writer_hit (hi : j < 128) (h : Checked x true j y) (free : refs x.ram j = 0)
    (idx : x.regs[9] = bump p)
    (source : if true then x.regs[8] = 0x400000001 else x.regs[2] = 0x300000001) :
    GuardCert 7 y (Allocated x j p true) := by
  have := file_nat hi
  have area : Inside Workspace (openFileAddr lm j) 24 :=
    ⟨by omega,by omega,fun b l u => .inl ⟨by omega,by omega⟩⟩
  have pipe := (h.rest 9 (by decide) (by decide)).trans idx
  have zero : y.regs[15] = 0 := by rw [h.word,free]; rfl
  have pc : y.pc = 0x2024d8 := h.pc.trans (ite_eq_left free)
  have value := (h.rest 8 (by decide) (by decide)).trans
    (show x.regs[8] = 0x400000001 from source)
  apply GuardCert.atPc pc
  fs_store ip2024d8 with [Form.store64,h.ptr,value,h.ram]
  · simpa using area.sub 0 8 (by decide)
  fs_store ip2024db with [Form.storeImm32,Form.store32X,h.ptr,pipe,low32]
  · exact area.sub 8 4 (by decide)
  fs_store ip2024df with [Form.storeImm32,Form.store32X,h.ptr]
  · exact area.sub 12 4 (by decide)
  fs_store ip2024e7 with [Form.storeImm,h.ptr]
  · exact area.sub 16 8 (by decide)
  journal_reg_step ip2024ef with [Form.move,h.index]
  journal_reg_step ip2024f2 with [PrepMap.test32X,zero]
  journal_direct_jcc32 ip2024f5 to 0x202423 else 0x2024fb
  apply GuardCert.done
  refine ⟨rfl,?_,?_,rfl⟩
  · simp
  · intro k hk freeReg
    have a : 3 ≠ k := fun eq => freeReg (by simp [eq])
    have b : k ∉ [11,14,15] := fun mem => freeReg (List.mem_cons_of_mem _ mem)
    simpa [a] using h.rest k hk b

theorem hit (hi : j < 128) (h : Checked x w j y) (free : refs x.ram j = 0)
    (idx : x.regs[9] = bump p)
    (source : if w then x.regs[8] = 0x400000001 else x.regs[2] = 0x300000001) :
    GuardCert 7 y (Allocated x j p w) := by
  cases w
  · exact reader_hit hi h free idx source
  · exact writer_hit hi h free idx source

end Kernel.Proofs.Direct.FsRun.Journal.Create
