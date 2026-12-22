import Kernel.Proofs.PrepNmiIdtChain

namespace Kernel.Proofs.Direct.PrepNmi.Idt
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees
open scoped X86.Machine.Hardware Kernel.Proofs.Direct.PrepRam X86.Runtime.Syntax
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 950000

variable {x : View} {Q : View → Prop}

theorem branch {pc test fall taken : Addr} {imm disp : BitVec 8}
    (cmp : PrepJoin.Early.Site pc (Form.cmp32 0xf9 imm)) (jne : PrepJoin.Early.Site test (Form.jcc 5 disp))
    (toTest : pc + 3 = test) (pass : test + 2 = fall)
    (jump : test + 2 + disp.signExtend 64 = taken)
    (text : inText test) (same : inText fall) (diff : inText taken)
    (ip : x.pc = pc)
    (next : ∀ flags, Chain
      ⟨if (x.reg 1).setWidth 32 = imm.signExtend 32 then fall else taken,x.regs,flags,x.ram⟩ Q) :
    Chain x Q := by
  let f := (cmpSpec ((x.reg 1).setWidth 32) (imm.signExtend 32)).store x.flags
  let y : View := ⟨test,x.regs,f,x.ram⟩
  have step : ∀ q, (Form.cmp32 0xf9 imm).eval x q = ⟨test,x.regs,f,.none⟩ := by
    intro q
    change Effect.mk (x.pc + 3) x.regs f .none = _
    rw [ip,toTest]
  let p := if (x.reg 1).setWidth 32 = imm.signExtend 32 then fall else taken
  have pc_ok : inText p := by unfold p; split <;> assumption
  have eq : ∀ q, (Form.jcc 5 disp).eval y q = ⟨p,x.regs,f,.none⟩ := by
    intro q
    change Effect.mk (if condHolds 5 (StatusFlags.ofRFLAGS f) then
      test + 2 + disp.signExtend 64 else test + 2) x.regs f .none = _
    rw [jump,pass]
    unfold f p
    rw [StatusFlags.ofRFLAGS_store,condHolds_5,cmpSpec_ZF]
    simp
  refine .step cmp ip trivial (fun q => ?_) (fun q => ?_)
  · rw [step]
    exact ⟨text,trivial⟩
  rw [step]
  change Chain y Q
  refine .step jne rfl ?_ (fun u => ?_) (fun u => ?_)
  · intro _
    change (test + 2 + disp.signExtend 64).toNat < 2^30
    rw [jump]
    exact Nat.lt_of_lt_of_le diff.2 (by decide)
  · rw [eq]
    exact ⟨pc_ok,trivial⟩
  · rw [eq]
    exact next f

theorem read_pointer (v : Fin 32) (ip : x.pc = 0x20026d) (i : x.reg 1 = index v)
    (next : Chain (wrote x 0x200275 0 (Kernel.Spec.PinnedKernel.pinnedKernel.idtEntries v) x.flags) Q) : Chain x Q := by
  refine .step (read_site v) ip i (fun q => ?_) (fun q => ?_)
  · refine ⟨?_,trivial⟩
    change inText (x.pc+8)
    rw [ip]
    unfold inText
    decide
  · change Chain (wrote x (x.pc+8) 0 (Kernel.Spec.PinnedKernel.pinnedKernel.idtEntries v) x.flags) Q
    rw [ip]
    exact next

theorem write_word (v : Fin 32) (b : Bool) (ip : x.pc = storePc b)
    (i : x.reg 6 = offset v)
    (next : Chain ⟨storePc b + 7,x.regs,x.flags,
      memStore x.ram (dst v b) (x.reg (if b then 0 else 2))⟩ Q) : Chain x Q := by
  refine .step (write_site v b) ip i (fun q => ?_) (fun q => ?_)
  · constructor
    · change inText (x.pc+7)
      rw [ip]
      cases b <;> unfold storePc inText <;> decide
    · change 0x1201000 ≤ (dst v b).toNat ∧ (dst v b).toNat + 8 ≤ 0x1204069
      have := dst_range v b
      omega
  · change Chain ⟨x.pc+7,x.regs,x.flags,
      memStore x.ram (dst v b) (x.reg (Form.operandReg 0x48 (storeReg b)))⟩ Q
    rw [ip]
    cases b <;> exact next

theorem patch_ist (ip : x.pc = 0x2002d7) :
    Chain x (fun y => y.pc = 0x2002df ∧ y.ram = finish x.ram) := by
  refine .step patch_site ip trivial (fun _ => ?_) (fun _ => .done ⟨?_,rfl⟩)
  · change inText (x.pc + 8) ∧ (0x1201000 ≤ (0x1201024#64).toNat ∧
      (0x1201024#64).toNat + 1 ≤ 0x1204069)
    rw [ip]
    unfold inText
    decide
  · change x.pc + 8 = 0x2002df
    rw [ip] <;> rfl

end Kernel.Proofs.Direct.PrepNmi.Idt
