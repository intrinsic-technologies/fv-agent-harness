import Harness.Proofs.Startup.Entry
import X86Proofs.Instructions.Branch.Triple
import X86Proofs.Instructions.Test.Generated.RR.Triple
import X86Proofs.Instructions.Push.Triple
import X86Proofs.Instructions.Pop.Triple

set_option autoImplicit false
namespace JobChannel.Gate
open X86 X86.Machine X86.UserProcess X86.Helpers X86Proofs Startup

variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]

inductive Encoding (s : X86.State σ) : Prop where
  | add_r64_imm8 (p : BitVec 64) (rex modrm : UInt8) (imm : BitVec 8)
      (hrex : RexWPrefix rex.toBitVec) (hmod : modrmMod modrm = 3) (hreg : modrmReg modrm = 0)
      (bytes : CodeIn (codeRange p (rex :: 0x83 :: modrm :: immBytes 8 imm)) s)
      (pre : s.RIP = p) : Encoding s
  | call_rel32 (p : BitVec 64) (disp : BitVec 32)
      (htarget : (branchTarget p 5 (disp.signExtend 64)).toNat < memoryLimit σ)
      (bytes : CodeIn (codeRange p (0xE8 :: immBytes 32 disp)) s) (pre : DataPushPre p s) : Encoding s
  | cmp_r64_imm32 (p : BitVec 64) (rex modrm : UInt8) (imm : BitVec 32)
      (hrex : RexWPrefix rex.toBitVec) (hmod : modrmMod modrm = 3) (hreg : modrmReg modrm = 7)
      (bytes : CodeIn (codeRange p (rex :: 0x81 :: modrm :: immBytes 32 imm)) s)
      (pre : s.RIP = p) : Encoding s
  | cmp_r64_imm8 (p : BitVec 64) (rex modrm : UInt8) (imm : BitVec 8)
      (hrex : RexWPrefix rex.toBitVec) (hmod : modrmMod modrm = 3) (hreg : modrmReg modrm = 7)
      (bytes : CodeIn (codeRange p (rex :: 0x83 :: modrm :: immBytes 8 imm)) s)
      (pre : s.RIP = p) : Encoding s
  | imul_r32_r32_imm32 (p : BitVec 64) (modrm : UInt8) (hmod : modrmMod modrm = 3) (imm : BitVec 32)
      (bytes : CodeIn (codeRange p (0x69 :: modrm :: immBytes 32 imm)) s) (pre : s.RIP = p) : Encoding s
  | jcc_rel32 (p : BitVec 64) (cc : BitVec 4) (disp : BitVec 32)
      (bytes : CodeIn (codeRange p (0x0F :: jccOpcode32 cc :: immBytes 32 disp)) s)
      (pre : s.RIP = p ∧ (condHolds cc (StatusFlags.ofRFLAGS s.RFLAGS) = true →
        (branchTarget p 6 (disp.signExtend 64)).toNat < memoryLimit σ)) : Encoding s
  | jcc_rel8 (p : BitVec 64) (cc : BitVec 4) (disp : BitVec 8)
      (bytes : CodeIn (codeRange p (jccOpcode8 cc :: immBytes 8 disp)) s)
      (pre : s.RIP = p ∧ (condHolds cc (StatusFlags.ofRFLAGS s.RFLAGS) = true →
        (branchTarget p 2 (disp.signExtend 64)).toNat < memoryLimit σ)) : Encoding s
  | jmp_rel32 (p : BitVec 64) (disp : BitVec 32)
      (htarget : (branchTarget p 5 (disp.signExtend 64)).toNat < memoryLimit σ)
      (bytes : CodeIn (codeRange p (0xE9 :: immBytes 32 disp)) s) (pre : s.RIP = p) : Encoding s
  | jmp_rel8 (p : BitVec 64) (disp : BitVec 8)
      (htarget : (branchTarget p 2 (disp.signExtend 64)).toNat < memoryLimit σ)
      (bytes : CodeIn (codeRange p (0xEB :: immBytes 8 disp)) s) (pre : s.RIP = p) : Encoding s
  | lea_r64 (p : BitVec 64) (rex : UInt8)
      (hrex : RexWPrefix rex.toBitVec) (reg : BitVec 3) (am : AddrMode)
      (hv : am.Valid) (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB)
      (bytes : CodeIn (codeRange p (rex :: 0x8D :: am.modrm reg :: am.tail)) s)
      (pre : s.RIP = p) : Encoding s
  | mov_r32_imm32 (p : BitVec 64) (op : UInt8) (hop : MovImmOpcode op) (imm : BitVec 32)
      (bytes : CodeIn (codeRange p (op :: immBytes 32 imm)) s) (pre : s.RIP = p) : Encoding s
  | mov_r64_imm32 (p : BitVec 64) (rex modrm : UInt8)
      (hrex : RexWPrefix rex.toBitVec)
      (hmod : modrmMod modrm = 3) (hreg : modrmReg modrm = 0) (imm : BitVec 32)
      (bytes : CodeIn (codeRange p (rex :: 0xC7 :: modrm :: immBytes 32 imm)) s)
      (pre : s.RIP = p) : Encoding s
  | mov_r64_m64 (p : BitVec 64) (rex : UInt8)
      (hrex : RexWPrefix rex.toBitVec) (reg : BitVec 3) (am : AddrMode)
      (hv : am.Valid) (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB)
      (bytes : CodeIn (codeRange p (rex :: 0x8B :: am.modrm reg :: am.tail)) s)
      (pre : DataLoadPre p
        (fun s => am.addr s (p + BitVec.ofNat 64 (3 + am.tail.length))) 8 s) : Encoding s
  | mov_r64_r64 (p : BitVec 64) (rex modrm : UInt8)
      (hrex : RexWPrefix rex.toBitVec) (hmod : modrmMod modrm = 3)
      (bytes : CodeIn (codeRange p [rex, 0x89, modrm]) s) (pre : s.RIP = p) : Encoding s
  | pop_r64 (p : BitVec 64) (op : UInt8) (hop : PopOpcode op)
      (dst : gprNumber 0 0 (opcodeReg op) ≠ 4)
      (bytes : CodeIn (codeRange p [op]) s) (pre : DataPopPre p s) : Encoding s
  | push_r64 (p : BitVec 64) (op : UInt8) (hop : PushOpcode op)
      (bytes : CodeIn (codeRange p [op]) s) (pre : DataPushPre p s) : Encoding s
  | ret (p : BitVec 64)
      (bytes : CodeIn (codeRange p [0xC3]) s) (pre : DataRetPre p s) : Encoding s
  | shr_r64_imm8 (p : BitVec 64) (rex modrm imm : UInt8)
      (hrex : RexWPrefix rex.toBitVec) (hmod : modrmMod modrm = 3) (hreg : modrmReg modrm = 5)
      (bytes : CodeIn (codeRange p [rex, 0xC1, modrm, imm]) s) (pre : s.RIP = p) : Encoding s
  | sub_r64_r64 (p : BitVec 64) (rex modrm : UInt8)
      (hrex : RexWPrefix rex.toBitVec) (hmod : modrmMod modrm = 3)
      (bytes : CodeIn (codeRange p [rex, 0x29, modrm]) s) (pre : s.RIP = p) : Encoding s
  | test_r64_r64 (p : BitVec 64) (rex modrm : UInt8)
      (hrex : RexWPrefix rex.toBitVec) (hmod : modrmMod modrm = 3)
      (bytes : CodeIn (codeRange p [rex,0x85,modrm]) s) (pre : s.RIP = p) : Encoding s
  | test_r32_r32 (p : BitVec 64) (modrm : UInt8) (hmod : modrmMod modrm = 3)
      (bytes : CodeIn (codeRange p [0x85, modrm]) s) (pre : s.RIP = p) : Encoding s

structure CheckedStep (s t : X86.State σ) : Prop where
  step : stepTo s t
  ready : ReadyToStep s
  op : Encoding s
  memory : t.external = s.external ∨
    ∃ (v : BitVec 64), t.external = memStore s.external (pushAddr s) v

theorem plain {s t : X86.State σ} (step : stepTo s t) (ready : ReadyToStep s) (op : Encoding s)
    (same : t.external = s.external) : CheckedStep s t :=
  ⟨step,ready,op,.inl same⟩

inductive CheckedSteps : X86.State σ → X86.State σ → Nat → Prop
  | nil (s) : CheckedSteps s s 0
  | cons {s u t : X86.State σ} {n : Nat} :
      CheckedStep s u → CheckedSteps u t n → CheckedSteps s t (n+1)

end JobChannel.Gate
