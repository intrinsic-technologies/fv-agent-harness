import Kernel.Proofs.PortCodecHexSites
import Kernel.Proofs.PrepCopyExtra

namespace Kernel.Proofs.Direct.Console.Hex
open X86Proofs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

inductive Pointers (pc : Addr) : Addr → Bool → Prop where
  | inc : Site pc (Form.inc64 0x49 0xc6) → Pointers pc (pc+3) false
  | decInc : Site pc (Form.dec64 0x49 0xcf) → Site (pc+3) (Form.inc64 0x49 0xc6) →
      Pointers pc (pc+3+3) true
  | incDec : Site pc (Form.inc64 0x49 0xc6) → Site (pc+3) (Form.dec64 0x49 0xcf) →
      Pointers pc (pc+3+3) true

structure Back (pc entry exit : Addr) (d : BitVec 8) : Prop where
  sub : Site pc (PrepMap.add32Imm8 0xc1 0xfc)
  cmp : Site (pc+3) (Form.cmp32 0xf9 0xfc)
  jcc : Site (pc+3+3) (Form.jcc 5 d)
  loop : pc+3+3+2+d.signExtend 64 = entry
  done : pc+3+3+2 = exit
  low : entry.toNat < 2^30

def Tail (pc entry exit : Addr) (dec : Bool) : Prop :=
  ∃ mid d, Pointers pc mid dec ∧ Back mid entry exit d

macro "hex_inc" : term => `(hex_reg (Form.inc64_ok _ _ (by unfold RexWPrefix; decide) rfl rfl))
macro "hex_dec" : term => `(hex_reg (Form.dec64_ok _ _ (by unfold RexWPrefix; decide) rfl rfl))
private theorem Back.check {pc entry exit : Addr} {d : BitVec 8}
    (code : Encoded pc (PrepMap.add32Imm8 0xc1 0xfc).bytes ∧
      Encoded (pc+3) (Form.cmp32 0xf9 0xfc).bytes ∧
      Encoded (pc+3+3) (Form.jcc 5 d).bytes ∧
      pc+3+3+2+d.signExtend 64 = entry ∧ pc+3+3+2 = exit ∧ entry.toNat < 2^30) :
    Back pc entry exit d := by
  obtain ⟨a,b,c,loop,done,low⟩ := code
  exact ⟨⟨PrepMap.add32Imm8_ok _ _ rfl rfl,
      Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),a,by intro s t; rfl⟩,
    ⟨Form.cmp32_ok _ _ rfl rfl,Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
      b,by intro s t; rfl⟩,
    ⟨Form.jcc_ok _ _,Form.jcc_local _ _,c,by intro s t; rfl⟩,loop,done,low⟩

theorem ip20a1f1 : Tail 0x20a1f1 0x20a1d0 0x20a1fc false :=
  ⟨0x20a1f4,0xd4,.inc hex_inc,Back.check (by decide +kernel)⟩

theorem ip20a2b1 : Tail 0x20a2b1 0x20a290 0x20a2bc false :=
  ⟨0x20a2b4,0xd4,.inc hex_inc,Back.check (by decide +kernel)⟩

theorem ip20a23f : Tail 0x20a23f 0x20a220 0x20a24a false :=
  ⟨0x20a242,0xd6,.inc hex_inc,Back.check (by decide +kernel)⟩

theorem ip20a2ff : Tail 0x20a2ff 0x20a2e0 0x20a30d true :=
  ⟨0x20a305,0xd3,.decInc hex_dec hex_inc,Back.check (by decide +kernel)⟩

theorem ip20a33f : Tail 0x20a33f 0x20a320 0x20a34d true :=
  ⟨0x20a345,0xd3,.incDec hex_inc hex_dec,Back.check (by decide +kernel)⟩

theorem ip20a38f : Tail 0x20a38f 0x20a370 0x20a39d true :=
  ⟨0x20a395,0xd3,.incDec hex_inc hex_dec,Back.check (by decide +kernel)⟩

end Kernel.Proofs.Direct.Console.Hex
