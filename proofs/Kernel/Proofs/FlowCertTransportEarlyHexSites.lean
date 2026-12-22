import Kernel.Proofs.FlowCertTransportEarlySample
import Kernel.Proofs.ConsoleRunHexSites

namespace Kernel.Proofs.Direct.NetRun.Early.Local.Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.Console.Hex
open X86Proofs Kernel.Proofs.Registry
open _root_.Kernel.Proofs.Direct.LoaderBoundary.Direction (Marked)
open Kernel.Proofs.Direct.Console.Hex (extendByteX)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

structure MacSites (pc : Addr) : Prop where
  mov : Early.Site (Marked Direct.Site) pc (Form.move32 0xf7)
  shr : Early.Site (Marked Direct.Site) (pc+2) (RandomRun.shrCL32 0xef)
  mask : Early.Site (Marked Direct.Site) (pc+2+2) (PrepMap.and32Imm8 0xe7 15)
  letter : Early.Site (Marked Direct.Site) (pc+7) (PrepMap.lea32X 0x44 0 (.base 7 (.d8 87)))
  number : Early.Site (Marked Direct.Site) (pc+7+4) (PrepMap.lea32X 0x44 1 (.base 7 (.d8 48)))
  cmp : Early.Site (Marked Direct.Site) (pc+7+4+4) (Form.cmp32 0xff 10)
  decimal : Early.Site (Marked Direct.Site) (pc+7+4+4+3) (extendByteX 0x41 0xf9)
  alpha : Early.Site (Marked Direct.Site) (pc+7+4+4+3+4) (extendByteX 0x45 0xc0)
  choose : Early.Site (Marked Direct.Site) (pc+7+4+4+3+4+4) (PrepMap.cmov32X 0x44 2 0xc7)
  store : Early.Site (Marked Direct.Site) (pc+30) (Form.store8X 0x45 0 (.base 14 .none))

structure WordSites (pc : Addr) (disp : BitVec 8) : Prop where
  mov : Early.Site (Marked Direct.Site) pc (Form.move32 0xc2)
  shr : Early.Site (Marked Direct.Site) (pc+2) (RandomRun.shrCL32 0xea)
  mask : Early.Site (Marked Direct.Site) (pc+2+2) (PrepMap.and32Imm8 0xe2 15)
  letter : Early.Site (Marked Direct.Site) (pc+7) (PrepMap.lea32 6 (.base 2 (.d8 87)))
  number : Early.Site (Marked Direct.Site) (pc+7+3) (PrepMap.lea32 7 (.base 2 (.d8 48)))
  cmp : Early.Site (Marked Direct.Site) (pc+7+3+3) (Form.cmp32 0xfa 10)
  decimal : Early.Site (Marked Direct.Site) (pc+7+3+3+3) (extendByteX 0x40 0xd7)
  alpha : Early.Site (Marked Direct.Site) (pc+7+3+3+3+4) (extendByteX 0x40 0xf6)
  choose : Early.Site (Marked Direct.Site) (pc+7+3+3+3+4+4) (PrepMap.cmov32 2 0xf2)
  store : Early.Site (Marked Direct.Site) (pc+27) (Form.store8X 0x41 6 (.base 14 (.d8 disp)))

inductive Pointers (pc : Addr) : Addr → Bool → Prop where
  | inc : Early.Site (Marked Direct.Site) pc (Form.inc64 0x49 0xc6) → Pointers pc (pc+3) false
  | decInc : Early.Site (Marked Direct.Site) pc (Form.dec64 0x49 0xcf) → Early.Site (Marked Direct.Site) (pc+3) (Form.inc64 0x49 0xc6) →
      Pointers pc (pc+3+3) true
  | incDec : Early.Site (Marked Direct.Site) pc (Form.inc64 0x49 0xc6) → Early.Site (Marked Direct.Site) (pc+3) (Form.dec64 0x49 0xcf) →
      Pointers pc (pc+3+3) true

structure Back (pc entry exit : Addr) (d : BitVec 8) : Prop where
  sub : Early.Site (Marked Direct.Site) pc (PrepMap.add32Imm8 0xc1 0xfc)
  cmp : Early.Site (Marked Direct.Site) (pc+3) (Form.cmp32 0xf9 0xfc)
  jcc : Early.Site (Marked Direct.Site) (pc+3+3) (Form.jcc 5 d)
  loop : pc+3+3+2+d.signExtend 64 = entry
  done : pc+3+3+2 = exit
  low : entry.toNat < 2^30

def Tail (pc entry exit : Addr) (dec : Bool) : Prop :=
  ∃ mid d, Pointers pc mid dec ∧ Back mid entry exit d

structure MacEnd (pc entry exit : Addr) (d : BitVec 8) : Prop where
  inc : Early.Site (Marked Direct.Site) pc (Form.inc64 0x48 0xc2)
  cmp : Early.Site (Marked Direct.Site) (pc+3) (Form.compare8 0x48 0xfa 6)
  jne : Early.Site (Marked Direct.Site) (pc+3+4) (Form.jcc 5 d)
  loop : pc+3+4+2+d.signExtend 64 = entry
  done : pc+3+4+2 = exit
  low : entry.toNat < 2^30

structure FirstStart : Prop where
  online : Early.Site (Marked Direct.Site) 0x20a1c0 (Form.read8 6 (.sib 0 (some 2) 0 .none))
  offline : Early.Site (Marked Direct.Site) 0x20a1c0 (Form.rom8 6 (.sib 0 (some 2) 0 .none))
  count : Early.Site (Marked Direct.Site) 0x20a1c4 (Form.imm32 0xb9 4)
  nop : Early.Site (Marked Direct.Site) 0x20a1c9 (Form.nop [] (.base 0 (.d32 0)))

structure SecondStart : Prop where
  load : Early.Site (Marked Direct.Site) 0x20a270 (Form.read8 6 (.base 2 (.d32 0x20c3c0)))
  move : Early.Site (Marked Direct.Site) 0x20a277 (Form.move 0x49 0xc7)
  sub : Early.Site (Marked Direct.Site) 0x20a27a (UserMap.sub64 0x4d 0xf7)
  count : Early.Site (Marked Direct.Site) 0x20a27d (Form.imm32 0xb9 4)
  nop : Early.Site (Marked Direct.Site) 0x20a282 (Form.nop [0x66,0x66,0x66,0x66,0x66,0x2e] (.sib 0 (some 0) 0 (.d32 0)))

local macro "early_hex_mark " h:term:max : term =>
  `(dirStamp Direct.Site _ _ $h rfl (by
    intro x sample
    first | rfl | exact dfBit_store _ x.flags | exact dfBit_clearStatusFlags x.flags) rfl)

theorem ip20a1d0 : MacSites 0x20a1d0 := by
  have raw := Kernel.Proofs.Direct.Console.Hex.ip20a1d0
  exact ⟨early_hex_mark raw.mov,early_hex_mark raw.shr,early_hex_mark raw.mask,
    early_hex_mark raw.letter,early_hex_mark raw.number,early_hex_mark raw.cmp,
    early_hex_mark raw.decimal,early_hex_mark raw.alpha,early_hex_mark raw.choose,
    early_hex_mark raw.store⟩

theorem ip20a290 : MacSites 0x20a290 := by
  have raw := Kernel.Proofs.Direct.Console.Hex.ip20a290
  exact ⟨early_hex_mark raw.mov,early_hex_mark raw.shr,early_hex_mark raw.mask,
    early_hex_mark raw.letter,early_hex_mark raw.number,early_hex_mark raw.cmp,
    early_hex_mark raw.decimal,early_hex_mark raw.alpha,early_hex_mark raw.choose,
    early_hex_mark raw.store⟩

theorem ip20a220 : WordSites 0x20a220 0xfc := by
  have raw := Kernel.Proofs.Direct.Console.Hex.ip20a220
  exact ⟨early_hex_mark raw.mov,early_hex_mark raw.shr,early_hex_mark raw.mask,
    early_hex_mark raw.letter,early_hex_mark raw.number,early_hex_mark raw.cmp,
    early_hex_mark raw.decimal,early_hex_mark raw.alpha,early_hex_mark raw.choose,
    early_hex_mark raw.store⟩

theorem ip20a2e0 : WordSites 0x20a2e0 0xec := by
  have raw := Kernel.Proofs.Direct.Console.Hex.ip20a2e0
  exact ⟨early_hex_mark raw.mov,early_hex_mark raw.shr,early_hex_mark raw.mask,
    early_hex_mark raw.letter,early_hex_mark raw.number,early_hex_mark raw.cmp,
    early_hex_mark raw.decimal,early_hex_mark raw.alpha,early_hex_mark raw.choose,
    early_hex_mark raw.store⟩

theorem ip20a320 : WordSites 0x20a320 0xed := by
  have raw := Kernel.Proofs.Direct.Console.Hex.ip20a320
  exact ⟨early_hex_mark raw.mov,early_hex_mark raw.shr,early_hex_mark raw.mask,
    early_hex_mark raw.letter,early_hex_mark raw.number,early_hex_mark raw.cmp,
    early_hex_mark raw.decimal,early_hex_mark raw.alpha,early_hex_mark raw.choose,
    early_hex_mark raw.store⟩

theorem ip20a370 : WordSites 0x20a370 1 := by
  have raw := Kernel.Proofs.Direct.Console.Hex.ip20a370
  exact ⟨early_hex_mark raw.mov,early_hex_mark raw.shr,early_hex_mark raw.mask,
    early_hex_mark raw.letter,early_hex_mark raw.number,early_hex_mark raw.cmp,
    early_hex_mark raw.decimal,early_hex_mark raw.alpha,early_hex_mark raw.choose,
    early_hex_mark raw.store⟩

theorem ip20a1c0 : FirstStart := by
  have raw := Kernel.Proofs.Direct.Console.Hex.ip20a1c0
  exact ⟨early_hex_mark raw.online,early_hex_mark raw.offline,early_hex_mark raw.count,
    early_hex_mark raw.nop⟩

theorem ip20a1fc : MacEnd 0x20a1fc 0x20a1c0 0x20a205 0xbb := by
  have raw := Kernel.Proofs.Direct.Console.Hex.ip20a1fc
  exact ⟨early_hex_mark raw.inc,early_hex_mark raw.cmp,early_hex_mark raw.jne,
    raw.loop,raw.done,raw.low⟩

theorem ip20a270 : SecondStart := by
  have raw := Kernel.Proofs.Direct.Console.Hex.ip20a270
  exact ⟨early_hex_mark raw.load,early_hex_mark raw.move,early_hex_mark raw.sub,
    early_hex_mark raw.count,early_hex_mark raw.nop⟩

theorem ip20a2bc : MacEnd 0x20a2bc 0x20a270 0x20a2c5 0xab := by
  have raw := Kernel.Proofs.Direct.Console.Hex.ip20a2bc
  exact ⟨early_hex_mark raw.inc,early_hex_mark raw.cmp,early_hex_mark raw.jne,
    raw.loop,raw.done,raw.low⟩

theorem checkedTail {pc entry exit : Addr} {dec : Bool}
    (raw : Kernel.Proofs.Direct.Console.Hex.Tail pc entry exit dec)
    (a : (pc == 0x202310) = false) (b : (pc+3 == 0x202310) = false)
    (c : (pc+3+3 == 0x202310) = false) (d : (pc+3+3+3 == 0x202310) = false)
    (e : (pc+3+3+3+3 == 0x202310) = false)
    (a₁ : (pc == 0x205b90) = false) (b₁ : (pc+3 == 0x205b90) = false)
    (c₁ : (pc+3+3 == 0x205b90) = false) (d₁ : (pc+3+3+3 == 0x205b90) = false)
    (e₁ : (pc+3+3+3+3 == 0x205b90) = false) :
    Tail pc entry exit dec := by
  obtain ⟨mid,disp,p,q⟩ := raw
  cases p with
  | inc x =>
    refine ⟨_,disp,.inc ?_,⟨?_,?_,?_,q.loop,q.done,q.low⟩⟩
    · exact dirStamp _ _ _ x a (by intro v s; exact dfBit_store _ v.flags) a₁
    · exact dirStamp _ _ _ q.sub b (by intro v s; exact dfBit_store _ v.flags) b₁
    · exact dirStamp _ _ _ q.cmp c (by intro v s; exact dfBit_store _ v.flags) c₁
    · exact dirStamp _ _ _ q.jcc d (by intro v s; rfl) d₁
  | decInc x y =>
    refine ⟨_,disp,.decInc ?_ ?_,⟨?_,?_,?_,q.loop,q.done,q.low⟩⟩
    · exact dirStamp _ _ _ x a (by intro v s; exact dfBit_store _ v.flags) a₁
    · exact dirStamp _ _ _ y b (by intro v s; exact dfBit_store _ v.flags) b₁
    · exact dirStamp _ _ _ q.sub c (by intro v s; exact dfBit_store _ v.flags) c₁
    · exact dirStamp _ _ _ q.cmp d (by intro v s; exact dfBit_store _ v.flags) d₁
    · exact dirStamp _ _ _ q.jcc e (by intro v s; rfl) e₁
  | incDec x y =>
    refine ⟨_,disp,.incDec ?_ ?_,⟨?_,?_,?_,q.loop,q.done,q.low⟩⟩
    · exact dirStamp _ _ _ x a (by intro v s; exact dfBit_store _ v.flags) a₁
    · exact dirStamp _ _ _ y b (by intro v s; exact dfBit_store _ v.flags) b₁
    · exact dirStamp _ _ _ q.sub c (by intro v s; exact dfBit_store _ v.flags) c₁
    · exact dirStamp _ _ _ q.cmp d (by intro v s; exact dfBit_store _ v.flags) d₁
    · exact dirStamp _ _ _ q.jcc e (by intro v s; rfl) e₁

theorem ip20a1f1 : Tail 0x20a1f1 0x20a1d0 0x20a1fc false :=
  checkedTail Kernel.Proofs.Direct.Console.Hex.ip20a1f1 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem ip20a2b1 : Tail 0x20a2b1 0x20a290 0x20a2bc false :=
  checkedTail Kernel.Proofs.Direct.Console.Hex.ip20a2b1 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem ip20a23f : Tail 0x20a23f 0x20a220 0x20a24a false :=
  checkedTail Kernel.Proofs.Direct.Console.Hex.ip20a23f rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem ip20a2ff : Tail 0x20a2ff 0x20a2e0 0x20a30d true :=
  checkedTail Kernel.Proofs.Direct.Console.Hex.ip20a2ff rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem ip20a33f : Tail 0x20a33f 0x20a320 0x20a34d true :=
  checkedTail Kernel.Proofs.Direct.Console.Hex.ip20a33f rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem ip20a38f : Tail 0x20a38f 0x20a370 0x20a39d true :=
  checkedTail Kernel.Proofs.Direct.Console.Hex.ip20a38f rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

end Kernel.Proofs.Direct.NetRun.Early.Local.Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.Console.Hex
