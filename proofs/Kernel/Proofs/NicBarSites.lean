import Kernel.Proofs.NicBarVerified

namespace Kernel.Proofs.Direct.NicBar
open X86Proofs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def At (pc next : Addr) (baseReg : BitVec 5) (base : Addr) (off : Nat) (src : Source) : Prop :=
  ∃ (ext : Bool) (am : AddrMode),
    StoreSite pc ext am src ∧
    pc + BitVec.ofNat 64 (encoding ext am src).length = next ∧
    Word (BitVec.ofNat 64 (0xa8000000 + off)) ∧
    ∀ x : View, x.reg baseReg = base →
      x.ea am (encoding ext am src).length = BitVec.ofNat 64 (0xa8000000 + off)

private theorem check {pc next : Addr} {r : BitVec 5} {b : Addr} {off : Nat} {src : Source}
    (ext : Bool) (am : AddrMode) (hv : am.Valid) (hx : am.rexX = 0)
    (hb : am.rexB = if ext then 1 else 0) (enc : Encoded pc (encoding ext am src))
    (inc : pc + BitVec.ofNat 64 (encoding ext am src).length = next)
    (word : Word (BitVec.ofNat 64 (0xa8000000 + off)))
    (ea : ∀ x : View, x.reg r = b →
      x.ea am (encoding ext am src).length = BitVec.ofNat 64 (0xa8000000 + off)) :
    At pc next r b off src :=
  ⟨ext,am,⟨verified ext am src hv hx hb,enc⟩,inc,word,ea⟩

local macro "check_bar " ext:term " using " am:term " disp " d:term : tactic => `(tactic|
  (refine check $ext $am (by unfold AddrMode.Valid; decide) rfl rfl (by decide +kernel)
     (by decide) (by constructor <;> decide) ?_
   intro x base
   exact (congrArg (fun a : Addr => a + ($d : Addr)) base).trans (by decide)))

theorem ip208cbe : At 0x208cbe 0x208cc6 14 0xa8000040 0x60 (.imm 0x1600000) := by
  check_bar true using (.base 14 (.d8 0x20)) disp 0x20

theorem ip208cc6 : At 0x208cc6 0x208cce 14 0xa8000040 0x64 (.imm 0x0) := by
  check_bar true using (.base 14 (.d8 0x24)) disp 0x24

theorem ip208cfa : At 0x208cfa 0x208cfe 14 0xa8000040 0x5c (.reg 1) := by
  check_bar true using (.base 14 (.d8 0x1c)) disp 0x1c

theorem ip208d7d : At 0x208d7d 0x208d85 14 0xa8000040 0x54 (.imm 0x1) := by
  check_bar true using (.base 14 (.d8 0x14)) disp 0x14

theorem ip208d85 : At 0x208d85 0x208d8d 14 0xa8000040 0x60 (.imm 0x1600000) := by
  check_bar true using (.base 14 (.d8 0x20)) disp 0x20

theorem ip208d8d : At 0x208d8d 0x208d95 14 0xa8000040 0x64 (.imm 0x0) := by
  check_bar true using (.base 14 (.d8 0x24)) disp 0x24

theorem ip208dac : At 0x208dac 0x208db4 14 0xa8000040 0x54 (.imm 0x0) := by
  check_bar true using (.base 14 (.d8 0x14)) disp 0x14

theorem ip208de8 : At 0x208de8 0x208df0 14 0xa8000040 0x4c (.imm 0x1) := by
  check_bar true using (.base 14 (.d8 0xc)) disp 0xc

theorem ip208df0 : At 0x208df0 0x208df8 14 0xa8000040 0x10 (.imm 0x1601000) := by
  check_bar true using (.base 14 (.d8 0xd0)) disp 0xffffffffffffffd0

theorem ip208df8 : At 0x208df8 0x208e00 14 0xa8000040 0x14 (.imm 0x0) := by
  check_bar true using (.base 14 (.d8 0xd4)) disp 0xffffffffffffffd4

theorem ip208e00 : At 0x208e00 0x208e08 14 0xa8000040 0x18 (.imm 0x400020) := by
  check_bar true using (.base 14 (.d8 0xd8)) disp 0xffffffffffffffd8

theorem ip208e08 : At 0x208e08 0x208e10 14 0xa8000040 0x20 (.imm 0x1602000) := by
  check_bar true using (.base 14 (.d8 0xe0)) disp 0xffffffffffffffe0

theorem ip208e10 : At 0x208e10 0x208e18 14 0xa8000040 0x24 (.imm 0x0) := by
  check_bar true using (.base 14 (.d8 0xe4)) disp 0xffffffffffffffe4

theorem ip208e18 : At 0x208e18 0x208e20 14 0xa8000040 0x28 (.imm 0x400020) := by
  check_bar true using (.base 14 (.d8 0xe8)) disp 0xffffffffffffffe8

theorem ip2091b5 : At 0x2091b5 0x2091bc 14 0xa8000040 0x1044 (.reg 0) := by
  check_bar true using (.base 14 (.d32 0x1004)) disp 0x1004

theorem ip20927b : At 0x20927b 0x20927e 14 0xa8000040 0x40 (.reg 0) := by
  check_bar true using (.base 14 .none) disp 0x0

theorem ip2093d2 : At 0x2093d2 0x2093d5 14 0xa8000040 0x40 (.reg 1) := by
  check_bar true using (.base 14 .none) disp 0x0

theorem ip20944e : At 0x20944e 0x209454 3 0xa8000054 0x54 (.imm 0x1) := by
  check_bar false using (.base 3 .none) disp 0x0

theorem ip209454 : At 0x209454 0x20945b 3 0xa8000054 0x60 (.imm 0x1600000) := by
  check_bar false using (.base 3 (.d8 0xc)) disp 0xc

theorem ip20945b : At 0x20945b 0x209462 3 0xa8000054 0x64 (.imm 0x0) := by
  check_bar false using (.base 3 (.d8 0x10)) disp 0x10

theorem ip209475 : At 0x209475 0x20947b 3 0xa8000054 0x54 (.imm 0x1) := by
  check_bar false using (.base 3 .none) disp 0x0

theorem ip2098be : At 0x2098be 0x2098ca 12 0xb2d05e00 0x38 (.imm 0x1607000) := by
  check_bar true using (.sib 12 none 0 (.d32 0xf52fa238)) disp 0xfffffffff52fa238

theorem ip2098ca : At 0x2098ca 0x2098d6 12 0xb2d05e00 0x3c (.imm 0x0) := by
  check_bar true using (.sib 12 none 0 (.d32 0xf52fa23c)) disp 0xfffffffff52fa23c

theorem ip2098d6 : At 0x2098d6 0x2098e2 12 0xb2d05e00 0x34 (.imm 0x400010) := by
  check_bar true using (.sib 12 none 0 (.d32 0xf52fa234)) disp 0xfffffffff52fa234

theorem ip209b9a : At 0x209b9a 0x209ba6 12 0xb2d05e00 0x40 (.imm 0x10) := by
  check_bar true using (.sib 12 none 0 (.d32 0xf52fa240)) disp 0xfffffffff52fa240

theorem ip209c8e : At 0x209c8e 0x209c90 0 0xa800005c 0x5c (.reg 1) := by
  check_bar false using (.base 0 .none) disp 0x0

theorem ip209e14 : At 0x209e14 0x209e16 1 0xa800002c 0x2c (.reg 0) := by
  check_bar false using (.base 1 .none) disp 0x0

end Kernel.Proofs.Direct.NicBar
