import Kernel.Proofs.BranchJump

namespace Kernel.Proofs.Direct.PrepCert.Form

open X86 X86.Machine X86Proofs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

abbrev jccNear := Kernel.Proofs.Direct.Form.jcc32

abbrev jmpNear := Kernel.Proofs.Direct.Form.jmp32

theorem branch_record (s : X86.State Ram) (n : Nat) (take : Addr → Bool) (dest : Addr) :
    residue (afterStep s n fun t =>
      branchState t (take s.RFLAGS) (BitVec.add s.RIP (BitVec.ofNat 64 n)) dest) =
    record n .pure take {s with external := ()} := by
  change _ = residue {afterFetches (beforeFetch {s with external := ()}) (n+1) with
    Branch_Taken := take s.RFLAGS, Next_IP := BitVec.add s.RIP (BitVec.ofNat 64 n)}
  cases take s.RFLAGS <;> rfl

theorem branch_rip (s : X86.State Ram) (quiet : IRQ.Quiet s)
    (n : Nat) (take : Bool) (fall dest : Addr) :
    (afterStep s n fun t => branchState t take fall dest).RIP =
      if take then dest else fall := by
  cases take
  · change (if !false && !s.Repeat_String_Operation && !s.«MSRLIST::In_Process» then
        fall else s.RIP) = fall
    rw [quiet.repeatClear,quiet.msr]; rfl
  · rfl

theorem after_cleanup : Encoded 0x20ae5f (jmpNear 0xfffffc6d).bytes := by decide +kernel

theorem check_halt : Encoded 0x20034f (jccNear 4 0x714b).bytes := by decide +kernel

end Kernel.Proofs.Direct.PrepCert.Form
