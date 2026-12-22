import Kernel.Proofs.PortCodecHexLoop

namespace Kernel.Proofs.Direct.Console.Hex
open NicExec
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {x : View} {v : Nat}

private theorem field {entry exit : Addr} {dec : Bool} {d : BitVec 8}
    {offset start finish n : Nat} (code : WordSites entry d)
    (tail : Tail (entry+31) entry exit dec)
    (ip : x.pc = entry) (ptr : x.regs[14] = Tx.atByte start)
    (ax : (x.regs[0].setWidth 32).toNat = v)
    (cx : x.regs[1] = bump (4*(n-1)))
    (hn : 0 < n ∧ n ≤ 8) (fit : offset+n ≤ 280)
    (addr : Tx.atByte start + d.signExtend 64 = Tx.atByte offset)
    (last : Tx.atByte start + bump n = Tx.atByte finish) :
    GuardCert (steps dec * n) x
      (Post exit offset (hexDigits v n).toUTF8.data.toList (Tx.atByte finish)
        (if dec then x.regs[15]-bump n else x.regs[15])
        (if dec then [1,2,6,7,14,15] else [1,2,6,7,14]) x) := by
  have first : x.pc = if n = 0 then exit else entry := by
    rw [ite_eq_right (Nat.ne_of_gt hn.1),ip]
  have h := (code.writer tail).run first hn.2 ax (fun _ => cx) (i := offset)
    (by rw [ptr,addr]) fit
  refine h.weaken fun y r => ⟨r.pc,by rw [r.ptr,ptr,last],r.count,?_,r.frame,r.buffer⟩
  cases dec
  · intro j hj keep
    by_cases ej : j = 15
    · subst j; exact r.count
    · apply r.keep j hj
      simp at keep ⊢
      omega
  · exact r.keep.mono (by decide)

theorem localIp (ip : x.pc = 0x20a220) (ptr : x.regs[14] = Tx.atByte 148)
    (ax : (x.regs[0].setWidth 32).toNat = v) (cx : x.regs[1] = 28) :
    GuardCert 112 x
      (Post 0x20a24a 144 (hexDigits v 8).toUTF8.data.toList (Tx.atByte 156)
        x.regs[15] [1,2,6,7,14] x) :=
  field (n := 8) (offset := 144) (finish := 156) ip20a220 ip20a23f ip ptr ax cx
    (by decide) (by decide) rfl rfl

theorem peerIp (ip : x.pc = 0x20a2e0) (ptr : x.regs[14] = Tx.atByte 189)
    (ax : (x.regs[0].setWidth 32).toNat = v) (cx : x.regs[1] = 28) :
    GuardCert 120 x
      (Post 0x20a30d 169 (hexDigits v 8).toUTF8.data.toList (Tx.atByte 197)
        (x.regs[15]-8) [1,2,6,7,14,15] x) :=
  field (n := 8) (offset := 169) (finish := 197) ip20a2e0 ip20a2ff ip ptr ax cx
    (by decide) (by decide) rfl rfl

theorem peerPort (ip : x.pc = 0x20a320) (ptr : x.regs[14] = Tx.atByte 197)
    (ax : (x.regs[0].setWidth 32).toNat = v) (cx : x.regs[1] = 12) :
    GuardCert 60 x
      (Post 0x20a34d 178 (hexDigits v 4).toUTF8.data.toList (Tx.atByte 201)
        (x.regs[15]-4) [1,2,6,7,14,15] x) :=
  field (n := 4) (offset := 178) (finish := 201) ip20a320 ip20a33f ip ptr ax cx
    (by decide) (by decide) rfl rfl

theorem commands (ip : x.pc = 0x20a370) (ptr : x.regs[14] = Tx.atByte 201)
    (ax : (x.regs[0].setWidth 32).toNat = v) (cx : x.regs[1] = 4) :
    GuardCert 30 x
      (Post 0x20a39d 202 (hexDigits v 2).toUTF8.data.toList (Tx.atByte 203)
        (x.regs[15]-2) [1,2,6,7,14,15] x) :=
  field (n := 2) (offset := 202) (finish := 203) ip20a370 ip20a38f ip ptr ax cx
    (by decide) (by decide) rfl rfl

end Kernel.Proofs.Direct.Console.Hex
