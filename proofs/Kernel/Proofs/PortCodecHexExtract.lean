import Kernel.Proofs.PortCodecHexDigits
import Kernel.Proofs.PortCodecHexSites
import Kernel.Proofs.NicExecGuard

namespace Kernel.Proofs.Direct.Console.Hex
open X86.Machine X86Proofs NicExec
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {pc : Addr} {disp : BitVec 8} {x : View} {k v : Nat}

theorem shift_eq (k : Nat) (hk : k < 8) :
    shiftCount 32 ((bump (4*k)).setWidth 8) = 4*k := by
  have table : ∀ j : Fin 8, shiftCount 32 ((bump (4*j.val)).setWidth 8) = 4*j.val :=
    by decide +kernel
  exact table ⟨k,hk⟩

private theorem masked (a : BitVec 32) (k : Nat) :
    ((a >>> (4*k) &&& 15).setWidth 64) = bump (nibble a.toNat k) := by
  rw [← BitVec.ofNat_toNat,BitVec.toNat_and,BitVec.toNat_ushiftRight]
  rfl

structure Extract (pc : Addr) (dst : Fin 32) (d : Nat) (x y : View) : Prop where
  ip : y.pc = pc+7
  value : y.regs[dst.val] = bump d
  keep : KeepsRegs [dst.val] x.regs y.regs
  ram : y.ram = x.ram

private def maskRegs (dst src : Fin 32) (r : Regs) : Regs :=
  let r := r.set dst.val ((r[src.val].setWidth 32).setWidth 64)
  let c := shiftCount 32 (r[1].setWidth 8)
  let r := r.set dst.val ((r[dst.val].setWidth 32 >>> c).setWidth 64)
  r.set dst.val ((r[dst.val].setWidth 32 &&& 15).setWidth 64)

private theorem maskResult (pc : Addr) (dst src : Fin 32) (ne : dst.val ≠ 1)
    (hk : k < 8) (val : (x.regs[src.val].setWidth 32).toNat = v)
    (cx : x.regs[1] = bump (4*k)) (flags : Addr) :
    Extract pc dst (nibble v k) x ⟨pc+2+2+3,maskRegs dst src x.regs,flags,x.ram⟩ := by
  refine ⟨?_,?_,?_,rfl⟩
  · change pc+2+2+3 = pc+7
    rw [BitVec.add_assoc,BitVec.add_assoc]
    rfl
  · simp only [maskRegs,Vector.getElem_set_self,
      Vector.getElem_set_ne _ _ ne,cx,shift_eq k hk]
    rw [← val,← masked]
    simp only [BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64),BitVec.setWidth_eq]
  · intro j hj keep
    have hj' : dst.val ≠ j := Ne.symm (by simpa using keep)
    simp only [maskRegs,Vector.getElem_set_ne _ _ hj']

macro "hex_issue " site:term:max : tactic =>
  `(tactic| refine GuardCert.issue $site rfl trivial (fun _ => .nil) (fun _ => ?_))

theorem MacSites.extract (s : MacSites pc) (ip : x.pc = pc) (hk : k < 8)
    (val : (x.regs[6].setWidth 32).toNat = v) (cx : x.regs[1] = bump (4*k)) :
    GuardCert 3 x (Extract pc 7 (nibble v k) x) := by
  apply GuardCert.atPc ip
  hex_issue s.mov
  hex_issue s.shr
  hex_issue s.mask
  exact .done (maskResult pc 7 6 (by decide) hk val cx _)

theorem WordSites.extract (s : WordSites pc disp) (ip : x.pc = pc) (hk : k < 8)
    (val : (x.regs[0].setWidth 32).toNat = v) (cx : x.regs[1] = bump (4*k)) :
    GuardCert 3 x (Extract pc 2 (nibble v k) x) := by
  apply GuardCert.atPc ip
  hex_issue s.mov
  hex_issue s.shr
  hex_issue s.mask
  exact .done (maskResult pc 2 0 (by decide) hk val cx _)

end Kernel.Proofs.Direct.Console.Hex
