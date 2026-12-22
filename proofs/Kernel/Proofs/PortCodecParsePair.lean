import Kernel.Proofs.PortCodecParseDigit

namespace Kernel.Proofs.Direct.PrepParams.HexLoop
open X86.Machine X86Proofs Kernel.Spec.World Kernel.Spec.GrubBoot
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {l : Loader} {x y z t : View} {b : UInt8}

structure Ready (x y : View) : Prop where
  pc : y.pc = 0x20b03b
  si : y.regs[6] = 0
  dx : y.regs[2] = 0
  same : Preserved x y

private def zeroByXor (v : Addr) : Addr :=
  (v.setWidth 32 ^^^ v.setWidth 32).setWidth 64

private theorem readyResult (x : View) (flags : Addr) :
    let r := Vector.set x.regs 6 (zeroByXor x.regs[6])
    let r := r.set 7 (zeroByXor r[7])
    Ready x ⟨0x20b03b,r.set 2 (zeroByXor r[2]),flags,x.ram⟩ := by
  dsimp only
  refine ⟨rfl,by simp [zeroByXor],by simp [zeroByXor],rfl,?_⟩
  intro i hi keep
  simp at keep
  simp (disch := omega) only [Vector.getElem_set_ne]

theorem ready (ip : x.pc = 0x20b010) : PrepCert.Cert w l 4 x (Ready x) := by
  apply PrepCert.Cert.atPc ip
  hex_step ip20b010 to 0x20b012
  hex_step ip20b012 to 0x20b014
  hex_step ip20b014 to 0x20b016
  refine PrepCert.Cert.jmp8 ip20b016 0x20b03b (by decide +kernel)
    (by unfold inText; decide) rfl (.done ?_)
  exact readyResult x _

structure Decoded (b : UInt8) (x y : View) : Prop where
  pc : y.pc = 0x20b070
  dx : y.regs[2].setWidth 8 = b.toBitVec
  di : y.regs[7].setWidth 8 = 1
  same : Preserved x y

private theorem atSource (mem : Bytes x.ram x.regs[14] (pair b)) (k : Preserved x y)
    {i : Nat} (hi : i < (pair b).length) (si : y.regs[6] = bump i) :
    PrepCert.Read y.ram (y.regs[14] + y.regs[6]) 1 ∧
    memLoad y.ram (y.regs[14] + y.regs[6]) 8 = (pair b)[i].toBitVec := by
  rw [k.ram,k.keep 14 (by decide) (by decide),si]
  exact ⟨mem.read hi,mem.load hi⟩

private theorem decodeResult (s : Ready x y) (f : Parsed false (b.toNat / 16) y z)
    (g : Parsed true (b.toNat % 16) z t) : Decoded b x t := by
  refine ⟨g.pc,?_,g.di,s.same.trans (f.same.trans g.same)⟩
  rw [← BitVec.setWidth_setWidth_of_le _ (by decide : 8 ≤ 32),g.dx,f.dx,s.dx]
  simpa using pair_decode b

def pairCost (b : UInt8) :=
  4 + ((selectCost (hex (b.toNat / 16)) + 9) + (selectCost (hex (b.toNat % 16)) + 9))

theorem parsePair (ip : x.pc = 0x20b010) (mem : Bytes x.ram x.regs[14] (pair b)) :
    PrepCert.Cert w l (pairCost b) x (Decoded b x) := by
  refine (ready ip).bind (k := (selectCost (hex (b.toNat / 16)) + 9) +
    (selectCost (hex (b.toNat % 16)) + 9)) fun y s => ?_
  obtain ⟨first,second⟩ := pair_cases b
  obtain ⟨rd,val⟩ := atSource mem s.same (i := 0) (by simp [pair]) s.si
  refine (parseDigit (last := false) s.pc rd val first s.si).bind
    (k := selectCost (hex (b.toNat % 16)) + 9) fun z f => ?_
  have si : z.regs[6] = 1 := by rw [f.si,s.si]; rfl
  obtain ⟨rd',val'⟩ := atSource mem (s.same.trans f.same) (i := 1) (by simp [pair]) si
  exact (parseDigit (last := true) f.pc rd' val' second si).weaken fun _ g => decodeResult s f g

end Kernel.Proofs.Direct.PrepParams.HexLoop
