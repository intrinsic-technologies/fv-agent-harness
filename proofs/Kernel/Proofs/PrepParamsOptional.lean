import Kernel.Proofs.PrepParamsCalls

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.PrepParams
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.World Kernel.Spec.Platform
open Kernel.Spec.GrubBoot
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2700000

variable {w : InitialWorld} {l : Loader} {e : PlatformEnv} {x y z : View} {pc a ret : Addr}
variable {xs tag : List UInt8} {n : Nat}

theorem Cursor.same (s : Cursor l x pc a xs y) (ip : z.pc = ret)
    (regs : z.regs = y.regs) (mem : z.ram = y.ram) : Cursor l x ret a xs z := by
  obtain ⟨_,⟨held,sp,bp,dst,other⟩,src,len,bytes,small,long⟩ := s
  rw [← regs] at sp bp dst other src len
  rw [← mem] at held bytes
  exact ⟨ip,⟨held,sp,bp,dst,other⟩,src,len,bytes,small,long⟩

theorem Cursor.adjust (s : Cursor l x pc a (tag ++ xs) y) (size : tag.length = n) :
    xs.length < 256 ∧
    (((bump (tag ++ xs).length).setWidth 32 + BitVec.ofNat 32 (2^32-n)).setWidth 64) =
      bump xs.length ∧ Bytes y.ram (a + bump n) xs := by
  have small := s.small
  rw [List.length_append,size] at small
  have le : n ≤ (tag ++ xs).length := by rw [List.length_append,size]; omega
  have down := drop_width s.small le
  have num : (tag ++ xs).length - n = xs.length := by rw [List.length_append,size]; omega
  rw [num] at down
  have bytes := s.bytes.right
  rw [size] at bytes
  exact ⟨by omega,down,bytes⟩

theorem file_absent (s : Cursor l x 0x20aef9 a xs y) (tail : Clocked e xs) :
    PrepCert.Cert w l (3 + compareCost 17 false + 4) y (Cursor l x 0x20af15 a xs) := by
  refine (file_probe s (.file_miss s.active.held.code s.bytes tail)).bind ?_
  intro z r
  have c := r.cursor
  have test : condHolds 2#4 (cmpSpec ((bump xs.length).setWidth 32) 13#32) = false :=
    short_jb (j := 13) c.small (Nat.le_trans (by decide : 13 ≤ 69) c.long)
  apply PrepCert.Cert.atPc c.ip
  prep_step ip20af0b with [PrepMap.test32]
  prep_jcc ip20af0d to 0x20af35 else 0x20af0f
  simp only [r.je,Bool.false_eq_true,ite_false]
  prep_step ip20af0f with [c.len]
  prep_jcc ip20af13 to 0x20af43 else 0x20af15
  simp only [test,Bool.false_eq_true,ite_false]
  exact .done (c.same rfl rfl rfl)

theorem file_present (s : Cursor l x 0x20aef9 a (fileTag ++ xs) y)
    (tail : Clocked e xs) (seed : e.bootSeed.size = 32) :
    PrepCert.Cert w l (3 + compareCost 17 true + 6) y (Cursor l x 0x20af15 (a + 17) xs) := by
  refine (file_probe s (.file_hit s.active.held.code s.bytes)).bind ?_
  intro z r
  have c := r.cursor
  obtain ⟨small,down,bytes⟩ := c.adjust (n := 17) (by decide +kernel)
  change (((bump (fileTag ++ xs).length).setWidth 32 + 0xffffffef#32).setWidth 64) =
    bump xs.length at down
  have long := tail.length seed
  have test : condHolds 3#4 (cmpSpec ((bump xs.length).setWidth 32) 13#32) = true :=
    short_jae (j := 13) small (Nat.le_trans (by decide : 13 ≤ 69) long)
  apply PrepCert.Cert.atPc c.ip
  prep_step ip20af0b with [PrepMap.test32]
  prep_jcc ip20af0d to 0x20af35 else 0x20af0f
  simp only [r.je,ite_true]
  prep_step ip20af35 with [c.src]
  prep_step ip20af39
  simp only [c.len,down]
  prep_step ip20af3d
  prep_jcc ip20af41 to 0x20af15 else 0x20af43
  simp only [test,ite_true]
  apply PrepCert.Cert.done
  have b := c.active
  exact ⟨rfl,⟨b.held,by simpa using b.sp,by simpa using b.bp,by simpa using b.dst,
    by simpa using b.other⟩,by simp,by simp,bytes,small,long⟩

theorem clock_absent (s : Cursor l x 0x20af15 a xs y) (tail : Timed e xs) :
    PrepCert.Cert w l (3 + compareCost 13 false + 2) y (Cursor l x 0x20af43 a xs) := by
  refine (clock_probe s (.clock_miss s.active.held.code s.bytes tail)).bind ?_
  intro z r
  have c := r.cursor
  apply PrepCert.Cert.atPc c.ip
  prep_step ip20af27 with [PrepMap.test32]
  prep_jcc ip20af29 to 0x20af43 else 0x20af2b
  simp only [r.jne,Bool.not_false,ite_true]
  exact .done (c.same rfl rfl rfl)

theorem clock_present (s : Cursor l x 0x20af15 a (clockTag ++ xs) y)
    (tail : Timed e xs) (seed : e.bootSeed.size = 32) :
    PrepCert.Cert w l (3 + compareCost 13 true + 5) y (Cursor l x 0x20af43 (a + 13) xs) := by
  refine (clock_probe s (.clock_hit s.active.held.code s.bytes)).bind ?_
  intro z r
  have c := r.cursor
  obtain ⟨small,down,bytes⟩ := c.adjust (n := 13) (by decide +kernel)
  change (((bump (clockTag ++ xs).length).setWidth 32 + 0xfffffff3#32).setWidth 64) =
    bump xs.length at down
  apply PrepCert.Cert.atPc c.ip
  prep_step ip20af27 with [PrepMap.test32]
  prep_jcc ip20af29 to 0x20af43 else 0x20af2b
  simp only [r.jne,Bool.not_true,Bool.false_eq_true,ite_false]
  prep_step ip20af2b with [c.src]
  prep_step ip20af2f
  simp only [c.len,down]
  prep_jmp8 ip20af33 to 0x20af43
  apply PrepCert.Cert.done
  have b := c.active
  exact ⟨rfl,⟨b.held,by simpa using b.sp,by simpa using b.bp,by simpa using b.dst,
    by simpa using b.other⟩,by simp,by simp,bytes,small,tail.length seed⟩

end Kernel.Proofs.Direct.PrepParams
