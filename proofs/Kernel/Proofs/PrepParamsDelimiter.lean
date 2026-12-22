import Kernel.Proofs.PrepParamsCanonical

namespace Kernel.Proofs.Direct.PrepParams
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.World Kernel.Spec.Platform
open Kernel.Spec.GrubBoot
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3400000

variable {w : InitialWorld} {l : Loader} {e : PlatformEnv} {x y : View}
variable {a : Addr} {i j k : Nat} {xs ds : List UInt8}

theorem sub_small (hi : i < 256) (hj : j ≤ i) :
    (((bump i).setWidth 32 - (bump j).setWidth 32).setWidth 64) = bump (i-j) := by
  have small := Nat.lt_of_le_of_lt hj hi
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth,BitVec.toNat_sub_of_le
    (by rw [BitVec.le_def,n32 small,n32 hi]; exact hj),n32 hi,n32 small,
    bump,addr_nat (by omega),Nat.mod_eq_of_lt (by omega)]

theorem one_set (af : Bool) : condHolds 4#4 (testSpec af 1#8 1#8) = false := by
  cases af <;> decide +kernel

variable [Kernel.Proofs.NetworkConfig]

theorem Accumulated.delimiter (s : Accumulated l x 0x20b0d9 a xs i e.bootEpochSec.toNat y)
    (space : xs[i]? = some 32) (size : xs.length = i+1+(seedCmdToken e).data.toList.length)
    (suffix : Bytes y.ram (a + bump (i+1)) (seedCmdToken e).data.toList)
    (seed : e.bootSeed.size = 32) :
    PrepCert.Cert w l 11 y (SeedInput l e x) := by
  have c := s.cursor
  have lt := (List.getElem?_eq_some_iff.mp space).choose
  have small := Nat.lt_trans lt c.small
  have byte : memLoad y.ram (a + bump i) 8 = 32#8 :=
    byte_load (c := 32) ((c.bytes.byte i lt).trans space)
  have test : condHolds 5#4 (cmpSpec 32#8 32#8) = false := by decide +kernel
  have down := sub_small c.small (show i+1 ≤ xs.length from lt)
  have n : xs.length - (i+1) = (seedCmdToken e).data.toList.length := by omega
  rw [n] at down
  have value : bump e.bootEpochSec.toNat = e.bootEpochSec.toBitVec := by
    apply BitVec.eq_of_toNat_eq
    rw [bump,addr_nat e.bootEpochSec.toNat_lt]
    rfl
  have len := seed_size seed
  apply PrepCert.Cert.atPc c.ip
  prep_step ip20b0d9 with [s.idx,wide32 small]
  prep_step ip20b0db with [PrepCert.Form.cmpMemImm8X,loadForm,ReadAction.eval,c.src,byte]
  · exact c.bytes.read lt
  prep_jcc_near ip20b0e0 to 0x20afc4 else 0x20b0e6
  prep_regs [test]
  prep_step ip20b0e6 with [s.idx,inc_small small]
  prep_step ip20b0e8 with [c.src]
  prep_step ip20b0eb with [PrepMap.sub32X,c.len,down]
  prep_step ip20b0ee with [PrepCert.Form.immByte,byteWrite]
  prep_jmp_near ip20b0f0 to 0x20afc6
  prep_step ip20afc6
  prep_step ip20afc8 with [PrepCert.Form.testBytes,low_byte]
  prep_jcc_near ip20afca to 0x20b0ab else 0x20afd0
  prep_regs [one_set]
  apply PrepCert.Cert.done
  have b := c.active
  exact ⟨⟨a + bump (i+1),rfl,
    ⟨b.held,by simpa using b.sp,by simpa using b.bp,by simpa using b.dst,by simpa using b.other⟩,
    by simp,by simp,suffix,by omega,by omega⟩,by simp [s.acc,value]⟩

theorem epoch_finish (s : Accumulated l x 0x20b0d9 a (epochText e ds) (6+ds.length)
    e.bootEpochSec.toNat y) (seed : e.bootSeed.size = 32) :
    PrepCert.Cert w l 11 y (SeedInput l e x) := by
  have size : (timeTag ++ ds ++ [32]).length = 6 + ds.length + 1 := by
    rw [List.length_append,List.length_append]
    rfl
  refine s.delimiter (epoch_delimiter e ds) ?_ ?_ seed
  · rw [epochText,List.length_append,size]
  · have h := s.cursor.bytes
    unfold epochText at h
    have tail := h.right
    rw [size] at tail
    exact tail

end Kernel.Proofs.Direct.PrepParams
