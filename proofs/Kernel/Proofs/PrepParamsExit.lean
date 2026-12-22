import Kernel.Proofs.PrepParamsEntry

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.PrepParams
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.World Kernel.Spec.Platform
open Kernel.Spec.GrubBoot Kernel.Spec.Elf
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3500000

structure Decoded (l : Loader) (e : PlatformEnv) (x y : View) : Prop where
  ip : y.pc = 0x20b0a2
  active : Active l x y
  epoch : y.regs[12] = e.bootEpochSec.toBitVec
  seed : Direct.Bytes y.ram 0x123fef8 32 (baByte e.bootSeed)

structure Written (l : Loader) (e : PlatformEnv) (x y : View) : Prop where
  ip : y.pc = 0x20b0ab
  active : Active l x y
  success : y.regs[0] = 1
  result : Result e y.ram

variable {w : InitialWorld} {l : Loader} {e : PlatformEnv} {x y : View}

theorem store_epoch (s : Decoded l e x y) :
    PrepCert.Cert w l 2 y (Written l e x) := by
  have a := s.active
  have held := a.held.update (Writes.epoch y.ram e.bootEpochSec.toBitVec)
  have result := epoch_store s.seed
  apply PrepCert.Cert.atPc s.ip
  prep_step ip20b0a2 with [a.dst,s.epoch]
  · exact PrepRam.stack_store a.held.bank (by decide) (by decide)
  · exact PrepRam.stack_permit _ (by decide) (by decide)
  prep_step ip20b0a6
  apply PrepCert.Cert.done
  exact ⟨rfl,⟨held,by simpa using a.sp,by simpa using a.bp,by simpa using a.dst,
    by simpa using a.other⟩,by simp,result⟩

theorem parser_return (h : Entry w l e x) (s : Written l e x y) :
    PrepCert.Cert w l 10 y (Post w l e x) := by
  have a := s.active
  have b := a.held
  have bank := b.bank
  have base : memLoad y.ram 0x123fec0#64 64 = l.cmd := b.saved.base.read
  have count : memLoad y.ram 0x123fec8#64 64 = x.regs[12] := b.saved.count.read
  have len : memLoad y.ram 0x123fed0#64 64 = bump l.command.size := b.saved.length.read
  have info : memLoad y.ram 0x123fed8#64 64 = x.regs[15] := b.saved.info.read
  have bp : memLoad y.ram 0x123fee0#64 64 = 0x123fff0#64 := b.saved.bp.read
  apply PrepCert.Cert.atPc s.ip
  prep_step ip20b0ab with [a.sp,base]
  · exact PrepRam.stack_read bank (by decide) (by decide)
  prep_step ip20b0ac with [count]
  · exact PrepRam.stack_read bank (by decide) (by decide)
  prep_step ip20b0ae with [len]
  · exact PrepRam.stack_read bank (by decide) (by decide)
  prep_step ip20b0b0 with [info]
  · exact PrepRam.stack_read bank (by decide) (by decide)
  prep_step ip20b0b2 with [bp]
  · exact PrepRam.stack_read bank (by decide) (by decide)
  refine PrepCert.Cert.retTo ip20b0b3 0x20a973 (by unfold inText; decide) rfl ?_ ?_ ?_
  · prep_regs []
    exact PrepRam.stack_read bank (by decide) (by decide)
  · prep_regs []
    exact b.saved.ret.read
  prep_step ip20a973 with [s.success]
  prep_step ip20a975
  prep_step ip20a97c with [PrepMap.test32]
  prep_jcc_near ip20a97e to 0x20aad8 else 0x20a984
  have test (af : Bool) : condHolds 4#4 (testSpec af 1#32 1#32) = false :=
    (test_je _ _).trans (by decide)
  prep_regs [test]
  apply PrepCert.Cert.done
  have valid := b.writes.valid h.valid
  have result := s.result
  exact ⟨rfl,by simp,by simp,by simp,by simp,by simp,by simp,by simpa using a.other,
    bank,b.code,valid,b.writes,result⟩

theorem finish (h : Entry w l e x) (s : Decoded l e x y) :
    PrepCert.Cert w l 12 y (Post w l e x) :=
  (store_epoch s).bind (k := 10) fun _ t => parser_return h t

end Kernel.Proofs.Direct.PrepParams
