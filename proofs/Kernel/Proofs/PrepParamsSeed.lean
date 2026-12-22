import Kernel.Proofs.PrepParamsOptional

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.PrepParams
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.World Kernel.Spec.Platform
open Kernel.Spec.GrubBoot
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

variable {w : InitialWorld} {l : Loader} {e : PlatformEnv} {x y z : View}
variable {a : Addr} {xs : List UInt8}

theorem seed_length (s : Cursor l x 0x20afd0 a (seedCmdToken e).data.toList y)
    (size : e.bootSeed.size = 32) :
    PrepCert.Cert w l 2 y (fun t => Cursor l x 0x20afda a (seedCmdToken e).data.toList t ∧
      t.regs[12] = y.regs[12]) := by
  have n : y.regs[15] = 69#64 := s.len.trans (by rw [seed_size size]; rfl)
  have test : condHolds 5#4 (cmpSpec 69#32 69#32) = false := by decide +kernel
  apply PrepCert.Cert.atPc s.ip
  prep_step ip20afd0 with [n]
  prep_jcc_near ip20afd4 to 0x20b097 else 0x20afda
  prep_regs [test]
  apply PrepCert.Cert.done
  exact ⟨s.same rfl rfl rfl,rfl⟩

theorem seed_equal (s : Reply l x y 0x20afec a xs true z) :
    PrepCert.Cert w l 4 z (fun t => Cursor l x 0x20affb a xs t ∧ t.regs[12] = y.regs[12]) := by
  have c := s.cursor
  apply PrepCert.Cert.atPc c.ip
  prep_step ip20afec
  prep_step ip20afee
  prep_step ip20aff3 with [PrepMap.test32]
  prep_jcc_near ip20aff5 to 0x20b0ab else 0x20affb
  prep_regs [s.jne]
  apply PrepCert.Cert.done
  have b := c.active
  have bytes := c.bytes
  exact ⟨⟨rfl,⟨b.held,by simpa using b.sp,by simpa using b.bp,by simpa using b.dst,
    by simpa using b.other⟩,by simpa using c.src,by simpa using c.len,bytes,c.small,c.long⟩,
    by simpa using s.epoch⟩

def seedCost := 2 + (3 + compareCost 5 true + 4)

theorem seed_match (s : Cursor l x 0x20afd0 a (seedCmdToken e).data.toList y)
    (size : e.bootSeed.size = 32) :
    PrepCert.Cert w l seedCost y (fun t =>
      Cursor l x 0x20affb a (seedCmdToken e).data.toList t ∧ t.regs[12] = y.regs[12]) := by
  unfold seedCost
  refine (seed_length s size).bind ?_
  rintro z ⟨ready,epoch⟩
  have eq := (Probe.seed_hit ready.active.held.code ready.bytes).1
  refine (seed_probe ready eq).bind ?_
  intro t h
  exact (seed_equal h).weaken fun _ q => ⟨q.1,q.2.trans epoch⟩

end Kernel.Proofs.Direct.PrepParams
