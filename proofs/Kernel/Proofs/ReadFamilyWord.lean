import Kernel.Proofs.FsRecoveryForms

namespace Kernel.Proofs.Direct
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 250000

def Form.zeroLoad (bytes : List UInt8) (len bits : Nat) (dst : BitVec 5) (am : AddrMode) :
    Form where
  bytes := bytes
  book := record len .load (fun _ => false)
  guard x := Inside Inputs (x.ea am len) (bits / 8)
  eval x _ :=
    let v := memLoad x.ram (x.ea am len) bits
    ⟨x.pc + BitVec.ofNat 64 len,x.put dst (v.setWidth 64),x.flags,.none⟩

theorem Form.zeroLoad_local (bytes len bits dst am) :
    Local (Form.zeroLoad bytes len bits dst am) := by
  apply Form.local_of_mem
  intro x m fr g
  refine ⟨g,fun _ => ?_⟩
  have read := fr.load (a := x.ea am len) (n := bits) g
  change Effect.mk _ (x.put dst ((memLoad m (x.ea am len) bits).setWidth 64)) _ .none = _
  rw [read]
  rfl

theorem Form.zeroLoad_site {pc : Addr} {bytes len bits dst am}
    (checked : Verified (Form.zeroLoad bytes len bits dst am))
    (enc : Encoded pc bytes) : Site pc (Form.zeroLoad bytes len bits dst am) :=
  ⟨checked,Form.zeroLoad_local _ _ _ _ _,enc,by intro s t; rfl⟩

def Form.read16 (r : BitVec 3) (am : AddrMode) : Form :=
  Form.zeroLoad (0x0f :: 0xb7 :: am.modrm r :: am.tail) (3+am.tail.length)
    16 (gprNumber 0 0 r) am

theorem Form.read16_ok (r : BitVec 3) (am : AddrMode) (hv : am.Valid)
    (hx : am.rexX = 0) (hb : am.rexB = 0) : Verified (Form.read16 r am) :=
  FsRecovery.Form16.read16_ok r am hv hx hb

theorem Form.read16_local (r am) : Local (Form.read16 r am) :=
  Form.zeroLoad_local _ _ _ _ _

theorem Form.read16_site {pc : Addr} (r : BitVec 3) (am : AddrMode) (hv : am.Valid)
    (hx : am.rexX = 0) (hb : am.rexB = 0) (enc : Encoded pc (Form.read16 r am).bytes) :
    Site pc (Form.read16 r am) :=
  Form.zeroLoad_site (Form.read16_ok r am hv hx hb) enc

end Kernel.Proofs.Direct
