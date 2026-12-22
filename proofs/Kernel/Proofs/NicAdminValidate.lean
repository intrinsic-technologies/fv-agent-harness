import Kernel.Proofs.NicAdminAccepted
import Kernel.Proofs.DmaRunHeaderReply

namespace Kernel.Proofs.Direct.NicAdmin
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {m r : Ram} {a b : Addr} {h code : Nat} {i : Ena.Input}
  {d : Ena.Device} {failed : Bool} {tail : Option Nat}

theorem header_clean (hdr : DmaRun.AcqHeader m h i h code) (hh : h < 13) (fit : code < 256)
    (ok : Accepted m (bump (slot h)) h) : rejected i code = false :=
  ok.clean hh fit hdr.ident hdr.status hdr.flags hdr.extended

theorem reply_clean (hdr : DmaRun.ReplyHeader h h i failed tail d m) (hh : h < 13)
    (ok : Accepted m (bump (slot h)) h) : d.ctrl.failed = failed := by
  obtain ⟨_,fit,fields,eq⟩ := hdr.result
  rw [eq,header_clean fields hh fit ok]
  rfl

theorem Accepted.copied (ok : Accepted m a h)
    (bytes : ∀ j < 6, peek m (a + bump j) = peek r (b + bump j)) : Accepted r b h := by
  have load (off bits : Nat) (bound : off + bits / 8 ≤ 6) :
      memLoad r (b + bump off) bits = memLoad m (a + bump off) bits := by
    apply memLoad_congr
    intro j hj
    have eq := bytes (off+j) (by omega)
    rw [← bump_add,← BitVec.add_assoc,← BitVec.add_assoc] at eq
    exact congrArg (fun x : Option UInt8 => x.getD 0) eq.symm
  refine ⟨?_,(load 2 8 (by decide)).trans ok.status,
    (load 3 8 (by decide)).trans ok.flags,(load 4 16 (by decide)).trans ok.extended⟩
  have id := load 0 16 (by decide)
  rw [show bump 0 = 0#64 by rfl,BitVec.add_zero,BitVec.add_zero] at id
  exact id.trans ok.ident

end Kernel.Proofs.Direct.NicAdmin
