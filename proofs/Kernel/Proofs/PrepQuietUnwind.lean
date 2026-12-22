import Kernel.Proofs.PrepQuietGuards
import Kernel.Proofs.PrepQuietSites

namespace Kernel.Proofs.Direct.PrepQuiet
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.GrubBoot
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {x : View} {m : Ram} {pc sp rax dest : Addr}
variable {w : InitialWorld} {l : Loader}

theorem release (h : Cursor m rax 0x20aad8 0x123fef0 x) :
    PrepCert.Cert w l 1 x (Cursor m rax 0x20aadf 0x123ffc8) := by
  refine .issue ip20aad8 h.ip trivial fun a => ⟨?_,trivial,.done (h.release a)⟩
  change inText (x.pc+7)
  rw [h.ip]
  unfold inText
  decide

private theorem pop_cert {op : Form} (site : PrepCert.Site pc op)
    (h : Cursor m rax pc sp x) (r : Fin 32) (k : Addr)
    (ns : r.val ≠ 4) (na : r.val ≠ 0) (text : inText (pc+k))
    (guard : op.guard x) (shape : ∀ a, op.eval x a =
      ⟨x.pc+k,Vector.set (x.put 4 (x.sp+8)) r (memLoad x.ram x.sp 64),x.flags,.none⟩) :
    PrepCert.Cert w l 1 x (Cursor m rax (pc+k) (sp+8)) := by
  refine .issue site h.ip guard fun a => ?_
  rw [shape]
  refine ⟨?_,trivial,.done (h.pop_reg r k ns na)⟩
  change inText (x.pc+k)
  rw [h.ip]
  exact text

theorem return_to_caller (bank : Bank m) (fetch : memLoad m 0x123fff8 64 = 0x20034b)
    (h : Cursor m rax 0x20aae9 0x123fff8 x) :
    PrepCert.Cert w l 1 x (Cursor m rax 0x20034b 0x1240000) := by
  have rd : memLoad x.ram x.sp 64 = 0x20034b := by
    change memLoad x.ram x.regs[4] 64 = _
    rw [h.ram,h.rsp,fetch]
  refine .issue ip20aae9 h.ip ⟨h.read bank (by decide),?_⟩ fun a =>
    ⟨?_,trivial,.done (h.ret fetch a)⟩
  · change (memLoad x.ram x.sp 64).toNat < 2^30
    rw [rd]
    decide
  · change inText (memLoad x.ram x.sp 64)
    rw [rd]
    unfold inText
    decide

theorem unwind (bank : Bank m) (fetch : memLoad m 0x123fff8 64 = 0x20034b)
    (h : Cursor m rax 0x20aad8 0x123fef0 x) :
    PrepCert.Cert w l 8 x (Cursor m rax 0x20034b 0x1240000) :=
  (release h).bind fun _ h =>
    (pop_cert ip20aadf h 3 1 (by decide) (by decide) (by unfold inText; decide)
      (h.read bank (by decide)) (fun _ => rfl)).bind fun _ h =>
    (pop_cert ip20aae0 h 12 2 (by decide) (by decide) (by unfold inText; decide)
      (h.read bank (by decide)) (fun _ => rfl)).bind fun _ h =>
    (pop_cert ip20aae2 h 13 2 (by decide) (by decide) (by unfold inText; decide)
      (h.read bank (by decide)) (fun _ => rfl)).bind fun _ h =>
    (pop_cert ip20aae4 h 14 2 (by decide) (by decide) (by unfold inText; decide)
      (h.read bank (by decide)) (fun _ => rfl)).bind fun _ h =>
    (pop_cert ip20aae6 h 15 2 (by decide) (by decide) (by unfold inText; decide)
      (h.read bank (by decide)) (fun _ => rfl)).bind fun _ h =>
    (pop_cert ip20aae8 h 5 1 (by decide) (by decide) (by unfold inText; decide)
      (h.read bank (by decide)) (fun _ => rfl)).bind fun _ h =>
    return_to_caller bank fetch h

private theorem check_result (h : Cursor m rax 0x20034b 0x1240000 x)
    (selected : ∀ a, Cursor m rax dest 0x1240000 (checked x a)) :
    PrepCert.Cert w l 2 x (Cursor m rax dest 0x1240000) := by
  have step : x.pc+4 = 0x20034f := by rw [h.ip] <;> decide
  refine .issue ip20034b h.ip trivial fun a => ⟨?_,trivial,?_⟩
  · change inText (x.pc+4)
    rw [step]
    unfold inText
    decide
  exact PrepCert.Cert.jccNear ip20034f 0x2074a0 0x200355 (by decide +kernel) (by decide)
    (by unfold inText; decide) (by unfold inText; decide) step (.done (selected a))

theorem success (hw : valid w) (bank : Bank m) (fetch : memLoad m 0x123fff8 64 = 0x20034b)
    (h : Cursor m (bump (w.payload 3).size) 0x20aad8 0x123fef0 x) :
    PrepCert.Cert w l 10 x (Cursor m (bump (w.payload 3).size) 0x200355 0x1240000) :=
  (unwind bank fetch h).bind fun _ u => check_result u (u.success hw)

theorem failure (bank : Bank m) (fetch : memLoad m 0x123fff8 64 = 0x20034b)
    (h : Cursor m 0xffffffffffffffff 0x20aad8 0x123fef0 x) :
    PrepCert.Cert w l 10 x (Cursor m 0xffffffffffffffff 0x2074a0 0x1240000) :=
  (unwind bank fetch h).bind fun _ u => check_result u u.failure

end Kernel.Proofs.Direct.PrepQuiet
