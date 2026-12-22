import Kernel.Proofs.PrepMemoryScanLimit

namespace Kernel.Proofs.Direct.PrepMemory
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.World Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.GrubBoot
open LoaderSpan PrepMap
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {l : Loader} {x y : View} {r : PhysRange} {i : Nat}

theorem scan_bounds (ip : x.pc = 0x20aa38) (g : DescRegs i r x)
    (cap : x.regs[0].setWidth 32 = BitVec.ofNat 32 (limit i)) (ok : Checks i r) :
    PrepCert.Cert w l 8 x (fun y => y.pc = 0x20aa52 ∧ y.ram = x.ram ∧
      y.regs[14].setWidth 32 = spanLen r ∧ DescRegs i r y) := by
  apply PrepCert.Cert.atPc ip
  prep_step ip20aa38
  map_flag ip20aa3d ip20aa43 false to 0x20aa45
  · prep_regs [g.lo]
    exact ok.1
  prep_step ip20aa45 with [g.hi]
  prep_step ip20aa48 with [sub32X,g.lo]
  refine branch ip20aa4b false 0x20aa4d rfl ?_ (by decide +kernel)
    (by unfold inText; decide) ?_
  · dsimp only
    rw [StatusFlags.ofRFLAGS_store]
    exact ok.2.1
  map_flag ip20aa4d ip20aa50 false to 0x20aa52
  · prep_regs [cap]
    exact ok.2.2.1
  refine .done ⟨rfl,rfl,?_,?_,?_,?_,?_,?_,?_⟩
  · simp
    rw [spanHi,BitVec.add_sub_cancel]
  · simpa using g.sp
  · simpa using g.bp
  · simpa using g.offset
  · simpa using g.index
  · simpa using g.lo
  · simpa using g.hi

structure SpanArgs (i : Nat) (r : PhysRange) (x : View) : Prop where
  pc : x.pc = 0x20aa62
  dx : x.regs[2] = spanAddr (4+i)
  di : x.regs[7] = r.base
  si : x.regs[6] = bump r.size
  len : x.regs[14].setWidth 32 = spanLen r
  regs : DescRegs i r x

theorem span_args (ip : x.pc = 0x20aa52) (g : DescRegs i r x)
    (len : x.regs[14].setWidth 32 = spanLen r) (safe : SafeSpan r) :
    PrepCert.Cert w l 4 x (fun y => y.ram = x.ram ∧ SpanArgs i r y) := by
  have bound := safe_bound safe
  apply PrepCert.Cert.atPc ip
  prep_step ip20aa52 with [g.bp]
  prep_step ip20aa59 with [g.offset]
  prep_step ip20aa5d with [g.lo]
  prep_step ip20aa5f with [len]
  refine .done ⟨rfl,rfl,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa using module_ea i
  · simpa using spanLo_wide safe
  · simpa [spanLen] using widen_size r.size (by omega)
  · simpa using len
  · simpa using g.sp
  · simpa using g.bp
  · simpa using g.offset
  · simpa using g.index
  · simpa using g.lo
  · simpa using g.hi

theorem scan_to_call (hi : i < 4) (safe : SafeSpan r) (ok : Checks i r)
    (ip : x.pc = 0x20aa21) (regs : ScanRegs l i x) (fields : Endpoints r x) :
    PrepCert.Cert w l (limitCost i + (8+4)) x (fun y => y.ram = x.ram ∧ SpanArgs i r y) := by
  refine (scan_limit ip regs fields hi).bind fun _ cap => ?_
  refine (scan_bounds cap.1 cap.2.2.2 cap.2.2.1 ok).bind fun _ bounds => ?_
  exact (span_args bounds.1 bounds.2.2.2 bounds.2.2.1 safe).weaken fun _ args =>
    ⟨args.1.trans (bounds.2.1.trans cap.2.1),args.2⟩

end Kernel.Proofs.Direct.PrepMemory
