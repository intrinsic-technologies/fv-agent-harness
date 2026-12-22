import Kernel.Proofs.HighCertPrivateTrack
import Kernel.Proofs.HighCopy

namespace Kernel.Proofs.Direct.HighCopy
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

open HighCert (PTrack)
variable {s ret dst d src a : Addr} {x y : View} {n i : Nat}
variable {C : Prop} {D : Addr → Prop} {J : Addr → UInt8 → Prop}

theorem one_private {p : Addr} (off : ¬ Kernel.Spec.PageTable.privatePage.contains p) :
    ∀ j, j < 1 → ¬ Kernel.Spec.PageTable.privatePage.contains (p + bump j) := by
  intro j hj
  have eq : j = 0 := by omega
  subst eq
  have z : p + bump 0 = p := BitVec.add_zero p
  rw [z]
  exact off

theorem copy_cycle_private (h : Caller s ret dst d src a n x)
    (rd : Stable D a n) (wr : Stable D d n) (log : Log J x.ram d a n)
    (offA : C → ∀ k, k < n → ¬ Kernel.Spec.PageTable.privatePage.contains (a + bump k))
    (offD : C → ∀ k, k < n → ¬ Kernel.Spec.PageTable.privatePage.contains (d + bump k))
    (hi : i < n) (loop : Loop x s dst d a n i y) :
    PTrack C D J 5 y (Loop x s dst d a n (i+1)) := by
  have pc : y.pc = 0x206e70 := loop.pc.trans (by simp [PrepCopy.next,Nat.ne_of_lt hi])
  have idx : y.regs[1] = bump i := loop.idx.trans (ite_eq_right (by omega))
  have source := (loop.regs 6 (by decide) (by decide)).trans h.srcReg
  have inp := h.input (by omega)
  have out := h.area (by omega)
  apply PTrack.atPc pc
  refine PTrack.memory (HighCert.ip206e70 (a+bump i) (rd i hi))
    (fun c z => SlotModel.SysTransition.read8_private _ _ _ z (one_private (offA c i hi)))
    rfl ?_ ?_ fun _ => ?_
  · direct_regs [HighCert.Form.read8,source,idx]
    exact (inp.keep loop.mem.present).sub i 1 hi
  · intro _ _ _ mem
    cases mem
  direct_regs [HighCert.Form.read8]
  refine PTrack.memory (HighCert.ip206e74 (d+bump i) (wr i hi))
    (fun c z => SlotModel.SysTransition.store8X_private _ _ _ _ z (one_private (offD c i hi)))
    rfl ?_ ?_ fun _ => ?_
  · direct_regs [HighCert.Form.store8X,loop.ptr,idx]
    exact (out.keep loop.mem.present).sub i 1 hi
  · intro _ p v mem _
    simp [HighCert.Form.store8X,View.reg,Form.operandReg,gprNumber,rexR] at mem
    obtain ⟨rfl,get⟩ := copy_log loop hi (inp.present i hi) mem
    exact log i hi v get
  · direct_regs [HighCert.Form.store8X]
    exact PTrack.ofDirect (copy_tail (h.buffers (by omega)) h.bound hi loop)

theorem memcpy_ptrack (h : Caller s ret dst d src a n x)
    (rd : Stable D a n) (wr : Stable D d n) (log : Log J x.ram d a n)
    (offA : C → ∀ k, k < n → ¬ Kernel.Spec.PageTable.privatePage.contains (a + bump k))
    (offD : C → ∀ k, k < n → ¬ Kernel.Spec.PageTable.privatePage.contains (d + bump k)) :
    PTrack C D J (cost n) x (Post s ret dst d a n x) :=
  (PTrack.ofDirect (copy_start_high h)).bind fun _ start =>
    (PTrack.iterate (Loop x s dst d a n) (fun hi => copy_cycle_private h rd wr log offA offD hi)
      n (Nat.zero_add n) start).bind fun _ done =>
        PTrack.ofDirect (copy_restore h.stack h.target h.disjoint h.fetch h.len done)

end Kernel.Proofs.Direct.HighCopy
