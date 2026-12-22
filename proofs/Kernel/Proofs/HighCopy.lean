import Kernel.Proofs.HighCopyRanges
import Kernel.Proofs.HighCertSites

namespace Kernel.Proofs.Direct.HighCopy
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

open HighCert (Track)
variable {s ret dst d src a : Addr} {x y : View} {n i : Nat}
variable {D : Addr → Prop} {J : Addr → UInt8 → Prop}

theorem zero_cycle_high (h : ZeroCaller s ret dst d x)
    (log : ∀ k, k < 4096 → J (d + bump k) 0)
    (hi : i < 512) (loop : ZeroLoop x s dst d i y) :
    Track D J 4 y (ZeroLoop x s dst d (i+1)) := by
  have pc : y.pc = 0x206f70 := loop.pc.trans (by simp [ZeroPage.next,Nat.ne_of_lt hi])
  have area : HighCert.Store x.ram dst d 4096 := ⟨.inl h.high,h.present⟩
  have stable : Stable D (ZeroPage.offset d i) 8 :=
    high_stable (h.high.sub (8*i) 8 (by omega))
  apply Track.atPc pc
  refine Track.memory (HighCert.ip206f70 (ZeroPage.offset d i) stable) rfl ?_ ?_ fun _ => ?_
  · direct_regs [HighCert.Form.storeImm,loop.ptr,loop.index,scaled]
    exact (area.keep loop.keep).sub (8*i) 8 (by omega)
  · intro _ p v mem _
    obtain ⟨k,hk,rfl,rfl⟩ := zero_log (d := d) hi mem
    exact log k hk
  · exact Track.ofDirect (zero_tail h hi loop)

theorem kzero_page_track (h : ZeroCaller s ret dst d x)
    (log : ∀ k, k < 4096 → J (d + bump k) 0) :
    Track D J 2060 x (ZeroPost s ret dst d x) :=
  (Track.ofDirect (zero_start h)).bind (k := 2050) fun _ start =>
    (Track.iterate (ZeroLoop x s dst d) (fun hi => zero_cycle_high h log hi)
      512 rfl start).bind (k := 2) fun _ done => Track.ofDirect (zero_restore h done)

theorem kzero_page (h : ZeroCaller s ret dst d x) :
    HighCert.Cert 2060 x (ZeroPost s ret dst d x) :=
  kzero_page_track h (fun _ _ => trivial)

theorem copy_cycle (h : Caller s ret dst d src a n x)
    (rd : Stable D a n) (wr : Stable D d n) (log : Log J x.ram d a n)
    (hi : i < n) (loop : Loop x s dst d a n i y) :
    Track D J 5 y (Loop x s dst d a n (i+1)) := by
  have pc : y.pc = 0x206e70 := loop.pc.trans (by simp [PrepCopy.next,Nat.ne_of_lt hi])
  have idx : y.regs[1] = bump i := loop.idx.trans (ite_eq_right (by omega))
  have source := (loop.regs 6 (by decide) (by decide)).trans h.srcReg
  have inp := h.input (by omega)
  have out := h.area (by omega)
  apply Track.atPc pc
  refine Track.memory (HighCert.ip206e70 (a+bump i) (rd i hi)) rfl ?_ ?_ fun _ => ?_
  · direct_regs [HighCert.Form.read8,source,idx]
    exact (inp.keep loop.mem.present).sub i 1 hi
  · intro _ _ _ mem
    cases mem
  direct_regs [HighCert.Form.read8]
  refine Track.memory (HighCert.ip206e74 (d+bump i) (wr i hi)) rfl ?_ ?_ fun _ => ?_
  · direct_regs [HighCert.Form.store8X,loop.ptr,idx]
    exact (out.keep loop.mem.present).sub i 1 hi
  · intro _ p v mem _
    simp [HighCert.Form.store8X,View.reg,Form.operandReg,gprNumber,rexR] at mem
    obtain ⟨rfl,get⟩ := copy_log loop hi (inp.present i hi) mem
    exact log i hi v get
  · direct_regs [HighCert.Form.store8X]
    exact Track.ofDirect (copy_tail (h.buffers (by omega)) h.bound hi loop)

theorem memcpy_track (h : Caller s ret dst d src a n x)
    (rd : Stable D a n) (wr : Stable D d n) (log : Log J x.ram d a n) :
    Track D J (cost n) x (Post s ret dst d a n x) :=
  (Track.ofDirect (copy_start_high h)).bind fun _ start =>
    (Track.iterate (Loop x s dst d a n) (fun hi => copy_cycle h rd wr log hi)
      n (Nat.zero_add n) start).bind fun _ done =>
        Track.ofDirect (copy_restore h.stack h.target h.disjoint h.fetch h.len done)

theorem memcpy (h : Caller s ret dst d src a n x)
    (rd : Stable (fun _ => False) a n) (wr : Stable (fun _ => False) d n) :
    HighCert.Cert (cost n) x (Post s ret dst d a n x) :=
  memcpy_track h rd wr (fun _ _ _ _ => trivial)

end Kernel.Proofs.Direct.HighCopy
