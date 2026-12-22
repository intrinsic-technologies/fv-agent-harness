import Kernel.Proofs.RngSecurity
import Kernel.Proofs.CertificateLift

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Rng
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
variable {b c : PlatformState} {k j n : Nat} {I : PlatformState → Prop}

structure Returned (e : PlatformEnv) (b c : PlatformState) : Prop where
  result : ∃ y, Outcome e b y ∧ Matches y (view c)
  pc : c.cpu.RIP = 0x208013
  count : c.cpu.GPR[0] = 32
  sp : c.cpu.GPR[4] = 0x123ffe0
  bp : c.cpu.GPR[5] = 0x123fff0
  flags : c.cpu.RFLAGS = 0x46
  seed : Bytes c.cpu.external 0x629940 32 (Kernel.Spec.Elf.baByte e.bootSeed)
  counter : Bytes c.cpu.external 0x629960 8 (fun _ => 0)
  frame : Frame (fun p => Inputs p ∧ Untouched p) b.cpu.external c.cpu.external

omit [Kernel.Proofs.NetworkConfig] in
theorem returned {y} (h : Outcome e b y) (m : Matches y (view c)) : Returned e b c := by
  have regs : c.cpu.GPR = y.regs := m.regs
  refine ⟨⟨_,h,m⟩,m.pc.trans h.pc,by rw [regs]; exact h.count,by rw [regs]; exact h.sp,
    by rw [regs]; exact h.bp,m.flags.trans h.flags,?_,?_,?_⟩
  · apply h.seedBytes.frame m.mem (by decide)
    intro p hp; unfold Window at hp; exact .inl (.inl (by omega))
  · apply h.counter.frame m.mem (by decide)
    intro p hp; unfold Window at hp; exact .inl (.inl (by omega))
  · exact (h.unchanged.mono fun _ p => p.2).trans (m.mem.mono fun _ p => p.1)

def Finished (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState)
    (I : PlatformState → Prop) : Resume.Post :=
  fun j c => Reached w e sig b j c ∧ I c ∧ Returned e b c

theorem doneSecurity (hb : Booted pin w e b)
    (path : Span e sig (ColdEdge w e sig) 0 b j c) (h : Finished w e sig b I j c) :
    Security w e sig b j ∧ I (traceWith e sig b j) ∧ Returned e b (traceWith e sig b j) := by
  obtain ⟨reach,inv,r⟩ := h
  have eq := reach.actual
  subst c
  refine ⟨Security.ofPath hb path ?_,inv,r⟩
  rw [r.pc]
  exact ⟨by decide,by decide⟩

theorem bound (hb : Booted pin w e b) (inv : I b) (h : Rules w e sig b (ColdEdge w e sig) I)
    (stop : Resume.Ceases sig n) :
    ∃ j, 54 ≤ j ∧ j ≤ 54 + 2 * Resume.arrivals sig n ∧ Security w e sig b j ∧
      I (traceWith e sig b j) ∧ Returned e b (traceWith e sig b j) := by
  obtain ⟨j,c,path,lo,hi,reach,v,_,p,m⟩ := (boot_certificate hb).finish (i := 0)
    ⟨Boundary.boot hb,rfl,covered_zero⟩ (.refl _) inv h stop
  rw [Resume.boot_budget hb] at hi
  exact ⟨j,lo,hi,doneSecurity (I := I) hb path ⟨reach,v,returned p m⟩⟩

end Kernel.Proofs.Direct.Rng
