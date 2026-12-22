import Kernel.Proofs.RngCycle

namespace Kernel.Proofs.Direct.Rng
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def caller (m : Ram) (rs : Regs) : Ram :=
  memStore (memStore (memStore (memStore m 0x123fff0 rs[5])
    0x123ffe8 rs[3]) 0x123ffe0 rs[0]) 0x123ffd8 0x208013#64

def stack (m : Ram) (rs : Regs) : Ram := memStore (caller m rs) 0x123ffd0 0x123fff0#64

def passthrough (old new : Regs) : Prop :=
  ∀ j : Nat, ∀ h : j < 32, j ≠ 0 → j ≠ 1 → j ≠ 3 → j ≠ 4 → j ≠ 5 → j ≠ 7 →
    new[j] = old[j]

structure AtLoop (old : Regs) (m : Ram) (x : View) : Prop where
  pc : x.pc = 0x2067b0
  index : x.regs[0] = 0
  key : x.regs[3] = old[7]
  sp : x.regs[4] = 0x123ffd0
  bp : x.regs[5] = 0x123ffd0
  seed : x.regs[7] = 0x801000
  rest : passthrough old x.regs
  flags : ∃ f : StatusFlags, x.flags = f.store 2
  memory : x.ram = stack m old

theorem prologue (rs : Regs) (m : Ram) (sp : rs[4] = 0x123fff8) :
    Cert 11 ⟨0x208000,rs,2,m⟩ (AtLoop rs m) := by
  rng_entry [sp]
  apply Cert.done
  simp only [sp]
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,⟨_,rfl⟩,rfl⟩
  · simp [xorSpec]
  · simp
  · simp
  · simp
  · simp
  · intro j hj a b c d e f
    simp [Ne.symm a,Ne.symm c,Ne.symm d,Ne.symm e,Ne.symm f]

end Kernel.Proofs.Direct.Rng
