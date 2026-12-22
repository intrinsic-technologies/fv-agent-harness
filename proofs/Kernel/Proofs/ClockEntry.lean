import Kernel.Proofs.ClockSites
import Kernel.Proofs.RngInit
import Kernel.Proofs.BusMemoryWords

namespace Kernel.Proofs.Direct.Clock
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

abbrev Regs := Vector Addr 32

def saved (x : View) :=
  memStore (memStore (memStore (memStore (memStore x.ram
    0x123ffd8 0x208020#64) 0x123ffd0 x.regs[5]) 0x123ffc8 x.regs[3])
    0x123ffc0 x.regs[0]) 0x123ffb8 0x206d1e#64

def stays (x y : Regs) : Prop :=
  ∀ j : Nat, ∀ h : j < 32, j ≠ 0 → j ≠ 2 → j ≠ 3 → j ≠ 4 → j ≠ 5 → j ≠ 7 →
    y[j] = x[j]

structure AtRead (x : View) (epoch : Addr) (y : View) : Prop where
  pc : y.pc = 0x2074f0
  sp : y.regs[4] = 0x123ffb8
  bp : y.regs[5] = 0x123ffd0
  arg : y.regs[7] = epoch
  temp : y.regs[3] = epoch
  flags : y.flags = x.flags
  ram : y.ram = saved x
  rest : stays x.regs y.regs

theorem prologue (rs : Regs) (flags : Addr) (m : Ram) (epoch : Addr)
    (sp : rs[4] = 0x123ffe0) (arg : memLoad m 0x801020 64 = epoch) :
    Cert 8 ⟨0x208013,rs,flags,m⟩ (AtRead ⟨0x208013,rs,flags,m⟩ epoch) := by
  clock_entry [sp]
  apply Cert.done
  simp only [sp]
  refine ⟨rfl,?_,?_,?_,?_,rfl,rfl,?_⟩
  · simp
  · simp
  · simpa using arg
  · simpa using arg
  · intro j hj a b c d e f
    simp [Ne.symm c,Ne.symm d,Ne.symm e,Ne.symm f]

variable [Kernel.Proofs.NetworkConfig]

theorem epoch_read {w e b x} (hb : Booted pin w e b) (r : Rng.Outcome e b x) :
    memLoad x.ram 0x801020 64 = e.bootEpochSec.toBitVec := by
  have arg : BusMemory.ValueAt b.cpu.external 0x801020 e.bootEpochSec.toBitVec := (boot_args hb).epoch
  refine Eq.trans (r.unchanged.load (a := 0x801020) (n := 64) ?_) (arg.ram rfl)
  refine ⟨by decide,by decide,?_⟩
  intro p lo hi
  unfold Rng.Untouched Rng.OutsideStack Rng.OutsideState Window
  change 0x801020 ≤ p.toNat at lo
  change p.toNat < 0x801028 at hi
  omega

theorem entry_cert {w e b x} (hb : Booted pin w e b) (r : Rng.Outcome e b x) :
    Cert 8 x (AtRead x e.bootEpochSec.toBitVec) := by
  have ip : x.pc = 0x208013 := r.pc
  have init : (⟨0x208013,x.regs,x.flags,x.ram⟩ : View) = x := by rw [← ip]
  exact init ▸ prologue x.regs x.flags x.ram _ r.sp (epoch_read hb r)

end Kernel.Proofs.Direct.Clock
