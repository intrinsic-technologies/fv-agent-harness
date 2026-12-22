import Kernel.Proofs.ClockPlan

namespace Kernel.Proofs.Direct.Clock
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Kernel.Spec.Guarantees.Definitions
variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
variable {b c : PlatformState} {i j k n : Nat}

structure Returned (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState) (j : Nat)
    (c : PlatformState) : Prop where
  result : Done e sig b j c
  pc : c.cpu.RIP = 0x208020
  sp : c.cpu.GPR[4] = 0x123ffe0
  bp : c.cpu.GPR[5] = 0x123fff0
  bx : c.cpu.GPR[3] = b.cpu.GPR[7]
  flags : c.cpu.RFLAGS = 0x2
  tsc : ∃ k, 62 ≤ k ∧ k+10 ≤ j ∧ Timestamp e sig b k ∧
    c.cpu.GPR[0] = e.clock.sample k ∧
    memLoad c.cpu.external 0x629968 64 = e.clock.sample k
  epoch : memLoad c.cpu.external 0x629970 64 = e.bootEpochSec.toBitVec
  seed : Bytes c.cpu.external 0x629940 32 (Kernel.Spec.Elf.baByte e.bootSeed)
  counter : Bytes c.cpu.external 0x629960 8 (fun _ => 0)
  frame : Frame (fun p => Inputs p ∧ Rng.Untouched p ∧ intact p) b.cpu.external c.cpu.external

theorem final_flags : (addSpec 0x123ffc0#64 8#64).2.store 0x46 = 0x2 := by decide +kernel

theorem Done.returned (h : Done e sig b j c) : Returned e sig b j c := by
  have result := h
  obtain ⟨i,k,lo,delay,hi,_,ts,x,y,rx,p,m⟩ := h
  have rg : c.cpu.GPR = y.regs := m.regs
  have rest : Frame (fun p => Inputs p ∧ intact p) x.ram c.cpu.external :=
    (p.frame.mono (fun _ h => h.2)).trans (m.mem.mono (fun _ h => h.1))
  have bytes (a : Nat) (l : Nat) (lo : 0x629940 ≤ a) (hi : a+l ≤ 0x629968)
      {f : Nat → UInt8} (old : Bytes x.ram a l f) : Bytes c.cpu.external a l f := by
    apply old.frame rest (by omega)
    intro p hp; unfold Window at hp
    exact ⟨.inl (.inl (by omega)),by unfold intact Window; omega⟩
  refine ⟨result,m.pc.trans p.pc,by rw [rg,p.sp],by rw [rg,p.bp,rx.bp],by rw [rg,p.bx,rx.key],
    m.flags.trans (p.flags.trans ?_),⟨k,by omega,hi,ts,by rw [rg,p.ax],?_⟩,?_,
    bytes _ _ (by decide) (by decide) rx.seedBytes,
    bytes _ _ (by decide) (by decide) rx.counter,?_⟩
  · rw [rx.flags]; exact final_flags
  · exact (m.mem.load (a := 0x629968) (n := 64) (by direct_bounds)).trans p.start
  · exact (m.mem.load (a := 0x629970) (n := 64) (by direct_bounds)).trans p.seconds
  · exact (rx.unchanged.mono (fun _ h => h.2.1)).trans (rest.mono (fun _ h => ⟨h.1,h.2.2⟩))

end Kernel.Proofs.Direct.Clock
