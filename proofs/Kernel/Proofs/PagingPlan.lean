import Kernel.Proofs.PagingLive
import Kernel.Proofs.ClockInit

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Paging
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

open Kernel.Spec.Guarantees.Definitions
variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
variable {i j k n : Nat} {b c d : PlatformState}

theorem caller (hb : Booted pin w e b) (q : Clock.Returned e sig b i c) :
    Caller (view c) := by
  refine ⟨q.pc,q.sp,(LayoutWords.boot hb).frame (q.frame.mono ?_),
    (BootPT.boot hb).frame (q.frame.mono ?_)⟩
  · intro p hp
    refine ⟨.inr (.inr (.inl hp)),?_⟩
    unfold inData at hp
    unfold Rng.Untouched Rng.OutsideStack Rng.OutsideState Clock.intact Window
    omega
  · intro p hp
    refine ⟨Inputs.tables hp,?_⟩
    unfold BootPT.area at hp
    unfold Rng.Untouched Rng.OutsideStack Rng.OutsideState Clock.intact Window
    omega

def Done (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState) : Resume.Post :=
  fun j d => ∃ i, 72 ≤ i ∧ i+cost ≤ j ∧ Clock.Returned e sig b i (traceWith e sig b i) ∧
    Actual (view (traceWith e sig b i)) d

omit [Kernel.Proofs.NetworkConfig] in
theorem Done.text (h : Done e sig b j c) : inText c.cpu.RIP := by
  obtain ⟨_,_,_,_,r⟩ := h
  rw [r.pc]
  exact ⟨by decide,by decide⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem data_frame
    (p : Addr) (lo : 0x20d000 ≤ p.toNat) (hi : p.toNat < 0x62a9f0) :
    Inputs p ∧ intact p := by
  refine ⟨?_,⟨by unfold Window; omega,?_⟩,by unfold Window; omega,?_⟩
  · unfold Inputs Workspace inData inBSS
    omega
  · intro s _ hp
    have := (BootPT.slot_bounds s).1
    unfold SlotInit.pages Window at hp
    omega
  · intro u
    have := u.bounds
    omega

omit [Kernel.Proofs.NetworkConfig] in
theorem Actual.data {x : View} (h : Actual x d) :
    Frame (fun p => inData p ∨ inBSS p) x.ram d.cpu.external := by
  refine h.frame.mono fun p hp => data_frame p ?_ ?_
  all_goals unfold inData inBSS at hp; omega

structure Returned (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState) (j : Nat)
    (d : PlatformState) : Prop where
  result : Done e sig b j d
  pc : d.cpu.RIP = 0x208025
  sp : d.cpu.GPR[4] = 0x123ffe0
  bp : d.cpu.GPR[5] = 0x123fff0
  bx : d.cpu.GPR[3] = b.cpu.GPR[7]
  flags : d.cpu.RFLAGS = 0x2
  tables : Tables d.cpu.external
  seed : Bytes d.cpu.external 0x629940 32 (Kernel.Spec.Elf.baByte e.bootSeed)
  counter : Bytes d.cpu.external 0x629960 8 (fun _ => 0)
  tsc : ∃ k, 62 ≤ k ∧ k+10+cost ≤ j ∧ Clock.Timestamp e sig b k ∧
    memLoad d.cpu.external 0x629968 64 = e.clock.sample k
  epoch : memLoad d.cpu.external 0x629970 64 = e.bootEpochSec.toBitVec
  data : Frame (fun p => (inData p ∨ inBSS p) ∧ ¬Window 0x629940 56 p)
    b.cpu.external d.cpu.external

omit [Kernel.Proofs.NetworkConfig] in
theorem Done.returned (h : Done e sig b j d) : Returned e sig b j d := by
  have result := h
  obtain ⟨i,_,delay,q,r⟩ := h
  let c := traceWith e sig b i
  have f : Frame (fun p => inData p ∨ inBSS p) c.cpu.external d.cpu.external := r.data
  refine ⟨result,r.pc,r.sp,r.bp.trans q.bp,r.bx.trans q.bx,?_,r.tables,
    q.seed.frame f (by decide) ?_,q.counter.frame f (by decide) ?_,?_,?_,?_⟩
  · change d.cpu.RFLAGS = _
    have eq : d.cpu.RFLAGS = (addSpec 0x123ffc0#64 8#64).2.store c.cpu.RFLAGS := r.flags
    rw [eq,q.flags]
    decide +kernel
  · intro p hp; right; unfold inBSS; unfold Window at hp; omega
  · intro p hp; right; unfold inBSS; unfold Window at hp; omega
  · obtain ⟨k,lo,hi,time,_,load⟩ := q.tsc
    refine ⟨k,lo,by omega,time,?_⟩
    exact (f.load (a := 0x629968) (n := 64) (by
      refine ⟨by decide,by decide,?_⟩
      intro p low high
      right; simp [inBSS] at *; omega)).trans load
  · exact (f.load (a := 0x629970) (n := 64) (by
      refine ⟨by decide,by decide,?_⟩
      intro p low high
      right; simp [inBSS] at *; omega)).trans q.epoch
  · apply Frame.trans _ (f.mono fun _ hp => hp.1)
    apply q.frame.mono
    intro p hp
    unfold inData inBSS Window at hp
    unfold Inputs Workspace inData inBSS Rng.Untouched Rng.OutsideStack Rng.OutsideState Clock.intact Window
    omega

end Kernel.Proofs.Direct.Paging
