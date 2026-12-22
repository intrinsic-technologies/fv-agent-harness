import Kernel.Proofs.NanoTimeFrequency
import Kernel.Proofs.NanoTimeSysMemory
import Kernel.Proofs.RunColdRetention

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ColdGuard
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 470000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {model a c : PlatformState} {i j k : Nat} {m n : Ram} {p : Addr}

def SessionByte (p : Addr) : Prop := Window 0x20d200 8 p ∨ Window 0x629940 56 p

omit [Kernel.Proofs.NetworkConfig] in
theorem SessionByte.inputs (hp : SessionByte p) : Inputs p := by
  unfold SessionByte Window at hp
  unfold Inputs Workspace inData
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem SessionByte.offDevice (hp : SessionByte p) (hw : valid w) : ¬ NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w p := by
  unfold NicMemory
  rw [nic_addr hw]
  change ¬ DeviceSafe p
  unfold DeviceSafe
  unfold SessionByte Window at hp
  omega

structure Session (e : PlatformEnv) (sig : SignalSchedule) (model : PlatformState)
    (k : Nat) (m : Ram) : Prop where
  sample : Direct.Clock.Timestamp e sig model k
  key : Direct.Rng.copied (Kernel.Spec.Elf.baByte e.bootSeed) 8 m
  counter : WordAt m 0x629960 0
  start : WordAt m 0x629968 (e.clock.sample k)
  seconds : WordAt m 0x629970 e.bootEpochSec.toBitVec
  rate : WordAt m 0x20d200 2900

namespace Session

omit [Kernel.Proofs.NetworkConfig] in
theorem mhz (h : Session e sig model k m) : NanoTime.mhz m = 2900 := h.rate.read

omit [Kernel.Proofs.NetworkConfig] in
theorem nonzero (h : Session e sig model k m) : NanoTime.mhz m ≠ 0 := by
  rw [h.mhz]
  decide

omit [Kernel.Proofs.NetworkConfig] in
theorem boot (h : Session e sig model k m) : NanoTime.boot m = e.clock.sample k := h.start.read

omit [Kernel.Proofs.NetworkConfig] in
theorem epoch (h : Session e sig model k m) : NanoTime.Sys.epoch m = e.bootEpochSec.toBitVec :=
  h.seconds.read

omit [Kernel.Proofs.NetworkConfig] in
theorem frame (h : Session e sig model k m) (fr : Frame SessionByte m n) :
    Session e sig model k n := by
  have word {addr v : Addr} (atM : WordAt m addr v)
      (inside : Inside SessionByte addr 8) : WordAt n addr v :=
    atM.frame fr (fun _ lt => inside.byte _ lt)
  refine ⟨h.sample,?_,word h.counter ?_,word h.start ?_,word h.seconds ?_,word h.rate ?_⟩
  · apply Bytes.frame h.key fr (by decide)
    intro p hp
    right
    unfold Window at *
    omega
  all_goals
    refine ⟨by decide,by decide,?_⟩
    intro p lo hi
    simp only [BitVec.reduceToNat] at lo hi
    unfold SessionByte Window
    omega

theorem coldFrequency (hb : Booted pin w e model) (atA : ColdPhase.At w e sig model i a) :
    NanoTime.mhz a.cpu.external = 2900 := by
  refine (NanoTime.freq_frame ((RunCold.retained hb atA.path).mono ?_)).trans
    (NanoTime.freq_boot hb)
  intro p hp
  unfold RunMac.LocalStore Workspace
  rw [InterruptFrame.inside]
  unfold inData at hp
  omega

omit [Kernel.Proofs.NetworkConfig] in
private theorem wordOfRead {addr v : Addr} (present : Present m) (inside : Inside Inputs addr 8)
    (rd : memLoad m addr 64 = v) : WordAt m addr v := by
  rw [← rd]
  exact BusMemory.of_present m addr 64 (fun _ lt => present _ (inside.byte _ lt))

theorem ofCold (hb : Booted pin w e model) (atA : ColdPhase.At w e sig model i a)
    (ret : Direct.Paging.Returned e sig model j c) (prior : j ≤ i)
    (kept : Frame (Window 0x629940 56) c.cpu.external a.cpu.external) :
    ∃ k, 62 ≤ k ∧ k+10+Direct.Paging.cost ≤ i ∧ Session e sig model k a.cpu.external := by
  obtain ⟨k,lo,hi,ts,tick⟩ := ret.tsc
  have pres := atA.reached.hb.present
  have seed := ret.seed.frame kept (by decide) (by intro p hp; unfold Window at *; omega)
  have count := ret.counter.frame kept (by decide) (by intro p hp; unfold Window at *; omega)
  refine ⟨k,lo,Nat.le_trans hi prior,ts,seed,?_,wordOfRead pres NanoTime.boot_input ?_,
    wordOfRead pres (by direct_guard []) ?_,wordOfRead pres NanoTime.mhz_input (coldFrequency hb atA)⟩
  · intro u hu
    have point := count u hu
    rw [BitVec.ofNat_add] at point
    simpa [octet] using point
  · refine (kept.load (a := 0x629968) (n := 64) ?_).trans tick
    refine ⟨by decide,by decide,?_⟩
    intro p l r
    simp only [BitVec.reduceToNat] at l r
    unfold Window
    omega
  · refine (kept.load (a := 0x629970) (n := 64) ?_).trans ret.epoch
    refine ⟨by decide,by decide,?_⟩
    intro p l r
    simp only [BitVec.reduceToNat] at l r
    unfold Window
    omega

end Session
end Kernel.Proofs.Direct.ColdGuard
