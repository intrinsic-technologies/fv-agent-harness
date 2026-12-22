import Kernel.Proofs.UserRunService
import Kernel.Proofs.UserStateCore
import Kernel.Proofs.UserStateRegion
import Kernel.Proofs.DmaRun

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.UserRun
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Checked.Execution Kernel.Spec.PageTable RunSecurity
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 700000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
variable {k : Nat} {b c a d : PlatformState} {i : Fin 16} {t u : BusCpu} {m n : Ram}
variable {S : Addr → Prop} {p : Addr}

structure Compared (i : Fin 16) (t u : BusCpu) (m n : Ram) : Prop extends UserInstr.Replay t u m n where
  frame : Frame (Away i) n u.external.ram
  ist : ∀ p, NmiFrameBytes awsInterruptProfile p →
    peek t.external.ram p = peek u.external.ram p ∨
      (peek t.external.ram p = peek m p ∧ peek u.external.ram p = peek n p)

structure Retired (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (k : Nat) (c : PlatformState) (i : Fin 16) (t : BusCpu) : Prop where
  step : BusStep e (raiseSignal (sig k) c) t
  writes : Writes w awsInterruptProfile sig k c i t
  masked : t.RFLAGS.extractLsb' 9 1 = 0#1
  ports : NoPortIo (complete e (raiseSignal (sig k) c) t).2
  uart : t.external.writesRev = []
  stores : StoreBound i e (raiseSignal (sig k) c)
  replay : ∀ st m, UserInstr.Visible i (raiseSignal (sig k) c).cpu.external m →
    ∃ u, UserInstr.Alternate e (raiseSignal (sig k) c) st m u ∧
      Compared i t u (raiseSignal (sig k) c).cpu.external m
  precise : StoreCases i e (raiseSignal (sig k) c) c t

def Attempt (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (k : Nat) (c : PlatformState) (i : Fin 16) : Prop :=
  let a := raiseSignal (sig k) c
  (UserGap e a ∧ ∀ m, UserInstr.Visible i a.cpu.external m → UserGap e (replaceRam a m)) ∨
    ∃ t, Retired w e sig k c i t

omit [Kernel.Proofs.NetworkConfig] in
private theorem synchronous_frame {s : X86.State Ram} (h : UserInstr.Post i s t) :
    Frame (Away i) s.external t.external.ram :=
  h.frame.mono fun _ hp hit => hit.elim hp.1 fun j => hp.2.1 j.2

omit [Kernel.Proofs.NetworkConfig] in
theorem synchronous_ist {s : X86.State Ram} (h : UserInstr.Post i s t) :
    Frame (NmiFrameBytes awsInterruptProfile) s.external t.external.ram := by
  apply h.frame.mono
  intro p hp
  change 0x1208fd8 ≤ p.toNat ∧ p.toNat < 0x1209000 at hp
  rintro (slot | ⟨_,trap⟩)
  · have := UserState.slot_high (s := i) slot
    omega
  · change (0x123ffd0 ≤ p.toNat ∧ p.toNat < 0x1240000) ∨
      (0x121ffd0 ≤ p.toNat ∧ p.toNat < 0x1220000) at trap
    omega

omit [Kernel.Proofs.NetworkConfig] in
theorem of_sweep (hw : valid w) (masked : c.cpu.RFLAGS.extractLsb' 9 1 = 0#1)
    (h : UserInstr.Outcome i e (raiseSignal (sig k) c)) : Attempt w e sig k c i := by
  rcases h with gap | ⟨v,step,post,again⟩
  · exact .inl gap
  refine .inr ⟨v,step,post_writes hw post,(post_preserved hw masked post).masked,
    ⟨post.reads,post.writes⟩,post.uart,post_bound step post,?_,post_cases step post⟩
  intro st m view
  obtain ⟨z,other,pair,last⟩ := again st m view
  exact ⟨z,other,pair,synchronous_frame last,fun p hp =>
    .inr ⟨synchronous_ist post p hp,synchronous_ist last p hp⟩⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem Attempt.retired (h : Attempt w e sig k c i)
    (step : BusStep e (raiseSignal (sig k) c) t) : Retired w e sig k c i t := by
  obtain ⟨v,ret⟩ := h.resolve_left fun g => noGap step g.1
  exact bus_unique ret.step step ▸ ret

omit [Kernel.Proofs.NetworkConfig] in
theorem Retired.preserved (h : Retired w e sig k c i t) (hw : valid w) :
    Preserved w c t := UserRun.preserved hw h.writes h.masked

theorem Retired.full_frame {I : Invariant} (r : Retired w e sig k c i t)
    (h : At I w e sig b k c) :
    Frame (Stable i) c.cpu.external (complete e (raiseSignal (sig k) c) t).1.cpu.external :=
  stable h.boot.1 r.writes r.step (h.cfg.symm ▸ (entry h.boot).dma)
    (h.cfg.symm ▸ (entry h.boot).bar)

omit [Kernel.Proofs.NetworkConfig] in
theorem protected_frame (f : Frame (Stable i) m n) : Frame UserState.Protected m n :=
  f.mono fun _ hp => hp.elim (fun table => .inr (.inr (.inl table))) fun desc => .inr (.inl desc)

theorem Retired.slot {I : Invariant} (r : Retired w e sig k c i t)
    (h : At I w e sig b k c) (slot : UserState.OnSlot i c)
    (regs : UserState.Preserves c.cpu (complete e (raiseSignal (sig k) c) t).1.cpu)
    (usr : UserState.User (complete e (raiseSignal (sig k) c) t).1.cpu) :
    UserState.OnSlot i (complete e (raiseSignal (sig k) c) t).1 :=
  slot.transfer regs (protected_frame (r.full_frame h)) usr

omit [Kernel.Proofs.NetworkConfig] in
theorem Attempt.noMmio (h : Attempt w e sig k c i) (hw : valid w)
    (step : BusStep e (raiseSignal (sig k) c) t) :
    CpuNoMmioReads w e (raiseSignal (sig k) c) := by
  let a := raiseSignal (sig k) c
  letI : Bindings := mkStepBindings e.staticBindings a.tsc
  have ret := h.retired step
  change CpuNoMmioReads w e a
  refine ⟨{t with external := t.external.ram},t.external.writesRev.reverse,?_,?_⟩
  · unfold Uart.runCpu
    rw [show Uart.instruction a.cpu (e.uartStatus a.stepNum) = some (.next t) from step]
  intro st m back eq
  obtain ⟨v,run,pair⟩ := ret.replay st m (UserInstr.Visible.mmio hw back eq)
  refine ⟨{v with external := v.external.ram},?_,?_,(pair.toReplay.busAgree eq).ram,?_⟩
  · unfold Uart.runCpu
    rw [show Uart.instruction {a.cpu with external := m} st = some (.next v) from run,pair.uart]
  · exact congrArg (fun z : BusCpu => {z with external := v.external.ram}) pair.cpu
  · intro p hit
    apply pair.frame
    unfold MmioMemory at hit
    rw [nic_addr hw] at hit
    change (0xa8000000 ≤ p.toNat ∧ p.toNat < 0xa8002000) ∨
      (0xea600000 ≤ p.toNat ∧ p.toNat < 0xea601000) at hit
    have away : ¬ UserState.Writes i p := by
      intro write
      have := write.bounds
      omega
    exact ⟨fun x => away (.inl x),fun x => away (.inr (.inl x)),fun x => away (.inr (.inr x))⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem visible (inc : ∀ p, S p → UserInstr.Hidden i p) (back : SameBacking n m)
    (eq : AgreeOutside S n m) : UserInstr.Visible i m n :=
  ⟨back,fun p hp => eq p (fun hs => hp (inc p hs))⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem Retired.compare (h : Retired w e sig k c i t)
    (view : UserInstr.Visible i (raiseSignal (sig k) c).cpu.external m) :
    ∃ u, BusStep e (replaceRam (raiseSignal (sig k) c) m) u ∧
      Compared i t u (raiseSignal (sig k) c).cpu.external m :=
  h.replay (e.uartStatus (raiseSignal (sig k) c).stepNum) m view

omit [Kernel.Proofs.NetworkConfig] in
theorem Attempt.gaps (h : Attempt w e sig k c i) (inc : ∀ p, S p → UserInstr.Hidden i p) :
    GapIndependent e (raiseSignal (sig k) c) S := by
  intro m back eq
  have view := visible inc back eq
  rcases h with ⟨gap,replay⟩ | ⟨_,ret⟩
  · exact iff_of_true gap (replay m view)
  obtain ⟨_,run,_⟩ := ret.compare view
  exact iff_of_false (noGap ret.step) (noGap run)

omit [Kernel.Proofs.NetworkConfig] in
private theorem off_data (hp : OtherSlotsPageTables Kernel.Spec.PinnedKernel.pinnedKernel i p) : ¬ HiddenSlotData Kernel.Spec.PinnedKernel.pinnedKernel i p := by
  obtain ⟨j,_,range⟩ := hp
  have := UserState.slot_tables (s := j) range
  rintro (code | stack | pool | ⟨l,_,slot⟩)
  · have hi : p.toNat < 0x1200000 := code.2
    omega
  · have hi : p.toNat < 0x1600000 := stack.1.2
    omega
  · have lo : 0x100000000 ≤ p.toNat := pool.1
    omega
  · have hi := UserState.slot_high (s := l) slot
    omega

omit [Kernel.Proofs.NetworkConfig] in
theorem Attempt.hidden (h : Attempt w e sig k c i)
    (back : SameBacking m (raiseSignal (sig k) c).cpu.external)
    (eq : AgreeOutside (HiddenFromSlot Kernel.Spec.PinnedKernel.pinnedKernel i) m (raiseSignal (sig k) c).cpu.external) :
    HiddenTest e (raiseSignal (sig k) c) i m := by
  have inc : ∀ p, HiddenFromSlot Kernel.Spec.PinnedKernel.pinnedKernel i p → UserInstr.Hidden i p := fun _ hp => .inl hp
  refine ⟨(h.gaps inc m back eq).mp,?_⟩
  intro t ht
  obtain ⟨v,step,pair⟩ := (h.retired ht).compare (visible inc back eq)
  exact ⟨v,step,pair.toReplay.busAgree eq,fun smaller p hp =>
    pair.bytes p (smaller p (off_data hp)).symm⟩

theorem Attempt.dma (h : Attempt w e sig k c i) (hw : valid w)
    (change : DmaChange w e sig b k (raiseSignal (sig k) c) m) :
    DmaTest e (raiseSignal (sig k) c) m := by
  have inc : ∀ p, c6iMetalLayout.nicDma.contains p → UserInstr.Hidden i p :=
    fun _ hp => .inr (.inl hp)
  refine ⟨(h.gaps inc m change.backing change.outside).mp,?_⟩
  intro t ht
  obtain ⟨v,step,pair⟩ := (h.retired ht).compare (visible inc change.backing change.outside)
  exact ⟨v,step,pair.toReplay.busAgree change.outside,pair.frame.mono fun _ hp =>
    nic_away hw (.inl hp)⟩

theorem Attempt.ring (h : Attempt w e sig k c i) (hw : valid w)
    (device : RetiresAt e (raiseSignal (sig k) c) →
      DeviceRule w e sig b k (raiseSignal (sig k) c)) :
    RingContract w e sig b k c i awsInterruptProfile :=
  ⟨fun back eq => h.hidden back eq,fun change => h.dma hw change,
    fun step _ => (h.retired step).writes,device⟩

end Kernel.Proofs.Direct.UserRun
