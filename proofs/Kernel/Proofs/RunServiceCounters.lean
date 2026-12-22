import Kernel.Proofs.RunServiceDriver
import Kernel.Proofs.NicBarRxPlan
import Kernel.Proofs.UserRunOutcome

namespace Kernel.Proofs.Direct.RunService
open X86.Machine X86Proofs Kernel.Spec Kernel.Proofs.Checked.Ena Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

abbrev CounterBytes := Window 0x62a9e8 4

structure Words (m : Ram) (h t : Nat) : Prop where
  head : memLoad m 0x62a9e8#64 16 = BitVec.ofNat 16 h
  tail : NicBar.Rx.tail m t

abbrev Counters (m : Ram) (h : Nat) := Words m h (h+32)

variable {e : PlatformEnv} {sig : SignalSchedule} {w : InitialWorld}
  {b x y : PlatformState} {k j h t : Nat} {o : StepObs} {m r : Ram}
  {u : BusCpu} {i : Fin 16}

theorem head_range : Inside CounterBytes 0x62a9e8#64 2 := by
  refine ⟨by decide,by decide,?_⟩
  intro p lo hi
  change 0x62a9e8 ≤ p.toNat at lo
  change p.toNat < 0x62a9ea at hi
  unfold CounterBytes Window
  omega

theorem tail_range : Inside CounterBytes 0x62a9ea#64 2 := by
  refine ⟨by decide,by decide,?_⟩
  intro p lo hi
  change 0x62a9ea ≤ p.toNat at lo
  change p.toNat < 0x62a9ec at hi
  unfold CounterBytes Window
  omega

theorem counter_input {p : Addr} (hp : CounterBytes p) : Inputs p := by
  unfold CounterBytes Window at hp
  exact .inl (.inl ⟨by omega,by omega⟩)

theorem Words.frame (a : Words m h t) (fr : Frame CounterBytes m r) : Words r h t :=
  ⟨(fr.load (n := 16) head_range).trans a.head,(fr.load (n := 16) tail_range).trans a.tail⟩

theorem Words.headByte (a : Words m h t) :
    memLoad m 0x62a9e8#64 8 = BitVec.ofNat 8 h := by
  have eq := X86Proofs.Refine.extractLsb'_memLoad m 0x62a9e8#64 (n := 16) 0 8
    (by decide) (by decide) (by decide)
  rw [← show (0x62a9e8#64 + BitVec.ofNat 64 (0 / 8)) = 0x62a9e8#64 by rfl,← eq]
  rw [a.head,← BitVec.setWidth_eq_extractLsb' (by decide),BitVec.setWidth_ofNat_of_le (by decide)]

theorem Words.afterHead (a : Words m h t) :
    Words (memStore m 0x62a9e8#64 (memLoad m 0x62a9e8#64 16 + 1)) (h+1) t := by
  constructor
  · rw [read_back _ _ _ (by decide) (by decide),a.head,BitVec.ofNat_add]
    rfl
  · unfold NicBar.Rx.tail
    rw [read_past _ _ _ _ _ (by decide)]
    exact a.tail

theorem Words.afterTail (a : Words m h t) :
    Words (memStore m 0x62a9ea#64 ((counter t + 1#32).setWidth 16)) h (t+1) := by
  constructor
  · rw [read_past _ _ _ _ _ (by decide)]
    exact a.head
  · unfold NicBar.Rx.tail
    rw [read_back _ _ _ (by decide) (by decide),BitVec.ofNat_add]
    have inc (v : BitVec 16) :
        ((v.setWidth 32 + 1#32).setWidth 16) = v + 1 := by bv_kernel
    exact inc _

theorem Counters.word (a : Counters m (h+1)) :
    ((memLoad m 0x62a9ea#64 16).setWidth 32).toNat = (h+33)%65536 := by
  have eq := a.tail
  unfold NicBar.Rx.tail at eq
  rw [eq,BitVec.toNat_setWidth,BitVec.toNat_ofNat]
  omega

variable [Kernel.Proofs.NetworkConfig]

omit [Kernel.Proofs.NetworkConfig] in
theorem Words.user (a : Words x.cpu.external h t) (hw : valid w)
    (sched : Scheduled e sig b k x) (ret : UserRun.Retired w e sig k x i u) :
    Words (complete e (raiseSignal (sig k) x) u).1.cpu.external h t := by
  apply a.frame
  apply (UserRun.stable hw ret.writes ret.step sched.dma
    ((Service.bar_base _).trans (nic_addr hw).symm)).mono
  intro p hp
  left
  unfold CounterBytes Window at hp
  change 0x200000 ≤ p.toNat ∧ p.toNat < 0x1200000
  omega

theorem Counters.first (posted : NicBar.Posted w e sig b k x j y)
    (zero : memLoad x.cpu.external 0x62a9e8#64 16 = 0) :
    Counters y.cpu.external 0 ∧ Active e sig b 0 [] j y := by
  have hw := posted.ready.cpu.world
  have outside : Inside (NicBar.Rx.Outside w) 0x62a9e8#64 2 := by
    refine ⟨head_range.1,head_range.2.1,?_⟩
    intro p lo hi
    have hp := counter_input (head_range.2.2 p lo hi)
    refine ⟨Inputs.stable hw hp,NicBar.regionOutside hw p (.inl (.inr (.inr hp))),?_⟩
    change p.toNat < 0x62a9ea at hi
    unfold Window
    omega
  refine ⟨⟨?_,posted.count⟩,posted.running⟩
  rw [posted.frame.load (n := 16) outside,zero]
  rfl

end Kernel.Proofs.Direct.RunService
