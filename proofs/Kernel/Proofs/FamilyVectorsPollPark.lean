import Kernel.Proofs.FamilyVectorsPollReturn
import Kernel.Proofs.FamilyVectorsPollEntryPark
import Kernel.Proofs.FamilyVectorsPollThrough

namespace Kernel.Proofs.Direct.SlotModel.Borrow.Poll
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.SlotModel.Schedule (roundSlot retrySp stateWord)
open Kernel.Proofs.Direct.ProcessRun (fieldAddr field_nat)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b x a d c : PlatformState}
  {u : Option (Fin 16)} {ret : Addr} {idle flag : Bool} {first n k j l m : Nat}
  {t : Addr} {i : Fin 16} {mm : Ram} {p : Addr} {D : Addr → Prop} {Q : View → Prop}

theorem retryPollKept_boot (st : Stack t) (hp : BootPT.area p) : RetryPollKept t i p := by
  unfold BootPT.area at hp
  exact retryPollKept_intro st (.inr ⟨hp.1,by omega⟩) fun k hk => by have := k.isLt; omega

theorem retryPollKept_desc (st : Stack t) (hp : Descriptors.Area p) : RetryPollKept t i p := by
  unfold Descriptors.Area at hp
  exact retryPollKept_intro st (.inl hp.2) fun k hk => by have := k.isLt; omega

theorem retryPollKept_driver (st : Stack t) (hp : RunService.DriverWord p) : RetryPollKept t i p := by
  have := hp.range
  exact retryPollKept_intro st (.inl (by omega)) fun k hk => by have := k.isLt; omega

theorem retryPollKept_files (st : Stack t) (hp : Registry.fileBytes p) : RetryPollKept t i p := by
  rcases hp with ⟨v,h⟩ | h
  · unfold Window at h
    have := v.isLt
    exact retryPollKept_intro st (.inl (by omega)) fun k hk => by have := k.isLt; omega
  · exact retryPollKept_intro st (.inl (by omega)) fun k hk => by have := k.isLt; omega

theorem retryPollKept_tables (st : Stack t) (hp : FsRun.TableBytes p) : RetryPollKept t i p := by
  rcases hp with h | ⟨v,h⟩ | ⟨q,h⟩ | ⟨q,h⟩
  · unfold FsRun.Metadata Window at h
    exact retryPollKept_intro st (.inl (by omega)) fun k hk => by have := k.isLt; omega
  · unfold Window at h
    have := v.isLt
    exact retryPollKept_intro st (.inl (by omega)) fun k hk => by have := k.isLt; omega
  · unfold Window at h
    have := q.isLt
    exact retryPollKept_intro st (.inl (by omega)) fun k hk => by have := k.isLt; omega
  · unfold Window at h
    have := q.isLt
    exact retryPollKept_intro st (.inl (by omega)) fun k hk => by have := k.isLt; omega

theorem retryPollKept_root (st : Stack t) (hp : Direct.Window 0x20d010 8 p) : RetryPollKept t i p := by
  unfold Direct.Window at hp
  exact retryPollKept_intro st (.inl (by omega)) fun k hk => by have := k.isLt; omega

theorem retryPollKept_brk (st : Stack t) (v : Fin 16) (hp : UserAlloc.brkArea v p) : RetryPollKept t i p := by
  unfold UserAlloc.brkArea Window at hp
  have := v.isLt
  exact retryPollKept_intro st (.inl (by omega)) fun k hk => by have := k.isLt; omega

theorem retryPollKept_layout (st : Stack t) (hp : SlotModel.DwordCompare.Write.layoutByte p) :
    RetryPollKept t i p := by
  rcases hp with h | h
  · unfold Window at h
    exact retryPollKept_intro st (.inl (by omega)) fun k hk => by have := k.isLt; omega
  · unfold Direct.UserMap.layoutArea Window at h
    exact retryPollKept_intro st (.inl (by omega)) fun k hk => by have := k.isLt; omega

theorem retryPollKept_tables16 (st : Stack t) (hp : (DescriptorTables c6iMetalLayout).contains p) :
    RetryPollKept t i p := by
  change 0x1200000 ≤ p.toNat ∧ p.toNat < 0x1200000 + 0x4069 at hp
  exact retryPollKept_intro st (.inl (by omega)) fun k hk => by have := k.isLt; omega

theorem pollPeer (st : Stack t) (fr : Frame (RetryPollKept t i) a.cpu.external c.cpu.external)
    (v : Fin 16) : Assembly.Slice.PeerFrame v a.cpu.external c.cpu.external := by
  have vl := v.isLt
  refine ⟨fr.mono fun q hq => ?_,fr.mono fun q hq => ?_,fun off word => fr.load ?_⟩
  · rcases hq with h | h
    · exact retryPollKept_boot st h
    · unfold Window at h
      rw [Direct.Schedule.procTF_nat] at h
      exact retryPollKept_intro st (.inl (by omega)) fun k hk => by have := k.isLt; omega
  · change (Transport.proc KernelLinkMap.pinned v).toNat ≤ q.toNat ∧
      q.toNat < (Transport.proc KernelLinkMap.pinned v).toNat + 512 at hq
    rw [SysTransition.proc_nat] at hq
    exact retryPollKept_intro st (.inl (by omega)) fun k hk => by have := k.isLt; omega
  · rcases word with rfl | rfl
    · exact field_kept1 st v (.inr (by decide)) (by decide)
    · exact field_kept1 st v (.inr (by decide)) (by decide)

variable [Kernel.Proofs.NetworkConfig]

theorem Through.result (h : SysTransition.Through w e a d) (res : HighCert.TrapResult D w e d Q c) :
    HighCert.TrapResult D w e a Q c :=
  ⟨res.1,res.2.1,h.kept.trans res.2.2.1,h.data.trans res.2.2.2.1,h.caches.trans res.2.2.2.2.1,
    fun q hq => res.2.2.2.2.2.1 q (h.backing q hq),res.2.2.2.2.2.2⟩

theorem pollParkReturn (h : RunGuardCold.ParkHandler w e sig b u ret idle first n flag k x j a)
    (history : Span e sig (RunGuardCold.ParkTick w e sig b) j a l c) (elapsed : j + m ≤ l)
    (thr : SysTransition.Through w e a d)
    (res : HighCert.TrapResult (fun _ => False) w e d
      (fun y => ∃ z : View, PollExit (roundSlot first n) (retrySp idle) 0x20858a
        (Direct.HighCert.mask w (view a)) z ∧ Direct.HighCert.Shadow w z y) c)
    (prior : UserRun.Prior sig l c)
    (mxcsr : FxState.ValidMXCSR a.cpu.MXCSR → FxState.ValidMXCSR c.cpu.MXCSR)
    (origin : ((ret = 0x2070b2 ∨ (u = none ∧ ret = 0x2071d0)) ∧ SlotModel.KernelState c) ∨
      (u = none ∧ (ret = 0x20749b ∨ ret = 0x2071d0) ∧ SlotModel.FaultDispatch.Context w e c)) :
    RunGuardCold.ParkReturn w e sig b u ret idle flag 30 j a m l c := by
  have hw : valid w := h.facts.boot.1
  have st := retrySp.choice idle
  have stack : Stack (retrySp idle) := retrySp_stack idle
  have full := Through.result thr res
  have returned : SlotModel.FaultDispatch.RetryReturn w e (retrySp idle) a c :=
    SysTransition.retryReturnOfResult st h.facts.back (fun _ hp => hp.1) full
      fun y ⟨z,done,sh⟩ => pollReturning hw st done sh
  obtain ⟨ready,_,_,_,_,backing,y,⟨z,done,sh⟩,_,stable⟩ := full
  have fr := pollActual hw done sh stable
  have state : ∀ v, stateWord c.cpu.external v = stateWord a.cpu.external v := fun v =>
    fr.load (n := 32) (field_kept1 stack v (n := 4) (.inr (by decide)) (by decide))
  have mem := h.facts.common.memory
  refine RunGuardCold.ParkReturn.ofEffects h.facts history elapsed returned prior mxcsr
    (fun v _ => pollPeer stack fr v) (fun v => .inl (state v)) ?_ origin
  refine RunGuardCold.ParkEffects.ofFrame h.facts ready.toReady fr (fun _ => retryPollKept_boot stack)
    (fun _ => retryPollKept_desc stack) (fun _ => retryPollKept_driver stack) (fun _ => retryPollKept_files stack)
    (fun _ => retryPollKept_tables stack) (fun _ => retryPollKept_root stack) ?_ ?_ (fun v _ => retryPollKept_brk stack v)
    (fun v live => RunGuardCold.parkLive (nr := 30) (.inl (state v)) live) ?_ ?_
    (fun p hp => backing p (h.facts.resources.dma p hp))
  · exact ⟨by decide,by decide,fun p lo hi => retryPollKept_intro stack
      (.inl (by simp only [BitVec.reduceToNat] at hi; omega))
      fun k hk => by simp only [BitVec.reduceToNat] at lo hi; have := k.isLt; omega⟩
  · exact fun v => field_kept1 stack v (.inr (by decide)) (by decide)
  · exact ⟨mem.holes.keep (fr.mono fun _ => retryPollKept_boot stack),
      mem.installed.frame (fr.mono fun _ => retryPollKept_tables16 stack),
      fun p hp => backing p (mem.trap p hp),fun p hp => backing p (mem.nmi p hp),
      fun i p hp => backing p (mem.slots i p hp)⟩
  · exact h.facts.resources.io.keep (fr.mono fun _ => retryPollKept_layout stack) fun p _ pr => backing p pr

end Kernel.Proofs.Direct.SlotModel.Borrow.Poll
