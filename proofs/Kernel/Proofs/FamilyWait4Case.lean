import Kernel.Proofs.FamilyWait4Effects

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.FamilyWait4 (Stack Below FreeWin)
open Kernel.Proofs.Direct.SlotModel.Schedule (roundSlot retrySp stateWord)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b x a c : PlatformState}
  {u : Option (Fin 16)} {ret : Addr} {idle flag : Bool} {first n k j l m : Nat}

theorem maskRet (hw : valid w) (st : retrySp idle = 0x123fec8 ∨ retrySp idle = 0x123fea8)
    (top : memLoad (view a).ram (retrySp idle) 64 = 0x20858a) :
    memLoad (Direct.HighCert.mask w (view a)).ram (retrySp idle) 64 = 0x20858a := by
  have sh := Direct.HighCert.Shadow.masked w (view a)
  have g : Inside (fun p => ¬ w.inPayload 3 p) (retrySp idle) (64/8) := by
    refine ⟨?_,?_,fun p _ hi key => ?_⟩
    · rcases st with e1 | e1 <;> rw [e1] <;> decide
    · rcases st with e1 | e1 <;> rw [e1] <;> decide
    · rw [payload_iff hw] at key
      rcases st with e1 | e1 <;> rw [e1] at hi <;> simp only [BitVec.reduceToNat] at hi <;> omega
  have fr : Frame (fun p => ¬ w.inPayload 3 p) (view a).ram (Direct.HighCert.mask w (view a)).ram :=
    fun p hp => (sh.mem p hp).symm
  exact (fr.load g).trans top

theorem restore_cur : Inside RestoreWords 0x20d1f0 4 :=
  ⟨by decide,by decide,fun p lo hi => ⟨.inr (.inr (.inl ⟨by simp only [BitVec.reduceToNat] at lo; omega,
    by simp only [BitVec.reduceToNat] at hi; omega⟩)),by simp only [BitVec.reduceToNat] at hi; omega,
    fun k hk hw => by
      unfold FreeWin at hw
      rw [Direct.FamilyWait4.slot_toNat hk] at hw
      simp only [BitVec.reduceToNat] at hi
      omega⟩⟩

theorem restore_word (u : Option (Fin 16)) : Inside RestoreWords (rootAddr u) 8 := by
  cases u with
  | none =>
    exact ⟨by decide,by decide,fun p lo hi => ⟨.inr (.inr (.inl ⟨by
      simp only [rootAddr,BitVec.reduceToNat] at lo; omega,
      by simp only [rootAddr,BitVec.reduceToNat] at hi; omega⟩)),
      by simp only [rootAddr,BitVec.reduceToNat] at hi; omega,fun k hk hw => by
        unfold FreeWin at hw
        rw [Direct.FamilyWait4.slot_toNat hk] at hw
        simp only [rootAddr,BitVec.reduceToNat] at hi
        omega⟩⟩
  | some v =>
    have e := Direct.ProcessRun.field_nat v (off := 728) (by decide)
    have := v.isLt
    exact ⟨by simp only [rootAddr]; rw [e]; omega,by simp only [rootAddr]; rw [e]; omega,
      fun p lo hi => by
        simp only [rootAddr] at lo hi
        rw [e] at lo hi
        exact ⟨.inl (.inl ⟨by omega,by omega⟩),by omega,fun k hk hw => by
          unfold FreeWin at hw
          rw [Direct.FamilyWait4.slot_toNat hk] at hw
          omega⟩⟩

theorem kept_tables16 (stack : Stack (retrySp idle)) {mm : Ram} {p : Addr}
    (hp : (DescriptorTables c6iMetalLayout).contains p) : Kept0 (retrySp idle) mm p := by
  change 0x1200000 ≤ p.toNat ∧ p.toNat < 0x1200000 + 0x4069 at hp
  exact kept0_intro stack (.inl (by omega)) fun k hk => by have := k.isLt; omega

variable [Kernel.Proofs.NetworkConfig]

theorem waitParkReturn (h : RunGuardCold.ParkHandler w e sig b u ret idle first n flag k x j a)
    (history : Span e sig (RunGuardCold.ParkTick w e sig b) j a l c) (elapsed : j + m ≤ l)
    (res : HighCert.TrapResult (fun _ => False) w e a
      (fun y => ∃ z : View, WaitDone (retrySp idle) (Direct.HighCert.mask w (view a))
        (roundSlot first n) z ∧ Direct.HighCert.Shadow w z y) c)
    (prior : UserRun.Prior sig l c)
    (mxcsr : FxState.ValidMXCSR a.cpu.MXCSR → FxState.ValidMXCSR c.cpu.MXCSR)
    (origin : ((ret = 0x2070b2 ∨ (u = none ∧ ret = 0x2071d0)) ∧ SlotModel.KernelState c) ∨
      (u = none ∧ (ret = 0x20749b ∨ ret = 0x2071d0) ∧ SlotModel.FaultDispatch.Context w e c)) :
    RunGuardCold.ParkReturn w e sig b u ret idle flag 24 j a m l c := by
  have hw : valid w := h.facts.boot.1
  have st := retrySp.choice idle
  have stack : Stack (retrySp idle) := .inr st
  have retw := maskRet (a := a) hw st h.atHandler.ret
  have returned : SlotModel.FaultDispatch.RetryReturn w e (retrySp idle) a c :=
    retryReturnOfResult st h.facts.back (fun _ hp => hp.1) res fun y ⟨z,done,sh⟩ =>
      waitReturning hw st retw restore_cur restore_word done sh
  obtain ⟨ready,_,_,_,_,backing,y,⟨z,done,sh⟩,rel,stable⟩ := res
  have fr := waitActual hw stack done sh stable
  have state := waitState hw stack done sh rel
  have mem := h.facts.common.memory
  refine RunGuardCold.ParkReturn.ofEffects h.facts history elapsed returned prior mxcsr
    (fun v live => waitPeer stack fr live) (fun v => (state v).imp id fun s => ⟨rfl,s⟩) ?_ origin
  refine RunGuardCold.ParkEffects.ofFrame h.facts ready.toReady fr (fun _ => kept_boot stack)
    (fun _ => kept_desc stack) (fun _ => kept_driver stack) (fun _ => kept_files stack)
    (fun _ => kept_tables stack) (fun _ => kept_root stack) ?_ ?_ (fun v _ => kept_brk stack v)
    (waitPrior state) ?_ ?_ (fun p hp => backing p (h.facts.resources.dma p hp))
  · exact ⟨by decide,by decide,fun p lo hi => kept0_intro stack
      (.inl (by simp only [BitVec.reduceToNat] at hi; omega))
      fun k hk => by simp only [BitVec.reduceToNat] at lo hi; have := k.isLt; omega⟩
  · exact fun v => field_kept stack v (.inl (by decide)) (by decide)
  · exact ⟨mem.holes.keep (fr.mono fun _ => kept_boot stack),
      mem.installed.frame (fr.mono fun _ => kept_tables16 stack),
      fun p hp => backing p (mem.trap p hp),fun p hp => backing p (mem.nmi p hp),
      fun i p hp => backing p (mem.slots i p hp)⟩
  · exact h.facts.resources.io.keep (fr.mono fun _ => kept_layout stack) fun p _ pr => backing p pr

end Kernel.Proofs.Direct.SlotModel.SysTransition
