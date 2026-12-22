import Kernel.Proofs.ScheduleRunRoundPlan

namespace Kernel.Proofs.Direct.SlotModel.Schedule
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.Schedule
open Kernel.Proofs.Direct.SlotModel.SysTransition (slotNum)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 330000

variable {x y z : View} {first n k : Nat} {i : Fin 16} {ret : Addr}
    {m t : Ram} {idle : Bool}

def scanFirst (m : Ram) : Nat := (scanBase m).toNat

theorem scanFirst.slot (cur : current m = (slotNum i).setWidth 32) : scanFirst m = i.val+1 := by
  unfold current at cur
  rw [scanFirst,scanBase,cur]
  exact (by decide +kernel : ∀ u : Fin 16,
    (((slotNum u).setWidth 32 + 1).setWidth 64).toNat = u.val+1) i

theorem scanFirst.none (cur : current m = 0xffffffff) : scanFirst m = 0 := by
  unfold current at cur
  rw [scanFirst,scanBase,cur]
  rfl

theorem scan_current : Inside OutsideScan 0x20d1f0 4 := by
  refine ⟨currentSlot.1,currentSlot.2.1,fun p lo hi => ⟨(currentSlot.2.2 p lo hi).input,?_⟩⟩
  simp only [BitVec.reduceToNat] at lo hi
  unfold Window
  omega

theorem scan_outer : Inside OutsideScan 0x123ff48 8 := by
  have area : Inside Inputs 0x123ff48 8 := by direct_bounds
  refine ⟨area.1,area.2.1,fun p lo hi => ⟨area.2.2 p lo hi,?_⟩⟩
  simp only [BitVec.reduceToNat] at lo hi
  unfold Window
  omega

theorem stateWord.outside (fr : Frame OutsideScan m t) (v : Fin 16) :
    stateWord t v = stateWord m v :=
  fr.load (n := 32) ((ParkedBytes.state v).mono fun _ hp => OutsideScan.held (HeldBytes.ofParked hp))

theorem roundCost.outside (fr : Frame OutsideScan m t) (first left n : Nat) :
    roundCost first t left n = roundCost first m left n := by
  induction left generalizing n with
  | zero => rfl
  | succ left ih =>
    rw [roundCost,roundCost,stateWord.outside fr,ih]

def scanTop (idle : Bool) : Addr := if idle then 0x123feb0 else 0x123fed0
def scanBP (idle : Bool) : Addr := if idle then 0x123fef0 else 0x123ff10
def scanRet (idle : Bool) : Addr := if idle then 0x201f15 else 0x201f43

structure ScanWords (idle : Bool) (first : Nat) (ret : Addr) (m : Ram) : Prop where
  outer : memLoad m 0x123ff48 64 = ret
  seed : memLoad m (scanTop idle + 16) 64 = bump first
  tf : memLoad m (scanTop idle + 24) 64 = stackTF
  back : memLoad m (scanTop idle + 72) 64 = scanRet idle
  head : idle = true → memLoad m 0x123ff08 64 = stackTF ∧ memLoad m 0x123ff18 64 = 0x201f50

theorem ScanWords.frame (s : ScanWords idle first ret m) (fr : Frame Inputs m t) :
    ScanWords idle first ret t := by
  refine ⟨(fr.load (n := 64) (by direct_bounds)).trans s.outer,
    (fr.load (n := 64) ?_).trans s.seed,(fr.load (n := 64) ?_).trans s.tf,
    (fr.load (n := 64) ?_).trans s.back,?_⟩
  · cases idle <;> simp [scanTop] <;> direct_bounds
  · cases idle <;> simp [scanTop] <;> direct_bounds
  · cases idle <;> simp [scanTop] <;> direct_bounds
  intro eq
  exact ⟨(fr.load (n := 64) (by direct_bounds)).trans (s.head eq).1,
    (fr.load (n := 64) (by direct_bounds)).trans (s.head eq).2⟩

structure RoundEntry (ret : Addr) (x : View) : Prop where
  pc : x.pc = 0x201f30
  sp : x.regs[4] = 0x123ff48
  tf : x.regs[7] = stackTF
  outer : memLoad x.ram 0x123ff48 64 = ret

theorem RoundEntry.syscall (h : SysTransition.AtSchedule x) : RoundEntry 0x2070b2 x :=
  ⟨h.pc,h.sp,h.tf,h.ret⟩

structure InScan (idle : Bool) (first n : Nat) (ret : Addr) (x : View) : Prop where
  cursor : RoundCursor first n x
  sp : x.regs[4] = scanTop idle
  bp : x.regs[5] = scanBP idle
  stack : ScanWords idle first ret x.ram

theorem enter_round (h : RoundEntry ret x) :
    Cert 20 x (fun z => InScan false (scanFirst x.ram) 0 ret z ∧ Frame OutsideScan x.ram z.ram) := by
  apply Cert.bind (m := 12) (call_pick h.pc h.sp h.tf)
  intro y call
  have fr : Frame OutsideScan x.ram y.ram := by
    rw [call.ram]
    exact (pickStack_frame x).mono fun _ hp => by
      have out := hp.2
      unfold Window at *
      omega
  have seed : scanBase y.ram = bump (scanFirst x.ram) := by
    have eq : scanBase y.ram = scanBase x.ram := by
      unfold scanBase
      rw [fr.load (n := 32) scan_current]
    simpa only [scanFirst,bump,BitVec.ofNat_toNat,BitVec.setWidth_eq] using eq
  apply (scan_start call.pc call.sp).weaken
  intro z r
  have after : Frame OutsideScan x.ram z.ram := by
    rw [r.ram]
    exact fr.trans ((scanStack_frame y).mono fun _ hp => by
      have out := hp.2
      unfold Window at *
      omega)
  refine ⟨⟨⟨r.pc,r.base.trans seed,r.count⟩,r.sp,r.bp,
    ⟨(after.load (n := 64) scan_outer).trans h.outer,?_,?_,?_,?_⟩⟩,after⟩
  · change memLoad z.ram 0x123fee0 64 = _
    rw [r.ram,scanStack,word64_at,seed]
  · change memLoad z.ram 0x123fee8 64 = _
    rw [r.ram,scanStack_tf]
    exact call.tf
  · change memLoad z.ram 0x123ff18 64 = 0x201f43
    rw [r.ram,scanStack_ret,call.ram]
    exact word64_at _ _ _
  intro bad
  contradiction

end Kernel.Proofs.Direct.SlotModel.Schedule

namespace Kernel.Proofs.Registry.PC.Journal
set_option maxRecDepth 8192
set_option maxHeartbeats 360000
registry_journal SlotModel.Schedule.enter_round
end Kernel.Proofs.Registry.PC.Journal
