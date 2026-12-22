import Kernel.Proofs.RunServiceRamfsWriteGap
import Kernel.Proofs.RunServiceRamfsWriteRounds

namespace Kernel.Proofs.Direct.SlotModel.RamfsWrite
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open _root_.Kernel.Proofs.Direct.FsRun _root_.Kernel.Proofs.KernelObjects.Ramfs
open _root_.Kernel.Proofs.Direct.SlotModel.ColdGuardWrite
open _root_.Kernel.Proofs.Direct.SlotModel.StackCopy
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {x y : View} {s v off len : Addr} {i k n : Nat} {m r : Ram}
  {w : InitialWorld} {C : Prop} {K : Addr → Prop}

structure Start (w : InitialWorld) (s : Addr) (i : Nat) (m : Ram) (off len : Addr) (x : View) : Prop where
  pc : x.pc = 0x203470
  stack : Stack s
  sp : x.regs[4] = s+136
  fetch : memLoad x.ram (s+136) 64 = 0x20283e
  hi : i < 256
  ordinary : i ≠ 2
  arg : x.regs[7].setWidth 32 = BitVec.ofNat 32 i
  pos : x.regs[6] = off
  length : x.regs[1] = len
  buf : x.regs[2] = 0x629980
  limit : x.regs[1].toNat ≤ 4096
  state : ColdGuardWrite.State w x.ram
  model : Frame Metadata m x.ram

def firstCost (off len : Addr) :=
  if len = 0 then 21 else
  if 0x7fffff < off.toNat then 23 else
  if 0x800000 < off.toNat + len.toNat then 28 else 20

theorem firstPositive (off len : Addr) : 0 < firstCost off len := by
  unfold firstCost
  repeat' first | decide | split

theorem savedExit (st : Stack s) (old : ColdGuardWrite.State w x.ram)
    (h : ColdGuardWrite.Returned x s v (ColdGuardWrite.saved s x) y) : ColdGuardWrite.Exit w x s i v y := by
  have fr := ColdGuardWrite.saved_frame x st
  have keep := ColdGuardWrite.saved_keep x s
  have records : Frame Records x.ram (ColdGuardWrite.saved s x) := by
    have := st.lo
    apply fr.mono
    intro p hp
    unfold Records at hp
    unfold Window
    omega
  have eq := h.ram
  rw [← eq] at h fr keep records
  exact ⟨Changed.localOnly fr keep,h,old.frame records keep⟩

theorem Start.check (h : Start w s i m off len x) (safe : Away w K) :
    Track w C K (firstCost off len) x
      (if len = 0 then ColdGuardWrite.Exit w x s i 0 else
       if 0x800000 < off.toNat + len.toNat then ColdGuardWrite.Exit w x s i noSpace
       else Limited x s) := by
  have entry := Local.Kernel.Proofs.Direct.SlotModel.ColdGuardWrite.entry h.stack h.pc h.sp h.fetch
  have eq : entryCost x = firstCost off len := by
    unfold entryCost firstCost
    rw [h.pos,h.length]
  rw [eq] at entry
  unfold ColdGuardWrite.Entry at entry
  rw [h.pos,h.length] at entry
  by_cases empty : len = 0
  · rw [ite_eq_left empty] at entry ⊢
    exact (fromStack safe entry).weaken fun _ ret => savedExit h.stack h.state ret
  rw [ite_eq_right empty] at entry ⊢
  by_cases large : 0x800000 < off.toNat + len.toNat
  · rw [ite_eq_left large] at entry ⊢
    exact (fromStack safe entry).weaken fun _ ret => savedExit h.stack h.state ret
  rw [ite_eq_right large] at entry ⊢
  exact fromStack safe entry

theorem writeWithin (hw : valid w) (safe : Away w K)
    (h : Start w s i m off len x) (limited : Limited x s y)
    (room : off.toNat + len.toNat ≤ 0x800000)
    (path : Rounds i off len m 0 r k n) (fit : k ≤ len.toNat) :
    Track w C K (gapCost m off i + (13+(n+endCost r i off k))) y
      (ColdGuardWrite.Exit w x s i (endValue k)) := by
  rw [← h.pos,← h.length] at room path
  rw [← h.length] at fit
  rw [← h.pos]
  have a : Writer x s i := ⟨h.stack,h.hi,h.ordinary,room,h.buf,h.limit⟩
  refine (gapTrack hw safe a h.state h.model h.arg limited).bind fun v gap => ?_
  refine (startRounds safe h.stack h.state h.model h.fetch gap).bind ?_
  rintro z ⟨loop,cur⟩
  exact (path.track hw safe a loop cur).bind fun _ stop => finish safe a fit stop

theorem innerWrite (hw : valid w) (safe : Away w K) (C : Prop)
    (s : Addr) (i : Nat) (m : Ram) (off len : Addr) :
    ∃ n v, 0 < n ∧ ∀ x, Start w s i m off len x →
      Track w C K n x (ColdGuardWrite.Exit w x s i v) := by
  have pos := firstPositive off len
  by_cases empty : len = 0
  · refine ⟨_,0,pos,fun x h => ?_⟩
    have check := h.check (C := C) safe
    rw [ite_eq_left empty] at check
    exact check
  by_cases large : 0x800000 < off.toNat + len.toNat
  · refine ⟨_,noSpace,pos,fun x h => ?_⟩
    have check := h.check (C := C) safe
    rw [ite_eq_right empty,ite_eq_left large] at check
    exact check
  obtain ⟨r,k,n,fit,path⟩ := rounds i off len m 0 (Nat.zero_le _)
  refine ⟨firstCost off len + (gapCost m off i + (13+(n+endCost r i off k))),
    endValue k,by omega,fun x h => ?_⟩
  have check := h.check (C := C) safe
  rw [ite_eq_right empty,ite_eq_right large] at check
  exact check.bind fun _ limited => writeWithin hw safe h limited (Nat.le_of_not_lt large) path fit

end Kernel.Proofs.Direct.SlotModel.RamfsWrite
