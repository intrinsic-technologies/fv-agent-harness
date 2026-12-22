import Kernel.Proofs.ProcessFilesWriteLeafEnd
import Kernel.Proofs.ProcessFilesWriteLeafStop

namespace Kernel.Proofs.Direct.SlotModel.RamfsWrite
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open _root_.Kernel.Proofs.Direct.FsRun _root_.Kernel.Proofs.KernelObjects.Ramfs
open _root_.Kernel.Proofs.Direct.SlotModel.ColdGuardWrite
open _root_.Kernel.Proofs.Direct.SlotModel.StackCopy
open _root_.Kernel.Proofs.Direct.ProcessFiles.WriteLeaf (Change Limit)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

variable {x y : View} {s v off len : Addr} {i k n : Nat} {m r : Ram}
  {w : InitialWorld} {C : Prop} {K : Addr → Prop}

def Mapped (w : InitialWorld) (x : View) (s : Addr) (i : Nat) (m : Ram)
    (v : Addr) (z : View) : Prop :=
  ColdGuardWrite.Exit w x s i v z ∧ Change m z.ram

theorem Start.savedMap (h : Start w s i m off len x)
    (ret : ColdGuardWrite.Returned x s v (ColdGuardWrite.saved s x) y) :
    Mapped w x s i m v y := by
  refine ⟨savedExit h.stack h.state ret,.unchanged (h.model.trans ?_)⟩
  rw [ret.ram]
  apply (ColdGuardWrite.saved_frame x h.stack).mono
  have lo := h.stack.lo
  intro p hp
  rcases hp with hp | hp
  · unfold Window at hp ⊢
    omega
  · unfold Window
    omega

theorem Start.checkMap (h : Start w s i m off len x) (safe : Away w K) :
    Track w C K (firstCost off len) x
      (if len = 0 then Mapped w x s i m 0 else
       if 0x800000 < off.toNat + len.toNat then Mapped w x s i m noSpace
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
    exact (fromStack safe entry).weaken fun _ ret => h.savedMap ret
  rw [ite_eq_right empty] at entry ⊢
  by_cases large : 0x800000 < off.toNat + len.toNat
  · rw [ite_eq_left large] at entry ⊢
    exact (fromStack safe entry).weaken fun _ ret => h.savedMap ret
  rw [ite_eq_right large] at entry ⊢
  exact fromStack safe entry

theorem mappedWithin (hw : valid w) (safe : Away w K)
    (h : Start w s i m off len x) (limited : Limited x s y)
    (room : off.toNat + len.toNat ≤ 0x800000)
    (path : Rounds i off len m 0 r k n) (fit : k ≤ len.toNat) :
    Track w C K (gapCost m off i + (13+(n+endCost r i off k))) y
      (Mapped w x s i m (endValue k)) := by
  rw [← h.pos,← h.length] at room path
  rw [← h.length] at fit
  rw [← h.pos]
  have a : Writer x s i := ⟨h.stack,h.hi,h.ordinary,room,h.buf,h.limit⟩
  refine (gapTrack hw safe a h.state h.model h.arg limited).bind fun _ gap => ?_
  refine (startRounds safe h.stack h.state h.model h.fetch gap).bind ?_
  rintro z ⟨loop,cur⟩
  refine (path.track hw safe a loop cur).bind fun _ stop => ?_
  exact (finishMap safe a fit stop).weaken fun _ p => ⟨p.1,.ran h.hi room fit path p.2⟩

theorem mappedWrite (hw : valid w) (safe : Away w K) (C : Prop)
    (s : Addr) (i : Nat) (m : Ram) (off len : Addr) (bound : len.toNat ≤ 4096) :
    ∃ n v, 0 < n ∧ CountOrFull v ∧ Limit off v ∧ ∀ x, Start w s i m off len x →
      Track w C K n x (Mapped w x s i m v) := by
  have pos := firstPositive off len
  by_cases empty : len = 0
  · refine ⟨_,0,pos,.inl (by decide),.inr (.inl rfl),fun x h => ?_⟩
    have check := h.checkMap (C := C) safe
    rw [ite_eq_left empty] at check
    exact check
  by_cases large : 0x800000 < off.toNat + len.toNat
  · refine ⟨_,noSpace,pos,.inr rfl,.inl rfl,fun x h => ?_⟩
    have check := h.checkMap (C := C) safe
    rw [ite_eq_right empty,ite_eq_left large] at check
    exact check
  obtain ⟨r,k,n,fit,path⟩ := rounds i off len m 0 (Nat.zero_le _)
  have count : CountOrFull (endValue k) := by
    unfold endValue
    split
    · exact .inr rfl
    left
    rw [bump,addr_nat (by omega)]
    omega
  have lim : Limit off (endValue k) := by
    unfold endValue
    split
    · exact .inl rfl
    right
    right
    rw [bump,addr_nat (by omega)]
    omega
  refine ⟨firstCost off len + (gapCost m off i + (13+(n+endCost r i off k))),
    endValue k,by omega,count,lim,fun x h => ?_⟩
  have check := h.checkMap (C := C) safe
  rw [ite_eq_right empty,ite_eq_right large] at check
  exact check.bind fun _ lim => mappedWithin hw safe h lim (Nat.le_of_not_lt large) path fit

end Kernel.Proofs.Direct.SlotModel.RamfsWrite
