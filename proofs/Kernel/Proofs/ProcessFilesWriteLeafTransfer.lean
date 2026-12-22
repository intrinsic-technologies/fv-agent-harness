import Kernel.Proofs.ProcessFilesWriteLeafSequence
import Kernel.Proofs.ProcessFilesWriteLeafMapBody

namespace Kernel.Proofs.Direct.SlotModel.RamfsWrite
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open _root_.Kernel.Proofs.Direct.FsRun _root_.Kernel.Proofs.KernelObjects.Ramfs
open _root_.Kernel.Proofs.Direct.SlotModel.ColdGuardWrite
open _root_.Kernel.Proofs.Direct.SlotModel.StackCopy
open _root_.Kernel.Proofs.Direct.ProcessFiles.WriteLeaf (Change resized)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

variable {x y : View} {s v off len : Addr} {i k n : Nat} {m r : Ram}
  {w : InitialWorld} {C : Prop} {K : Addr → Prop}

inductive Transfer (w : InitialWorld) (x : View) (s : Addr) (i : Nat) (m : Ram) :
    Addr → Ram → Prop
  | skipped {v : Addr} {r : Ram} (reason : (v = 0 ∧ x.regs[1] = 0) ∨ v = noSpace)
      (header : Frame Metadata m r) (pool : PoolFrame x.ram r) : Transfer w x s i m v r
  | ran {a r b : Ram} {k n : Nat} (wr : Writer x s i) (fit : k ≤ x.regs[1].toNat)
      (path : Rounds i x.regs[6] x.regs[1] m 0 r k n)
      (pad : Padded x i a) (seq : Sequence w x s i m 0 a r k b) (header : Frame Metadata r b) :
      Transfer w x s i m (endValue k) (resized b i x.regs[6] k)

theorem Transfer.change (t : Transfer w x s i m v r) : Change m r := by
  cases t with
  | skipped _ fr _ => exact .unchanged fr
  | ran wr fit path pad seq fr =>
    refine .ran wr.hi wr.room fit path ?_
    unfold resized
    rw [modelSize fr wr.hi]
    split
    · exact fr
    · exact fr.storeBoth _ _

theorem Transfer.count (t : Transfer w x s i m v r) (ok : 0 ≤ v.toInt) :
    v.toNat ≤ x.regs[1].toNat ∧ (v = 0 → x.regs[1] = 0) := by
  cases t with
  | skipped reason _ _ =>
    rcases reason with ⟨rfl,empty⟩ | rfl
    · exact ⟨Nat.zero_le _,fun _ => empty⟩
    exact absurd ok (by decide)
  | @ran a r b k n wr fit path pad seq fr =>
    unfold endValue at ok ⊢
    split
    · rename_i zero
      rw [ite_eq_left zero] at ok
      exact absurd ok (by decide)
    rename_i nz
    refine ⟨?_,fun eq => (nz eq).elim⟩
    have := wr.limit
    rw [bump,addr_nat (by omega)]
    exact fit

def Recorded (w : InitialWorld) (x : View) (s : Addr) (i : Nat) (m : Ram)
    (v : Addr) (z : View) : Prop :=
  ColdGuardWrite.Exit w x s i v z ∧ Transfer w x s i m v z.ram

theorem Start.skipped (h : Start w s i m off len x)
    (reason : (v = 0 ∧ len = 0) ∨ v = noSpace)
    (ret : ColdGuardWrite.Returned x s v (ColdGuardWrite.saved s x) y) :
    Recorded w x s i m v y := by
  refine ⟨savedExit h.stack h.state ret,
    .skipped (by rw [h.length]; exact reason) (h.model.trans ?_) ?_⟩
  · rw [ret.ram]
    apply (ColdGuardWrite.saved_frame x h.stack).mono
    have lo := h.stack.lo
    intro p hp
    rcases hp with hp | hp
    · unfold Window at hp ⊢
      omega
    · unfold Window
      omega
  · rw [ret.ram]
    exact stackPool h.stack (ColdGuardWrite.saved_frame x h.stack)

theorem Start.checkExact (h : Start w s i m off len x) (safe : Away w K) :
    Track w C K (firstCost off len) x
      (if len = 0 then Recorded w x s i m 0 else
       if 0x800000 < off.toNat + len.toNat then Recorded w x s i m noSpace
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
    exact (fromStack safe entry).weaken fun _ ret => h.skipped (.inl ⟨rfl,empty⟩) ret
  rw [ite_eq_right empty] at entry ⊢
  by_cases large : 0x800000 < off.toNat + len.toNat
  · rw [ite_eq_left large] at entry ⊢
    exact (fromStack safe entry).weaken fun _ ret => h.skipped (.inr rfl) ret
  rw [ite_eq_right large] at entry ⊢
  exact fromStack safe entry

theorem withinExact (hw : valid w) (safe : Away w K)
    (h : Start w s i m off len x) (limited : Limited x s y)
    (room : off.toNat + len.toNat ≤ 0x800000)
    (path : Rounds i off len m 0 r k n) (fit : k ≤ len.toNat) :
    Track w C K (gapCost m off i + (13+(n+endCost r i off k))) y
      (Recorded w x s i m (endValue k)) := by
  rw [← h.pos,← h.length] at room path
  rw [← h.length] at fit
  rw [← h.pos]
  have wr : Writer x s i := ⟨h.stack,h.hi,h.ordinary,room,h.buf,h.limit⟩
  refine (gapExact hw safe wr h.state h.model h.arg limited).bind ?_
  rintro _ ⟨gap,pad⟩
  refine (startExact safe h.stack h.state h.model h.fetch gap pad).bind ?_
  rintro z ⟨loop,cur,initial⟩
  refine (path.trackExact hw safe wr loop cur).bind ?_
  rintro t ⟨stop,seq⟩
  refine (finishExact safe wr fit stop).weaken fun _ p => ⟨p.1,?_⟩
  rw [p.2]
  exact .ran wr fit path initial seq stop.model

theorem exactWrite (hw : valid w) (safe : Away w K) (C : Prop)
    (s : Addr) (i : Nat) (m : Ram) (off len : Addr) (bound : len.toNat ≤ 4096) :
    ∃ n v, 0 < n ∧ CountOrFull v ∧ ∀ x, Start w s i m off len x →
      Track w C K n x (Recorded w x s i m v) := by
  have pos := firstPositive off len
  by_cases empty : len = 0
  · refine ⟨_,0,pos,.inl (by decide),fun x h => ?_⟩
    have check := h.checkExact (C := C) safe
    rw [ite_eq_left empty] at check
    exact check
  by_cases large : 0x800000 < off.toNat + len.toNat
  · refine ⟨_,noSpace,pos,.inr rfl,fun x h => ?_⟩
    have check := h.checkExact (C := C) safe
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
  refine ⟨firstCost off len + (gapCost m off i + (13+(n+endCost r i off k))),
    endValue k,by omega,count,fun x h => ?_⟩
  have check := h.checkExact (C := C) safe
  rw [ite_eq_right empty,ite_eq_right large] at check
  exact check.bind fun _ lim => withinExact hw safe h lim (Nat.le_of_not_lt large) path fit

end Kernel.Proofs.Direct.SlotModel.RamfsWrite
