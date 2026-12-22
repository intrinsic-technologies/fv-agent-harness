import Kernel.Proofs.HighCertRanges
import Kernel.Proofs.HighCertKernelPlan

namespace Kernel.Proofs.Direct.HighCert
open X86 X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.PageTable
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {u : Fin 16} {j i n : Nat} {k : Fin 512} {s p : Addr}
variable {D : Addr → Prop} {J J' : Addr → UInt8 → Prop} {x y : View} {Q : View → Prop}

theorem safeHuge (hw : valid w) (u : Fin 16)
    (fit : SlotMap.offset2M j k + hugePageSize ≤ hugeBytes u) :
    SafeRange w (SlotMap.base2M u j k) hugePageSize := by
  obtain ⟨_,⟨_,lo,hi⟩,_⟩ := SlotMap.base2M_geometry u fit
  exact safeSlot hw (Nat.le_trans (Nat.le_add_right _ _) lo) hi

theorem SafeRange.sub (h : SafeRange w p n) (i len : Nat) (fit : i + len ≤ n) :
    SafeRange w (p+bump i) len := by
  intro t ht
  rw [BitVec.add_assoc,bump_add]
  exact h _ (by omega)

theorem FillJournal.sub {len : Nat} {q : Addr} {v b : UInt8}
    (fit : i + len ≤ n) (h : FillJournal (p+bump i) len v q b) :
    FillJournal p n v q b := by
  obtain ⟨t,ht,rfl,rfl⟩ := h
  exact ⟨i+t,by omega,by rw [BitVec.add_assoc,bump_add],rfl⟩

theorem Origin.logMono {pc : Addr} {op : Form} (site : Origin D J x pc op)
    (f : ∀ p v, J p v → J' p v) : Origin D J' x pc op := by
  have change : Recorded J x op → Recorded J' x op :=
    fun log sample p v mem out => f _ _ (log sample p v mem out)
  cases site with
  | direct s => exact .direct s
  | memory s log => exact .memory s (change log)
  | dma s log => exact .dma s (change log)

namespace PublicTrack
open HighCopy

theorem logMono (proof : PublicTrack w D J n x Q) (f : ∀ p v, J p v → J' p v) :
    PublicTrack w D J' n x Q := by
  induction proof with
  | done h => exact .done h
  | step site pub ip g _ ih => exact .step (site.logMono f) pub ip g ih

theorem huge_step (hw : valid w) (stack : Inside Workspace s 16)
    (back : UserRun.SlotBacked x.ram u)
    (fit : SlotMap.offset2M j k + hugePageSize ≤ hugeBytes u) (hi : i < 512)
    (h : HugeLoop s (SlotMap.base2M u j k) x i y) :
    PublicTrack w D (FillJournal (SlotMap.base2M u j k) hugePageSize 0) 2066 y
      (HugeLoop s (SlotMap.base2M u j k) x (i+1)) := by
  have high : BusMemory.High (kva (SlotMap.base2M u j k)) (SlotMap.base2M u j k) hugePageSize := by
    obtain ⟨_,⟨_,lo,stop⟩,_⟩ := SlotMap.base2M_geometry u fit
    exact slot u (Nat.le_trans (Nat.le_add_right _ _) lo) stop
  refine (PublicTrack.ofDirect (huge_args hi h)).bind (k := 2064) fun z a => ?_
  have sp := (a.regs 4 (by decide) (by decide)).trans h.sp
  have now : UserRun.SlotBacked z.ram u := by
    rw [a.ram]
    exact fun q hq => h.keep _ (back q hq)
  have chunk : 4096*i + 4096 ≤ hugePageSize := by unfold hugePageSize; omega
  have zero := zero_called (D := D) (huge_call a.pc sp stack now fit hi a.arg) sp
    ((safeHuge hw u fit).sub _ _ chunk)
  exact (zero.logMono (fun _ _ => FillJournal.sub chunk)).bind (k := 3)
    fun _ post => PublicTrack.ofDirect (huge_tail high stack hi h a post)

theorem zero_huge (hw : valid w) (ip : x.pc = 0x207a20) (sp : x.regs[4] = s+16)
    (stack : Inside Workspace s 16) (back : UserRun.SlotBacked x.ram u)
    (fit : SlotMap.offset2M j k + hugePageSize ≤ hugeBytes u)
    (base : x.regs[12] = SlotMap.base2M u j k) (count : x.regs[13] = 0xfffffffffffff000) :
    PublicTrack w D (FillJournal (SlotMap.base2M u j k) hugePageSize 0) (2066*512) x
      (HugePost s u (SlotMap.base2M u j k) x) := by
  have init : HugeLoop s (SlotMap.base2M u j k) x 0 x :=
    ⟨ip,base,sp,count,KeepsRegs.refl _ _,fun _ hi => by omega,Frame.refl _,fun _ => id⟩
  refine (PublicTrack.iterate (HugeLoop s (SlotMap.base2M u j k) x)
    (fun hi => huge_step hw stack back fit hi) 512 rfl init).weaken fun y h => ?_
  exact ⟨h.pc,h.base,h.sp,h.count,h.regs,h.cleared,h.frame,fun p hp => h.keep _ (back p hp),h.keep⟩
end PublicTrack

end Kernel.Proofs.Direct.HighCert

namespace Kernel.Proofs.Direct.SlotModel.HighCert
open X86 X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.PageTable Kernel.Spec.Guarantees.Definitions
open Direct.HighCert (safeHuge FillJournal Protects)
open Direct.HighCopy (HugePost offCall kva)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

slot_rule HighCert.Origin.logMono
slot_rule HighCert.PublicTrack.logMono
slot_rule HighCert.PublicTrack.huge_step
slot_rule HighCert.PublicTrack.zero_huge

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b c : PlatformState}
variable {s p : Addr} {u : Fin 16} {i j : Nat} {k : Fin 512}

end Kernel.Proofs.Direct.SlotModel.HighCert
