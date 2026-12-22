import Kernel.Proofs.ProcessOutsideVisits
import Kernel.Proofs.FamilyForkTameEndpoint
import Kernel.Proofs.FamilyForkTameFinish

namespace Kernel.Proofs.Direct.ProcessOutside.Fork
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Proofs.KernelObjects.Ramfs Kernel.Proofs.KernelObjects.Proc
open ProcessFiles
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

def Bytes (q : Addr) : Prop :=
  ∃ i < 256, (inodeAddr i).toNat ≤ q.toNat ∧ q.toNat < (inodeAddr i).toNat + 8296 ∧
    (q.toNat < (inodeAddr i).toNat + 32 ∨ (inodeAddr i).toNat + 40 ≤ q.toNat)

theorem Bytes.bounds {q : Addr} (h : Bytes q) : 0x222ae0 ≤ q.toNat ∧ q.toNat < 0x4292e0 := by
  obtain ⟨i,hi,lo,top,_⟩ := h
  have := inodeAddr_bounds hi
  omega

theorem Bytes.meta {q : Addr} (h : Bytes q) : FsRun.Metadata q := by
  have := h.bounds
  exact .inr (by omega)

theorem bytesInside {i : Nat} (hi : i < 256) (off len : Nat)
    (ok : off + len ≤ 32 ∨ 40 ≤ off ∧ off + len ≤ 8296) :
    Inside Bytes (inodeAddr i + BitVec.ofNat 64 off) len := by
  have := inodeAddr_bounds hi
  unfold Inside
  rw [fieldAddr_toNat hi (by omega)]
  exact ⟨by omega,by omega,fun q lo top => ⟨i,hi,by omega,by omega,by omega⟩⟩

theorem update {a b : Ram} (fr : Frame Bytes a b) : Update a b := by
  have parent {i : Nat} (hi : i < 256) : inoParent b i = inoParent a i :=
    fr.load (n := 32) (bytesInside hi 24 _ (by decide))
  refine ⟨fun i hi c bits ok => (fr.load (n := bits) (bytesInside (by omega : i < 256) c _ ok)).symm,?_⟩
  intro start
  refine ⟨(parent (by decide : 3 < 256)).trans start.workParent,
    (fr.load (n := 40) (bytesInside (by decide : 3 < 256) 40 _ (by decide))).trans start.workName,?_⟩
  intro i lo hi used linked
  have same : inoId b i = inoId a i := by
    simpa only [inoId,BitVec.ofNat_eq_ofNat,BitVec.add_zero] using
      fr.load (n := 64) (bytesInside hi 0 _ (by decide))
  have links : inoNlink b i = inoNlink a i :=
    fr.load (n := 32) (bytesInside hi 28 _ (by decide))
  rw [parent hi]
  exact start.linked i lo hi (fun eq => used (same.trans eq)) (links.symm.trans linked)

def Protected (p : Addr) : Prop := SlotModel.ForkTame.ForkSet p ∨ Bytes p

def Tracked (p : Addr) : Prop :=
  Protected p ∨ Window 0x62a9c6 6 p ∨ Window 0x62a9d8 4 p

theorem trackedOld {p : Addr} (h : SlotModel.HighCert.ForkKT p) : Tracked p :=
  h.imp_left Or.inl

open Direct.LoaderBoundary (Avoids)

private theorem protect {a : Addr} {n : Nat} {v : BitVec n}
    (old : Avoids SlotModel.ForkTame.ForkSet (Write.store a v).journal)
    (bound : a.toNat + n/8 ≤ 2^64)
    (apart : a.toNat + n/8 ≤ 0x222ae0 ∨ 0x4292e0 ≤ a.toNat) :
    Avoids Protected (Write.store a v).journal := by
  refine ⟨old.1,?_⟩
  rintro p b mem (orig|hit)
  · exact old.2 p b mem orig
  obtain ⟨j,hj,rfl,_⟩ := (BusMemory.entry_iff a p v b).mp mem
  have h := hit.bounds
  rw [addr_sum _ _ (by omega)] at h
  omega

theorem above {a : Addr} {k : Nat} {v : BitVec k}
    (lo : 0x1220000 ≤ a.toNat) (hi : a.toNat + k/8 ≤ 0x1240000) :
    Avoids Protected (Write.store a v).journal :=
  protect (SlotModel.ForkTame.above lo hi) (by omega) (by omega)

theorem highKept {a : Addr} {n : Nat} {w : BitVec n}
    (lo : 0x1c10000 ≤ a.toNat) (hi : a.toNat + n/8 ≤ 0x2090000) :
    Avoids Protected (Write.store a w).journal :=
  protect (SlotModel.UserImage.highKept lo hi) (by omega) (by omega)

theorem counterKept (d : Fin 16) (v : Addr) :
    Avoids Protected (Write.store (Direct.UserImage.counter d) v).journal := by
  have := Direct.UserImage.counter_nat d
  exact protect (SlotModel.UserImage.counterKept d v) (by omega) (by omega)

theorem raxTame (i : Fin 16) (v : Addr) :
    Avoids Protected (Write.store (SlotModel.SysTransition.raxCell i) v).journal := by
  have := SlotModel.SysTransition.rax_nat i
  exact protect (SlotModel.SysTransition.raxTame i v) (by omega) (by omega)

theorem slotNotKT {d : Fin 16} {p : Addr} (h : (c6iMetalLayout.slotRange d).contains p) :
    ¬ Tracked p := by
  have old := SlotModel.UserImage.slotNotKT h
  rintro ((orig|hit)|rest)
  · exact old (.inl orig)
  · have := hit.bounds
    have lo := (c6iMetalLayout_slotBounds d).1
    unfold PhysRange.contains at h
    omega
  exact old (.inr rest)

private theorem low {a : Addr} {n : Nat}
    (old : Inside (fun p => ¬ SlotModel.HighCert.ForkKT p) a n)
    (lt : a.toNat + n ≤ 0x222ae0) : Inside (fun p => ¬ Tracked p) a n := by
  refine ⟨old.1,old.2.1,?_⟩
  rintro p l u ((orig|hit)|rest)
  · exact old.2.2 p l u (.inl orig)
  · have := hit.bounds
    omega
  exact old.2.2 p l u (.inr rest)

theorem lowTame (i : Fin 16) :
    Inside (fun p => ¬ Tracked p) (Direct.ProcessRun.entryAddr i) 688 :=
  low (SlotModel.ProcessRun.lowTame i) (by rw [SlotModel.ProcessRun.entry_nat]; omega)

theorem tfTame (i : Fin 16) :
    Inside (fun p => ¬ Tracked p) (Direct.Schedule.procTF i) 176 :=
  low (SlotModel.ProcessRun.tfTame i) (by rw [Direct.Schedule.procTF_nat]; omega)

theorem fieldTame (i : Fin 16) (off len : Nat)
    (h : off + len ≤ 688 ∨ (716 ≤ off ∧ off + len ≤ 776)) :
    Inside (fun p => ¬ Tracked p) (Direct.ProcessRun.fieldAddr i off) len :=
  low (SlotModel.ProcessRun.fieldTame i off len h) (by rw [Direct.ProcessRun.field_nat i (by omega)]; omega)

theorem inodeTame (v : BitVec 32) (small : v.toNat < 256) :
    Inside (fun p => ¬ Tracked p) (inodeRefs v) 4 := by
  have old := SlotModel.ProcessRun.inodeTame v small
  refine ⟨old.1,old.2.1,?_⟩
  rintro p l u ((orig|⟨i,hi,lo,top,apart⟩)|rest)
  · exact old.2.2 p l u (.inl orig)
  · rw [inodeRefs_toNat small] at l u
    rw [inodeAddr_toNat hi] at lo top apart
    by_cases eq : i = v.toNat <;> omega
  exact old.2.2 p l u (.inr rest)

end Kernel.Proofs.Direct.ProcessOutside.Fork
