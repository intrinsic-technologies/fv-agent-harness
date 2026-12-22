import Harness.Proofs.VmFsBase
import Harness.Proofs.VmLookup
import Harness.Proofs.VmMap
import Harness.Proofs.VmRemove
import Harness.Proofs.VmArch
import Harness.Proofs.VmBrkDone
import Harness.Proofs.VmFirstFit
import Harness.Proofs.VmMunmapFull
import Harness.Proofs.VmHugeFixedMap
import Harness.Proofs.VmHugeSearch
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.Low
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Harness.Proofs.KernelSupport.KernelRamModel
open scoped X86.Runtime.Syntax
open X86.Machine.Bindings.PhysicalAccess
open Harness.Spec.Runtime Kernel.Spec.PinnedKernel Kernel.Spec.Guarantees Kernel.Spec.World
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
open Device Pipes Loop Sched SchedVendor X86Proofs.VM
variable {r : KernelRun} {k l n i : Nat} {p q sp ret root w a : Word} {slot : Fin 16}

namespace VmClock

def needHuge (r : KernelRun) (k : Nat) (s : Fin 16) :=
  baseScan (R r k 2) (R r k 8) → noFit (M r k) s (unmapPages (R r k 2)) 16112

structure MmapData (r : KernelRun) (k : Nat) (root : Word) (s : Fin 16) : Prop where
  fixed : baseFixed (R r k 6) (R r k 8) → fixedOk (R r k 6) (unmapPages (R r k 2)) →
    FixedData r k root s (unmapIndex (R r k 6)) (unmapPages (R r k 2))
  search : baseScan (R r k 2) (R r k 8) → GrowData r k root s 8192 16112
  row : ¬baseFixed (R r k 6) (R r k 8) → needHuge r k s → HugeData s (M r k)
  hugeFixed : mapFixed (R r k 8) → hugeRange s (R r k 6) (R r k 2) →
    HugeFixedData r k root s (hugeIndex (R r k 6)) (hugeCount (R r k 2))
  hugeSearch : ¬mapFixed (R r k 8) → needHuge r k s → hugeCount (R r k 2) ≤ Hybrid.hugePages s →
    HugeGrowData r k root s 0 (Hybrid.hugePages s)

def SearchResult (r : KernelRun) (k l : Nat) (root : Word) (s : Fin 16) (sp ret : Word) :=
  (baseScan (R r k 2) (R r k 8) ∧ ∃ i, FirstMapping r k l root s sp ret i (unmapPages (R r k 2))) ∨
  (needHuge r k s ∧ HugeSearchResult r k l root s sp ret (hugeCount (R r k 2)))

def MmapResult (r : KernelRun) (k l : Nat) (root : Word) (s : Fin 16) (sp ret : Word) : Prop :=
  let n := unmapPages (R r k 2)
  if mmapEarly (R r k 2) (R r k 8) then
    Returned r k l root ret sp invalid (localStack sp)
  else if baseFixed (R r k 6) (R r k 8) then
    if fixedOk (R r k 6) n then Remapped r k l root s sp ret (unmapIndex (R r k 6)) n
    else Returned r k l root ret sp (fixedError (R r k 6)) (localStack sp)
  else if mapFixed (R r k 8) then
    if hugeRange s (R r k 6) (R r k 2) then
      HugeRemapped r k l root s sp ret (hugeIndex (R r k 6)) (hugeCount (R r k 2))
    else Returned r k l root ret sp (hugeFixedError (R r k 6)) (localStack sp)
  else SearchResult r k l root s sp ret

theorem mmapAfterFixedTest (o : Ordinary r) (h : Here r k root 0x201190) (room : Room sp 88)
    (ptr : R r k 4 = sp) (top : Contains (M r k) sp ret) (low : ret.toNat < 2^32)
    (di : R r k 7 = proc slot) (ok : ¬mmapEarly (R r k 2) (R r k 8))
    (skip : ¬baseFixed (R r k 6) (R r k 8)) :
    ∃ m, AnonArgs r k m root (if baseScan (R r k 2) (R r k 8) then 0x20b80c else 0x20b8f0) slot sp ret := by
  obtain ⟨entry,si⟩ := mmapLate o h room ptr top low di ok
  obtain ⟨_,a⟩ := mmapBranch o entry si
  rw [ite_eq_right skip] at a
  exact mmapSearchBranch o a

end VmClock
open VmClock

theorem sys_mmap_search (o : Ordinary r) (h : Here r k root 0x201190)
    (room : Room sp 168) (ptr : R r k 4 = sp) (top : Contains (M r k) sp ret)
    (low : ret.toNat < 2^32) (di : R r k 7 = proc slot)
    (ok : ¬mmapEarly (R r k 2) (R r k 8)) (search : ¬mapFixed (R r k 8))
    (data : baseScan (R r k 2) (R r k 8) → GrowData r k root slot 8192 16112)
    (row : needHuge r k slot → HugeData slot (M r k))
    (huge : needHuge r k slot → hugeCount (R r k 2) ≤ Hybrid.hugePages slot →
      HugeGrowData r k root slot 0 (Hybrid.hugePages slot)) :
    ∃ l, SearchResult r k l root slot sp ret := by
  have nz : R r k 2 ≠ 0 := fun z => ok (.inl z)
  have fallback {m : Nat} (args : AnonArgs r k m root 0x20b8f0 slot sp ret) (need : needHuge r k slot) :
      ∃ l, SearchResult r k l root slot sp ret := by
    obtain ⟨b,cap,endVA,start⟩ := mmapHugeBranch o args (room.weaken (by decide)) (row need)
    rw [ite_eq_right search] at b
    obtain ⟨l,t⟩ := sys_mmap_huge_search o b room low nz cap endVA start (huge need)
    exact ⟨l,.inr ⟨need,t⟩⟩
  obtain ⟨_,a⟩ := mmapAfterFixedTest o h (room.weaken (by decide)) ptr top low di ok (fun e => search e.2)
  by_cases small : baseScan (R r k 2) (R r k 8)
  · rw [ite_eq_left small] at a
    rcases baseFirstFit o a (room.weaken (by decide)) low nz small (data small) with
      ⟨miss,_,args⟩|⟨m,i,run⟩
    · exact fallback args (fun _ => miss)
    · exact ⟨m,.inl ⟨small,i,run⟩⟩
  · rw [ite_eq_right small] at a
    exact fallback a (fun test => False.elim (small test))

theorem sys_mmap (o : Ordinary r) (hw : ReloadReady r) (base : IsRoot root)
    (h : Here r k root 0x201190) (room : Room sp 168) (ptr : R r k 4 = sp)
    (top : Contains (M r k) sp ret) (low : ret.toNat < 2^32) (di : R r k 7 = proc slot)
    (data : ¬mmapEarly (R r k 2) (R r k 8) → MmapData r k root slot) :
    ∃ l, MmapResult r k l root slot sp ret := by
  unfold MmapResult
  dsimp only
  by_cases early : mmapEarly (R r k 2) (R r k 8)
  · simp only [ite_eq_left early]
    exact sys_mmap_early o h (room.weaken (by decide)) ptr top low early
  simp only [ite_eq_right early]
  have d := data early
  by_cases baseFix : baseFixed (R r k 6) (R r k 8)
  · simp only [ite_eq_left baseFix]
    exact sys_mmap_fixed o hw base h (room.weaken (by decide)) ptr top low di early baseFix (d.fixed baseFix)
  simp only [ite_eq_right baseFix]
  by_cases fixed : mapFixed (R r k 8)
  · simp only [ite_eq_left fixed]
    have skip : ¬baseScan (R r k 2) (R r k 8) := fun e => e.2 fixed
    obtain ⟨_,a⟩ := mmapAfterFixedTest o h (room.weaken (by decide)) ptr top low di early baseFix
    rw [ite_eq_right skip] at a
    obtain ⟨b,_,endVA,_⟩ := mmapHugeBranch o a (room.weaken (by decide))
      (d.row baseFix (fun e => False.elim (skip e)))
    rw [ite_eq_left fixed] at b
    exact sys_mmap_huge_fixed o hw base b room low (fun z => early (.inl z))
      (Nat.le_of_not_gt (fun lt => baseFix ⟨lt,fixed⟩)) endVA (d.hugeFixed fixed)
  · simp only [ite_eq_right fixed]
    exact sys_mmap_search o h room ptr top low di early fixed d.search (d.row baseFix) (d.hugeSearch fixed)

end JobChannel.HTTPS.Agent.Low
