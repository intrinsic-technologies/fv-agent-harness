import Harness.Proofs.ProcessCoreReply
import Harness.Proofs.ProcessCoreWindow
import Harness.Proofs.ProcessCoreContact

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ProcessCore
open X86.Machine Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView
open Kernel.Spec.Platform Kernel.Spec.PageTable Harness.Spec.Runtime
open JobChannel.Startup JobChannel.Controller JobChannel.CoreTransfer JobChannel.Gate
open JobChannel.Broker.Linked
open _root_.JobChannel.Harness (Pipe)
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open Core (CPU)
variable {s t origin : CPU} {d : Pipe} {v a : BitVec 64} {xs pre b : Bytes}
  {x y : PlatformState} {r : KernelRun} {j k : Nat}

def Memory (x : PlatformState) (s : CPU) :=
  ∀ v : BitVec 64, Window.IsMapped Slot2.pages v.toNat →
    userByteAddress x.cpu.external 2 v.toNat true (Window.base Core.home v.toNat) ∧
    PhysicalMemory.read s.external v =
      PhysicalMemory.read x.cpu.external (Window.base Core.home v.toNat)

theorem Memory.source (mem : Memory x s) (sp : Window.Span Slot2.pages a.toNat xs.length)
    (phys : BytesAt x 2 a.toNat xs) : Resident s.external a xs := by
  intro i hi
  have pos := Window.advanced sp (Nat.le_of_lt hi)
  have hit : Window.IsMapped Slot2.pages (bump a i).toNat := by rw [pos]; exact sp i hi
  obtain ⟨atByte,rd⟩ := mem (bump a i) hit
  obtain ⟨_,_,pa,byte⟩ := phys i hi
  rw [←pos] at pa
  rw [rd,unique_physical atByte pa]
  exact byte

theorem Memory.unchanged (mem : Memory x s) (keep : Unchanged 2 x y) : Memory y s := by
  intro v hit
  obtain ⟨pa,same⟩ := mem v hit
  exact ⟨(keep.mappings _ _ _).mp pa,
    same.trans (keep.bytes _ (userByteAddress_in_slot pa) (by simp)).symm⟩

theorem Memory.update (mem : Memory x s)
    (sp : Window.Span Slot2.pages a.toNat xs.length)
    (fr : ProcessView.Frame 2 x y (Buffer x 2 a.toNat xs.length))
    (phys : BytesAt y 2 a.toNat xs) (new : Resident t.external a xs)
    (change : Binary.Change s t a.toNat (a.toNat + xs.length)) :
    Memory y t := by
  intro v hit
  obtain ⟨pa,old⟩ := mem v hit
  have next := (fr.mappings _ _ _).mp pa
  refine ⟨next,?_⟩
  by_cases inside : ∃ i < xs.length, bump a i = v
  · obtain ⟨i,hi,rfl⟩ := inside
    obtain ⟨_,_,address,byte⟩ := phys i hi
    rw [←Window.advanced sp (Nat.le_of_lt hi)] at address
    rw [new i hi,unique_physical next address]
    exact byte.symm
  have outside : ¬ Buffer x 2 a.toNat xs.length (Window.base Core.home v.toNat) := by
    rintro ⟨i,hi,addr⟩
    have pos := Window.advanced sp (Nat.le_of_lt hi)
    have access : Window.IsMapped Slot2.pages (bump a i).toNat := by
      rw [pos]
      exact sp i hi
    rw [←pos] at addr
    have same := unique_physical (mem _ access).1 addr
    apply inside
    refine ⟨i,hi,?_⟩
    apply Window.unique_byte (a := Core.home) (live := Slot2.pages)
      (pa := Window.base Core.home v.toNat)
    · exact Window.translates.mpr ⟨access,same⟩
    · exact Window.translates.mpr ⟨hit,rfl⟩
  have away : v.toNat < a.toNat ∨ a.toNat + xs.length ≤ v.toNat := by
    apply Classical.byContradiction
    intro h
    apply inside
    refine ⟨v.toNat - a.toNat,by omega,BitVec.eq_of_toNat_eq ?_⟩
    rw [Window.advanced sp (by omega)]
    omega
  exact (change.other v away).trans
    (old.trans (fr.bytes _ (userByteAddress_in_slot pa) outside).symm)

theorem Memory.receipt (mem : Memory (r.state j) s) (req : Request origin d a s pre b)
    (sp : Window.Span Slot2.pages a.toNat (pre.length + b.length))
    (ptr : (r.state j).cpu.GPR[6] = gpr s 6) (cnt : (r.state j).cpu.GPR[2] = gpr s 2)
    (ne : xs ≠ []) (copy : Copied r.state 2 j k (Pipes.index d) d.writes xs)
    (num : v.toNat = xs.length) : Receipt d s v xs := by
  obtain ⟨cap,lim⟩ := request_size req
  unfold Copied at copy
  dsimp only at copy
  rw [ptr,cnt,Nat.min_eq_left (show (gpr s 2).toNat ≤ Rings.capacity from cap)] at copy
  cases wr : d.writes with
  | true =>
    rw [wr,ite_eq_left rfl] at copy
    refine ⟨.inr ⟨ne,num,Nat.le_of_eq copy.1⟩,fun _ _ => ⟨copy.1.symm,mem.source ?_ copy.2⟩⟩
    rw [req.trap.regs.buf,Window.advanced sp (by omega),copy.1]
    exact Window.subspan sp (by omega)
  | false =>
    rw [wr,ite_eq_right (by decide)] at copy
    exact ⟨.inr ⟨ne,num,Nat.le_trans (Nat.le_of_eq copy.1) (Nat.min_le_left ..)⟩,
      fun _ h => by rw [wr] at h; contradiction⟩

end JobChannel.HTTPS.Agent.ProcessCore
