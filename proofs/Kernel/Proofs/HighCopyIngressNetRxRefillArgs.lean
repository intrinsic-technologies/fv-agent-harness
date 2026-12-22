import Kernel.Proofs.HighCopyIngressNetRxRefillSites
import Kernel.Proofs.HighCopyIngressNetRxValidate
import Kernel.Proofs.RunServiceCounters
import Kernel.Proofs.AssemblyPhysicalLeaf

namespace Kernel.Proofs.Direct.SlotModel.NetRun.Rx
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Direct.LoaderBoundary (AvoidCert Avoids)
open Direct.RunService (CounterBytes Counters Words)
open Direct.NetRun.DenialVisit (Widen)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
set_option pp.structureInstances false

variable {x y : View} {h id : Nat} {P : Addr → Prop} {S : Addr → Form → Prop}

theorem counterFree (p : Addr) (hp : CounterBytes p) :
    ¬ Widen Registry.PC.Journal.kept p := by
  unfold CounterBytes Window at hp
  rintro ((role|file)|other)
  · have := Registry.role_below role
    omega
  · have := Registry.file_bounds file
    omega
  · have := other.bounds
    omega

theorem counterWorkspace {p : Addr} (hp : CounterBytes p) : Workspace p := by
  unfold CounterBytes Window at hp
  exact .inl (by omega)

theorem counterStore {a : Addr} (inside : Inside CounterBytes a 2)
    (free : ∀ p, CounterBytes p → ¬ P p) (v : BitVec 16) :
    Avoids P (Write.store a v).journal := by
  have lo : 0x62a9e8 ≤ a.toNat := (inside.2.2 a (by omega) (by omega)).1
  have hi : a.toNat < 0x62a9ec := (inside.2.2 a (by omega) (by omega)).2
  refine .store (.store ?_ ?_) (fun p hp => free p (inside.2.2 p hp.1 hp.2)) (by omega)
  all_goals
    unfold Separate
    simp only [BitVec.reduceToNat]
    omega

def nextHead (m : Ram) := memStore m 0x62a9e8#64 (memLoad m 0x62a9e8#64 16 + 1)

theorem takeHead (stamp : RxStamp S) (free : ∀ p, CounterBytes p → ¬ P p)
    (ip : x.pc = 0x209817) :
    AvoidCert P S 1 x (fun y => y.pc = 0x20981e ∧ y.regs = x.regs ∧ y.ram = nextHead x.ram) := by
  have addr : x.pc + 7 + (0x4211ca#32).signExtend 64 = 0x62a9e8#64 := by rw [ip]; rfl
  refine AvoidCert.issue (stamp _ _ ip209817 rfl (fun _ => rfl) rfl) ip ?_
    (fun _ => ?_) fun _ => .done ?_
  · change Inside Workspace (x.pc+7+(0x4211ca#32).signExtend 64) 2
    rw [addr]
    exact RunService.head_range.mono fun _ => counterWorkspace
  · change Avoids P (Write.store (x.pc+7+(0x4211ca#32).signExtend 64)
      (memLoad x.ram (x.pc+7+(0x4211ca#32).signExtend 64) 16 + 1)).journal
    rw [addr]
    exact counterStore RunService.head_range free _
  · refine ⟨?_,rfl,?_⟩
    · change x.pc+7 = _
      rw [ip]
      rfl
    · change memStore x.ram (x.pc+7+(0x4211ca#32).signExtend 64)
        (memLoad x.ram (x.pc+7+(0x4211ca#32).signExtend 64) 16 + 1) = _
      rw [addr]
      rfl

theorem poolWord (id : Nat) :
    ((bump id).setWidth 32 <<< 11) + 0x1610000#32 = BitVec.ofNat 32 (0x1610000 + id * 2048) := by
  rw [BitVec.shiftLeft_eq_mul_twoPow]
  have eq : (bump id).setWidth 32 = BitVec.ofNat 32 id :=
    by rw [bump,BitVec.setWidth_ofNat_of_le (by decide)]
  rw [eq,BitVec.add_comm,BitVec.ofNat_add,BitVec.ofNat_mul]
  rfl

theorem poolArgs (stamp : RxStamp S) (ip : x.pc = 0x20981e) (reg : x.regs[14] = bump id) :
    AvoidCert P S 3 x (fun y => y.pc = 0x20982a ∧
      y.regs[1].setWidth 32 = BitVec.ofNat 32 (0x1610000 + id * 2048) ∧
      KeepsRegs [1] x.regs y.regs ∧ y.ram = x.ram) := by
  apply AvoidCert.atPc ip
  slot_avoid_step (stamp _ _ ip20981e rfl (fun _ => rfl) rfl) with [Direct.PrepCert.Form.move32X,reg]
  slot_avoid_step (stamp _ _ ip209821 rfl (fun _ => rfl) rfl) with [Direct.PrepPci.shl32]
  slot_avoid_step (stamp _ _ ip209824 rfl (fun _ => rfl) rfl) with [addPool]
  apply AvoidCert.done
  refine ⟨rfl,?_,?_,rfl⟩
  · simp
    exact poolWord id
  · intro j hj away
    simp at away
    simp [Ne.symm away]

theorem slotArgs (stamp : RxStamp S) (ip : x.pc = 0x20982a)
    (tail : NicBar.Rx.tail x.ram h) :
    AvoidCert P S 2 x (fun y => y.pc = 0x209834 ∧ y.regs[2] = index h ∧
      KeepsRegs [2] x.regs y.regs ∧ y.ram = x.ram) := by
  have addr : x.pc + 7 + (0x4211b9#32).signExtend 64 = 0x62a9ea#64 := by rw [ip]; rfl
  refine AvoidCert.issue (stamp _ _ ip20982a rfl (fun _ => rfl) rfl) ip ?_
    (fun _ => Avoids.nil) fun _ => ?_
  · change Inside Inputs (x.pc+7+(0x4211b9#32).signExtend 64) 1
    rw [addr]
    exact (RunService.tail_range.sub 0 1 (by decide)).mono fun _ => RunService.counter_input
  change AvoidCert P S 1 ⟨x.pc+7,Vector.set x.regs 2
    ((memLoad x.ram (x.pc+7+(0x4211b9#32).signExtend 64) 8).setWidth 64),x.flags,x.ram⟩ _
  rw [addr,NicBar.Rx.tailByte tail,ip]
  slot_avoid_step (stamp _ _ ip209831 rfl (fun _ => rfl) rfl) with [Direct.PrepPci.shl32]
  apply AvoidCert.done
  refine ⟨rfl,?_,?_,rfl⟩
  · simp only [Vector.getElem_set,↓reduceIte]
    rfl
  · intro j hj away
    simp at away
    simp [Ne.symm away]

structure RefillArgs (h id : Nat) (x y : View) : Prop where
  pc : y.pc = 0x209834
  ptr : y.regs[13] = 0x1605000
  reg : y.regs[14] = bump id
  pool : y.regs[1].setWidth 32 = BitVec.ofNat 32 (0x1610000 + id * 2048)
  offset : y.regs[2] = index (h+32)
  keep : KeepsRegs [1,2] x.regs y.regs
  ram : y.ram = nextHead x.ram
  words : Words y.ram (h+1) (h+32)

theorem refillArgs (stamp : RxStamp S) (free : ∀ p, CounterBytes p → ¬ P p)
    (ip : x.pc = 0x209817) (ptr : x.regs[13] = 0x1605000) (reg : x.regs[14] = bump id)
    (counts : Counters x.ram h) : AvoidCert P S 6 x (RefillArgs h id x) := by
  refine (takeHead stamp free ip).bind (k := 5) ?_
  rintro y ⟨pc,regs,ram⟩
  refine (poolArgs stamp pc (id := id) (by rw [regs,reg])).bind (k := 2) ?_
  rintro z ⟨ip',pool,keep,mem⟩
  have words : Words z.ram (h+1) (h+32) := by rw [mem,ram]; exact counts.afterHead
  apply (slotArgs stamp ip' words.tail).weaken
  rintro v ⟨ip'',off,more,eq⟩
  have same : KeepsRegs [1,2] x.regs v.regs := by
    intro j hj away
    simp at away
    rw [more j hj (by simp [away.2]),keep j hj (by simp [away.1]),regs]
  exact ⟨ip'',(same 13 (by decide) (by decide)).trans ptr,
    (same 14 (by decide) (by decide)).trans reg,by rw [more 1 (by decide) (by decide),pool],
    off,same,eq.trans (mem.trans ram),by rw [eq]; exact words⟩

end Kernel.Proofs.Direct.SlotModel.NetRun.Rx
