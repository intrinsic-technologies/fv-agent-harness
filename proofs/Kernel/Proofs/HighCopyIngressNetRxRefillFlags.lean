import Kernel.Proofs.HighCopyIngressNetRxRefillDma
import Kernel.Proofs.HighCopyIngressNetRxRefillSites
import Kernel.Proofs.HighCopyIngressNetRxValidate
import Kernel.Proofs.NetRunIndex
import Kernel.Proofs.RunServiceCounters

namespace Kernel.Proofs.Direct.SlotModel.NetRun.Rx
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Proofs.Checked.Ena
open Direct.LoaderBoundary (AvoidCert Avoids)
open Direct.RunService (counter CounterBytes)
open scoped X86.Runtime.Syntax X86.Machine.Hardware Kernel.Proofs.Direct.Service
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
set_option pp.structureInstances false
openEnaInternals

variable {x y : View} {p id : Nat}

theorem counterAway {q : Addr} (hq : CounterBytes q) : NicBar.Rx.Away q := by
  intro hit
  change 0x1606000 ≤ q.toNat ∧ q.toNat < 0x1607000 at hit
  unfold CounterBytes Window at hq
  omega

theorem phaseOr (p : Nat) : wanted p ||| 0x3c#8 = BitVec.ofNat 8 (0x3c + phase p 256) := by
  unfold wanted
  simp only [RunService.phase_test]
  have cases : phase p 256 = 0 ∨ phase p 256 = 1 := by unfold phase; omega
  rcases cases with h|h <;> rw [h] <;> decide

theorem tailRead {P : Addr → Prop} {S : Addr → Form → Prop} {n : Nat} {Q : View → Prop}
    {pc next : Addr} {d : BitVec 32} (stamp : RxStamp S)
    (site : Site pc (Direct.FsRecovery.Form16.read16 1 (.rip d)))
    (ok : (pc == 0x202310) = false) (other : (pc == 0x205b90) = false)
    (addr : pc + 7 + d.signExtend 64 = 0x62a9ea#64) (succ : pc + 7 = next)
    (ip : x.pc = pc) (tail : NicBar.Rx.tail x.ram p)
    (cont : AvoidCert P S n ⟨next,Vector.set x.regs 1 ((BitVec.ofNat 16 p).setWidth 64),
      x.flags,x.ram⟩ Q) : AvoidCert P S (n+1) x Q := by
  refine .issue (stamp _ _ site ok (fun _ => rfl) other) ip ?_ (fun _ => Avoids.nil) fun _ => ?_
  · change Inside Inputs (x.pc+7+d.signExtend 64) 2
    rw [ip,addr]
    exact RunService.tail_range.mono fun _ => RunService.counter_input
  change AvoidCert P S n ⟨x.pc+7,Vector.set x.regs 1
    ((memLoad x.ram (x.pc+7+d.signExtend 64) 16).setWidth 64),x.flags,x.ram⟩ Q
  unfold NicBar.Rx.tail at tail
  rw [ip,addr,succ,tail]
  exact cont

theorem sqStamp : RxStamp RefillSite := by
  intro pc op site ok stable other
  exact ⟨.inl site,fun eq => by change pc = 0x202310 at eq; rw [eq] at ok; contradiction,
    stable,fun eq => by change pc = 0x205b90 at eq; rw [eq] at other; contradiction⟩

theorem sqFlags (ip : x.pc = 0x20985b) (tail : NicBar.Rx.tail x.ram p) :
    RefillCode 4 x (fun y => y.pc = 0x209870 ∧ y.regs[1].setWidth 32 = counter p ∧
      y.regs[6].setWidth 8 = BitVec.ofNat 8 (0x3c + phase p 256) ∧
      KeepsRegs [1,6] x.regs y.regs ∧ y.ram = x.ram) := by
  refine tailRead (next := 0x209862) sqStamp ip20985b rfl rfl (by decide) rfl ip tail ?_
  slot_avoid_step (sqStamp _ _ ip209862 rfl (fun _ => rfl) rfl) with [Direct.UserMap.test32Imm32]
  slot_avoid_step (sqStamp _ _ ip209868 rfl (fun _ => rfl) rfl) with
    [Direct.PrepCert.Form.setByteX,Direct.PrepParams.byteWrite,StatusFlags.ofRFLAGS_store]
  slot_avoid_step (sqStamp _ _ ip20986c rfl (fun _ => rfl) rfl) with
    [Direct.NicBar.orByte,Direct.PrepParams.byteAlu,Direct.PrepParams.low_byte]
  apply AvoidCert.done
  refine ⟨rfl,?_,?_,?_,rfl⟩
  · simp only [Vector.getElem_set,↓reduceIte]
    exact toCount p
  · simp [Direct.PrepParams.low_byte,test]
    exact phaseOr p
  · intro j hj away
    simp at away
    simp [Ne.symm away.1,Ne.symm away.2]

structure Submitted (p id : Nat) (x y : View) : Prop where
  pc : y.pc = 0x209878
  ecx : y.regs[1].setWidth 32 = counter p
  keep : KeepsRegs [1,6] x.regs y.regs
  ram : y.ram = Direct.NetRun.rxStored x.ram p id

theorem refillDescriptor (ip : x.pc = 0x209834) (ptr : x.regs[13] = 0x1605000)
    (idx : x.regs[2] = index p) (reg : x.regs[14] = bump id)
    (pool : x.regs[1].setWidth 32 = BitVec.ofNat 32 (0x1610000 + id * 2048))
    (tail : NicBar.Rx.tail x.ram p) : RefillCode 9 x (Submitted p id x) := by
  refine (sqStores ip ptr idx reg pool).bind (k := 5) ?_
  rintro y ⟨pc,regs,mem⟩
  have count : NicBar.Rx.tail y.ram p := by
    rw [mem]
    exact ((sqFieldsFrame x.ram p id).load (n := 16)
      (RunService.tail_range.mono fun _ => counterAway)).trans tail
  refine (sqFlags pc count).bind (k := 1) ?_
  rintro z ⟨atFlags,ecx,flags,keep,ram⟩
  have base' : z.regs[13] = 0x1605000 := by rw [keep 13 (by decide) (by decide),regs,ptr]
  have idx' : z.regs[2] = index p := by rw [keep 2 (by decide) (by decide),regs,idx]
  apply (sqPublish atFlags base' idx' flags (ram.trans mem)).weaken
  rintro v ⟨done,same,image⟩
  exact ⟨done,by rw [same,ecx],by rw [same,← regs]; exact keep,image⟩

end Kernel.Proofs.Direct.SlotModel.NetRun.Rx
