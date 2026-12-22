import Kernel.Proofs.HighCopyIngressNetRxStamp
import Kernel.Proofs.LoaderBoundaryAvoid
import Kernel.Proofs.NetRunTxDma

namespace Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Descriptor
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Layout
open Direct.LoaderBoundary (AvoidCert Avoids)
open Direct.SlotModel.DwordCompare
open Direct.SlotModel.NetRun.Send
open scoped X86.Runtime.Syntax X86.Machine.Hardware Kernel.Proofs.Direct.Schedule.SlotMem Kernel.Proofs.Direct.SlotModel.LeafMem
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000
set_option pp.structureInstances false

variable {p : Nat} {x y : View}

abbrev Code := AvoidCert Untouched StackOnly.RxRoute.Away

theorem budgetBranch (ip : y.pc = 0x209534) :
    Code 2 y (fun z => z.pc = (if y.regs[0] = 0 then 0x2095c8 else 0x20953d) ∧
      z.regs = y.regs ∧ z.ram = y.ram) := by
  apply AvoidCert.atPc ip
  slot_avoid_step (StackOnly.RxRoute.Away.fixed ip209534 rfl rfl rfl) with []
  refine AvoidCert.jcc32 (StackOnly.RxRoute.Away.fixed ip209537 rfl rfl rfl) 0x2095c8 0x20953d (by decide +kernel) rfl (by decide) rfl (.done ?_)
  refine ⟨?_,rfl,rfl⟩
  simp only [StatusFlags.ofRFLAGS_store]
  rw [Direct.Form.test_equal]
  simp

theorem granted (h : Caller x y) (ip : y.pc = 0x209534) (paid : y.regs[0] ≠ 0) :
    Code 2 y (fun z => z.pc = 0x20953d ∧ Caller x z ∧ z.ram = y.ram) := by
  apply (budgetBranch ip).weaken
  rintro z ⟨pc,regs,mem⟩
  exact ⟨pc.trans (ite_eq_right paid),h.same regs mem,mem⟩

theorem loadTail {n : Nat} {Q : View → Prop} {pc next : Addr} {d : BitVec 32}
    {r : BitVec 3} {j : Nat} (hj : j < 32) (h : Tail p y.ram)
    (site : StackOnly.RxRoute.Away pc (Direct.FsRecovery.Form16.read16 r (.rip d)))
    (dst : (gprIndex (gprNumber 0 0 r)).val = j)
    (addr : pc + 7 + d.signExtend 64 = 0x62a9e6#64) (succ : pc + 7 = next)
    (ip : y.pc = pc)
    (cont : Code n ⟨next,Vector.set y.regs j ((BitVec.ofNat 16 p).setWidth 64) hj,
      y.flags,y.ram⟩ Q) : Code (n+1) y Q := by
  refine .issue site ip ?_ (fun _ => .nil) fun _ => ?_
  · change Inside Inputs (y.pc+7+d.signExtend 64) 2
    rw [ip,addr]
    exact tailArea.mono fun _ => Workspace.input
  · have hd : (gprIndex (gprNumber 0 0 r)).val < 32 := by rw [dst]; exact hj
    change Code n ⟨y.pc+7,Vector.set y.regs (gprIndex (gprNumber 0 0 r)).val
      ((memLoad y.ram (y.pc+7+d.signExtend 64) 16).setWidth 64) hd,y.flags,y.ram⟩ Q
    unfold Tail at h
    rw [ip,addr,succ,h]
    subst j
    exact cont

theorem select (ip : y.pc = 0x20953d) (h : Caller x y) (tail : Tail p y.ram) :
    Code 2 y (NetRun.Send.Selected p x y) := by
  refine AvoidCert.issue (StackOnly.RxRoute.Away.fixed ip20953d rfl rfl rfl) ip ?_ (fun _ => .nil) fun _ => ?_
  · change Inside Inputs (y.pc+7+(0x4214a2#32).signExtend 64) 1
    rw [ip]
    exact (tailArea.sub 0 1 (by decide)).mono fun _ => Workspace.input
  change Code 1 ⟨y.pc+7,Vector.set y.regs 0
    ((memLoad y.ram (y.pc+7+(0x4214a2#32).signExtend 64) 8).setWidth 64),y.flags,y.ram⟩ _
  rw [ip]
  change Code 1 ⟨0x209544,Vector.set y.regs 0
    ((memLoad y.ram 0x62a9e6#64 8).setWidth 64),y.flags,y.ram⟩ _
  rw [tail.byte]
  slot_avoid_step (StackOnly.RxRoute.Away.fixed ip209544 rfl rfl rfl) with [Direct.PrepPci.shl32]
  apply AvoidCert.done
  refine ⟨rfl,?_,?_,rfl⟩
  · simp only [Vector.getElem_set,↓reduceIte]
    exact Direct.EgressRun.descriptor_addr p
  · exact h.frame (by simp) (by simp) (by simp) (.refl _)

theorem control (ip : y.pc = 0x209565) (h : Caller x y) (tail : Tail p y.ram) :
    Code 5 y (Command p x y) := by
  refine loadTail (next := 0x20956c) (j := 1) (by decide) tail (.fixed ip209565 rfl rfl rfl) rfl (by decide +kernel) rfl ip ?_
  slot_avoid_step (StackOnly.RxRoute.Away.fixed ip20956c rfl rfl rfl) with [Direct.PrepMemory.andImm32,IngressFilter.and_value]
  slot_avoid_step (StackOnly.RxRoute.Away.fixed ip209572 rfl rfl rfl) with [Direct.PrepPci.shl32,IngressFilter.shl_value]
  slot_avoid_step (StackOnly.RxRoute.Away.fixed ip209575 rfl rfl rfl) with [Direct.PrepPci.or32,h.bx]
  slot_avoid_step (StackOnly.RxRoute.Away.fixed ip209577 rfl rfl rfl) with [Direct.Form.imm81,Direct.Form.immGroup,Direct.Form.ImmMode.code,
    Direct.Form.ImmMode.width,Direct.Form.ImmMode.word,Direct.Form.ImmMode.rm,
    Direct.Form.immXor_value]
  apply AvoidCert.done
  refine ⟨rfl,by simp,?_,h.frame (by simp) (by simp) (by simp) (.refl _),rfl⟩
  simp [Direct.EgressRun.command]

theorem increment (ip : y.pc = 0x209583) (h : Caller x y) (tail : Tail p y.ram) :
    Code 2 y (fun z => z.pc = 0x20958c ∧ z.regs[0].setWidth 16 = nextWord p ∧
      Caller x z ∧ z.ram = y.ram) := by
  refine loadTail (next := 0x20958a) (j := 0) (by decide) tail (.fixed ip209583 rfl rfl rfl) rfl (by decide +kernel) rfl ip ?_
  slot_avoid_step (StackOnly.RxRoute.Away.fixed ip20958a rfl rfl rfl) with []
  apply AvoidCert.done
  refine ⟨rfl,?_,h.frame (by simp) (by simp) (by simp) (.refl _),rfl⟩
  simp [nextWord]

theorem storeTail {p : Nat} {y : View} (ip : y.pc = 0x20958c)
    (ax : y.regs[0].setWidth 16 = nextWord p) :
    Code 1 y (fun z => z.pc = 0x209593 ∧ z.regs = y.regs ∧ z.ram = advanced p y.ram) := by
  refine AvoidCert.issue (StackOnly.RxRoute.Away.fixed ip20958c rfl rfl rfl) ip ?_ ?_ fun _ => .done ?_
  · change Inside Workspace (y.pc+7+(0x421453#32).signExtend 64) 2
    rw [ip]
    exact tailArea
  · intro _
    change Avoids Untouched (Write.store (y.pc+7+(0x421453#32).signExtend 64)
      (y.regs[0].setWidth 16)).journal
    rw [ip]
    refine Avoids.store (.store (by decide +kernel) (by decide +kernel)) ?_ (by decide +kernel)
    exact fun _ hit skip => skip.2 hit
  · refine ⟨?_,rfl,?_⟩
    · change y.pc+7 = _
      rw [ip]
      rfl
    · change memStore y.ram (y.pc+7+(0x421453#32).signExtend 64) (y.regs[0].setWidth 16) = _
      rw [ip,ax]
      rfl

theorem bellArgs (ip : y.pc = 0x209593) (ax : y.regs[0].setWidth 16 = nextWord p)
    (h : Caller x y) : Code 2 y (fun z => z.pc = 0x20959b ∧ z.regs[1] = 0xa8001040 ∧
      z.regs[0].setWidth 32 = (nextWord p).setWidth 32 ∧ Caller x z ∧ z.ram = y.ram) := by
  apply AvoidCert.atPc ip
  slot_avoid_step (StackOnly.RxRoute.Away.fixed ip209593 rfl rfl rfl) with [Direct.ProcRecovery.movzx16,ax]
  slot_avoid_step (StackOnly.RxRoute.Away.fixed ip209596 rfl rfl rfl) with []
  apply AvoidCert.done
  refine ⟨rfl,by simp,?_,h.frame (by simp) (by simp) (by simp) (.refl _),rfl⟩
  simp

theorem advance (ip : y.pc = 0x209583) (h : Caller x y) (tail : Tail p y.ram) :
    Code 5 y (AtBell p x y) := by
  refine (increment ip h tail).bind (k := 3) ?_
  rintro a ⟨pc,ax,call,mem⟩
  refine (storeTail pc ax).bind (k := 2) ?_
  rintro b ⟨next,regs,ram⟩
  have call' : Caller x b := by
    refine call.frame (by rw [regs]) (by rw [regs]) (by rw [regs]) ?_
    rw [ram]
    refine (advance_frame p a.ram).mono ?_
    intro u hp
    unfold Window at hp ⊢
    omega
  have ax' : b.regs[0].setWidth 16 = nextWord p := by rw [regs,ax]
  apply (bellArgs next ax' call').weaken
  rintro z ⟨last,rcx,eax,keep,eq⟩
  rw [mem] at ram
  exact ⟨last,rcx,eax,keep,eq.trans ram,by rw [eq,ram]; exact advance_tail _ _⟩

end Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Descriptor
