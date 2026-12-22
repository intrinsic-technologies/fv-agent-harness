import Harness.Proofs.NicSysCommon

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
namespace JobChannel.HTTPS.Agent.Low.NicSys
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Harness.Proofs.KernelSupport.KernelRamModel
open scoped X86.Runtime.Syntax
open X86.Machine.Bindings.PhysicalAccess
variable {s t : Cpu} {root a x : BitVec 64} {m : Uart.Bus} {n : Nat}
open Harness.Spec.Runtime Kernel.Spec.PinnedKernel Kernel.Spec.Guarantees Kernel.Spec.World
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
variable {p q : Word} {r : KernelRun} {bs : List UInt8} {i : Nat}
open Device
variable {k : Nat} {v : BitVec n} {bus : Device.Bus}

open Pipes Loop

open Kernel.Spec.PacketFilter
open _root_.JobChannel.HTTPS.Agent.Low.Direct (Flow Protected StackPart)
variable {l u : Nat} {sp ret w : Word} {P Q : Word → Prop}

variable {id len buf proc : Word}

variable {slot : Fin 16} {ans : Word} {cfg : FilterConfig}

def RxEarly (r : KernelRun) (k : Nat) (slot : Fin 16) (ans : Word) :=
  (¬ Can r k slot ∧ ans = deny) ∨ (Can r k slot ∧ D r k online 32 = 0 ∧ ans = ioErr)

theorem rxChecks (o : Ordinary r) (env : Runtime r root) (h : Reached r k root 0x2096d0) (caller : Caller r k sp ret)
    (args : Args r k (Roles.procAddr slot) buf len) :
    (∃ l, Returned r k l root sp ret (R r l 0) noneAt ∧ RxEarly r k slot (R r l 0)) ∨
    (Can r k slot ∧ D r k online 32 ≠ 0 ∧ Reached r (k+13) root 0x209702 ∧
      Body r (k+13) root sp ret ∧ Trace r k (k+13) (StackPart sp) ∧ Args r (k+13) (Roles.procAddr slot) buf len) := by
  have stackMax := stackFloor_max
  have stackMin := stackFloor_min
  have room := caller.room
  have bd := canAddr slot
  have ⟨spLo,spHi⟩ := room
  obtain ⟨s2096d0,g2096d0⟩ := op2096d0 o h (a := Roles.procAddr slot+0x2c0) (by rw [args.1])
    (env.live h (by unfold DriverPC; decide) _ _ (by unfold Pool; omega)) rfl
  by_cases denied : D r k (Roles.procAddr slot+0x2c0) 32 = 0
  · have s2096d7 := op2096d7 o s2096d0.dest true (by rw [cc,g2096d0,cmpE]; exact decide_eq_true denied)
    have s2097f5 := op2097f5 o s2096d7.dest
    have walk := ((s2096d0.trace.trans s2096d7.trace).trans s2097f5.trace)
    have out := op2097fc o s2097f5.dest
      ((s2097f5.other 4 (by decide)).trans ((s2096d7.regs 4).trans ((s2096d0.regs 4).trans (caller.ptr))))
      ⟨env.cell s2097f5.dest (by unfold DriverPC; decide) _ (by omega) room.2,
        (noLoad walk o _ _ room.2).trans caller.top⟩ caller.low
    have val := (out.other 0 (by decide)).trans (s2097f5.val)
    exact .inl ⟨_,⟨out.dest,walk.trans out.trace,out.val,rfl⟩,.inl ⟨fun no => no denied,val⟩⟩
  have s2096d7 := op2096d7 o s2096d0.dest false (by rw [cc,g2096d0,cmpE]; exact decide_eq_false denied)
  have s2096dd := op2096dd o s2096d7.dest
  obtain ⟨s2096e4,g2096e4⟩ := op2096e4 o s2096dd.dest (a := online) rfl
    (env.live s2096dd.dest (by unfold DriverPC; decide) _ _ (by unfold Pool; decide)) (noLoad ((s2096d0.trace.trans s2096d7.trace).trans s2096dd.trace) o _ _ (by decide))
  by_cases down : D r k online 32 = 0
  · have s2096eb := op2096eb o s2096e4.dest true (by rw [cc,g2096e4,cmpE]; exact decide_eq_true down)
    have walk := ((((s2096d0.trace.trans s2096d7.trace).trans s2096dd.trace).trans s2096e4.trace).trans s2096eb.trace)
    have out := op2097fc o s2096eb.dest
      ((s2096eb.regs 4).trans ((s2096e4.regs 4).trans ((s2096dd.other 4 (by decide)).trans ((s2096d7.regs 4).trans ((s2096d0.regs 4).trans (caller.ptr))))))
      ⟨env.cell s2096eb.dest (by unfold DriverPC; decide) _ (by omega) room.2,
        (noLoad walk o _ _ room.2).trans caller.top⟩ caller.low
    have val := (out.other 0 (by decide)).trans ((s2096eb.regs 0).trans ((s2096e4.regs 0).trans (s2096dd.val)))
    exact .inl ⟨_,⟨out.dest,walk.trans out.trace,out.val,rfl⟩,.inr ⟨denied,down,val⟩⟩
  have s2096eb := op2096eb o s2096e4.dest false (by rw [cc,g2096e4,cmpE]; exact decide_eq_false down)
  have pre := ((((s2096d0.trace.trans s2096d7.trace).trans s2096dd.trace).trans s2096e4.trace).trans s2096eb.trace)
  have entered : Caller r (k+5) sp ret :=
    ⟨((s2096eb.regs 4).trans ((s2096e4.regs 4).trans ((s2096dd.other 4 (by decide)).trans ((s2096d7.regs 4).trans ((s2096d0.regs 4).trans (caller.ptr)))))),
     (noLoad pre o _ _ room.2).trans caller.top,room,caller.low⟩
  have inputs : Args r (k+5) (Roles.procAddr slot) buf len :=
    ⟨((s2096eb.regs 7).trans ((s2096e4.regs 7).trans ((s2096dd.other 7 (by decide)).trans ((s2096d7.regs 7).trans ((s2096d0.regs 7).trans (args.1)))))),
    ((s2096eb.regs 6).trans ((s2096e4.regs 6).trans ((s2096dd.other 6 (by decide)).trans ((s2096d7.regs 6).trans ((s2096d0.regs 6).trans (args.2.1)))))),
    ((s2096eb.regs 2).trans ((s2096e4.regs 2).trans ((s2096dd.other 2 (by decide)).trans ((s2096d7.regs 2).trans ((s2096d0.regs 2).trans (args.2.2))))))⟩
  obtain ⟨pc,body,tr,same⟩ := rxPrologue o env s2096eb.dest entered inputs
  exact .inr ⟨denied,down,pc,body,pre.beforeStep tr,same⟩

def StatusReady (hd : H) (status : B) :=
  (((status >>> 24) &&& 1).setWidth 8 ^^^ (if phase hd then 1 else 0 : Byte)) = 0

theorem statusReady_iff (hd : H) (status : B) :
    StatusReady hd status ↔ readyBit hd status = true := by
  have bit : (((status >>> 24) &&& 1).setWidth 8) =
      (if status.getLsbD 24 then (1 : Byte) else 0) := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have cases8 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases cases8 with h|h|h|h|h|h|h|h <;> subst i <;>
      cases e : status.getLsbD 24 <;> simp [-BitVec.getLsbD_eq_getElem,e]
  have mask : status &&& 0x1000000 = (if status.getLsbD 24 then 0x1000000 else 0) := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_and]
    by_cases e : i = 24
    · subst i; cases h : status.getLsbD 24 <;> simp
    have miss : (0x1000000 : B).getLsbD i = false := by
      change (BitVec.twoPow 32 24).getLsbD i = false
      simp [BitVec.getLsbD_twoPow,Ne.symm e]
    rw [miss,Bool.and_false]
    split
    · exact miss.symm
    · simp
  unfold StatusReady readyBit
  rw [bit,mask]
  cases phase hd <;> cases status.getLsbD 24 <;> decide

def ReadyAt (r : KernelRun) (k : Nat) :=
  let hd := D r k rxHead 16
  readyBit hd (D r (k+3) (rxCompletion hd) 32) = true

theorem rxPoll (o : Ordinary r) (env : Runtime r root) (h : Reached r k root 0x209702) (b : Body r k root sp ret) (args : Args r k proc buf len) :
    (¬ ReadyAt r k ∧ ∃ l, Returned r k l root sp ret again noneAt) ∨
    (ReadyAt r k ∧ Reached r (k+11) root 0x209732 ∧ Body r (k+11) root sp ret ∧
      Trace r k (k+11) noneAt ∧ Args r (k+11) proc buf len) := by
  have stackMax := stackFloor_max
  let hd := D r k rxHead 16
  let status := D r (k+3) (rxCompletion hd) 32
  have bd := readyBound hd
  have s209702 := op209702 o h (a := rxHead) rfl
    (env.live h (by unfold DriverPC; decide) _ _ (by unfold Pool; decide)) rfl
  have s209709 := op209709 o s209702.dest
  have s20970c := op20970c o s209709.dest
  have offset : R r (k+3) 1 = slotOffset (hd.setWidth 8) := by
    rw [s20970c.val,s209709.val,s209702.val,narrow _ (by decide : 8 ≤ 64),
      narrow _ (by decide : 32 ≤ 64)]; rfl
  have s20970f := op20970f o s20970c.dest (a := rxCompletion hd) (by rw [offset,BitVec.add_comm]; rfl)
    (env.live s20970c.dest (by unfold DriverPC; decide) _ _ (by unfold Pool; omega)) rfl
  obtain ⟨s209715,g209715⟩ := op209715 o s20970f.dest
  have s20971a := op20971a o s209715.dest
  have s20971d := op20971d o s20971a.dest
  have s209720 := op209720 o s20971d.dest
  obtain ⟨s209723,g209723⟩ := op209723 o s209720.dest
  obtain ⟨s209725,g209725⟩ := op209725 o s209723.dest
  have ph : (R r (k+6) 0).setWidth 8 = (if phase hd then 1 else 0 : Byte) := by
    rw [s20971a.val,mergeByte,g209715,s20970f.other 0 (by decide),s20970c.other 0 (by decide),
      s209709.other 0 (by decide),s209702.val,narrow _ (by decide : 32 ≤ 64)]; rfl
  have st : R r (k+8) 1 = ((status >>> 24) &&& 1).setWidth 64 := by
    rw [s209720.val,s20971d.val,s20971a.other 1 (by decide),s209715.regs 1,s20970f.val,
      narrow _ (by decide : 32 ≤ 64),BitVec.setWidth_eq,narrow _ (by decide : 32 ≤ 64),BitVec.setWidth_eq]
  have flag : cc (stage r (k+10)) 5 = !decide (readyBit hd status = true) := by
    rw [g209725,negZ g209723,st,s209720.other 0 (by decide),s20971d.other 0 (by decide),ph,
      narrow _ (by decide : 8 ≤ 64)]
    simp only [← statusReady_iff,StatusReady]
  by_cases ready : ReadyAt r k
  case neg =>
    have s20972c := op20972c o s209725.dest true (by rw [flag,decide_eq_false (show ¬ readyBit hd status = true from ready)]; rfl)
    have walk := ((((((((((s209702.trace.trans s209709.trace).trans s20970c.trace).trans s20970f.trace).trans s209715.trace).trans s20971a.trace).trans s20971d.trace).trans s209720.trace).trans s209723.trace).trans s209725.trace).trans s20972c.trace)
    exact .inl ⟨ready,_,finishRx (ans := again) o env b s20972c.dest walk emptyOk
      ((s20972c.regs 4).trans ((s209725.other 4 (by decide)).trans ((s209723.other 4 (by decide)).trans ((s209720.other 4 (by decide)).trans ((s20971d.other 4 (by decide)).trans ((s20971a.other 4 (by decide)).trans ((s209715.regs 4).trans ((s20970f.other 4 (by decide)).trans ((s20970c.other 4 (by decide)).trans ((s209709.other 4 (by decide)).trans ((s209702.other 4 (by decide)).trans (b.ptr))))))))))))
      ((s20972c.regs 5).trans ((s209725.other 5 (by decide)).trans ((s209723.other 5 (by decide)).trans ((s209720.other 5 (by decide)).trans ((s20971d.other 5 (by decide)).trans ((s20971a.other 5 (by decide)).trans ((s209715.regs 5).trans ((s20970f.other 5 (by decide)).trans ((s20970c.other 5 (by decide)).trans ((s209709.other 5 (by decide)).trans ((s209702.other 5 (by decide)).trans (b.bp))))))))))))
      ((s20972c.regs 0).trans (s209725.val))⟩
  have s20972c := op20972c o s209725.dest false (by rw [flag,decide_eq_true (show readyBit hd status = true from ready)]; rfl)
  have walk := ((((((((((s209702.trace.trans s209709.trace).trans s20970c.trace).trans s20970f.trace).trans s209715.trace).trans s20971a.trace).trans s20971d.trace).trans s209720.trace).trans s209723.trace).trans s209725.trace).trans s20972c.trace)
  exact .inr ⟨ready,s20972c.dest,b.next o walk emptyOk
    ((s20972c.regs 4).trans ((s209725.other 4 (by decide)).trans ((s209723.other 4 (by decide)).trans ((s209720.other 4 (by decide)).trans ((s20971d.other 4 (by decide)).trans ((s20971a.other 4 (by decide)).trans ((s209715.regs 4).trans ((s20970f.other 4 (by decide)).trans ((s20970c.other 4 (by decide)).trans ((s209709.other 4 (by decide)).trans ((s209702.other 4 (by decide)).trans (b.ptr))))))))))))
    ((s20972c.regs 5).trans ((s209725.other 5 (by decide)).trans ((s209723.other 5 (by decide)).trans ((s209720.other 5 (by decide)).trans ((s20971d.other 5 (by decide)).trans ((s20971a.other 5 (by decide)).trans ((s209715.regs 5).trans ((s20970f.other 5 (by decide)).trans ((s20970c.other 5 (by decide)).trans ((s209709.other 5 (by decide)).trans ((s209702.other 5 (by decide)).trans (b.bp)))))))))))),walk,
    ((s20972c.regs 7).trans ((s209725.other 7 (by decide)).trans ((s209723.other 7 (by decide)).trans ((s209720.other 7 (by decide)).trans ((s20971d.other 7 (by decide)).trans ((s20971a.other 7 (by decide)).trans ((s209715.regs 7).trans ((s20970f.other 7 (by decide)).trans ((s20970c.other 7 (by decide)).trans ((s209709.other 7 (by decide)).trans ((s209702.other 7 (by decide)).trans (args.1)))))))))))),
    ((s20972c.regs 6).trans ((s209725.other 6 (by decide)).trans ((s209723.other 6 (by decide)).trans ((s209720.other 6 (by decide)).trans ((s20971d.other 6 (by decide)).trans ((s20971a.other 6 (by decide)).trans ((s209715.regs 6).trans ((s20970f.other 6 (by decide)).trans ((s20970c.other 6 (by decide)).trans ((s209709.other 6 (by decide)).trans ((s209702.other 6 (by decide)).trans (args.2.1)))))))))))),
    ((s20972c.regs 2).trans ((s209725.other 2 (by decide)).trans ((s209723.other 2 (by decide)).trans ((s209720.other 2 (by decide)).trans ((s20971d.other 2 (by decide)).trans ((s20971a.other 2 (by decide)).trans ((s209715.regs 2).trans ((s20970f.other 2 (by decide)).trans ((s20970c.other 2 (by decide)).trans ((s209709.other 2 (by decide)).trans ((s209702.other 2 (by decide)).trans (args.2.2))))))))))))⟩

end JobChannel.HTTPS.Agent.Low.NicSys
