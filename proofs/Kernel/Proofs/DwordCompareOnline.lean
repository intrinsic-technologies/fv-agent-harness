import Kernel.Proofs.DwordCompareSharedSlot
import Kernel.Proofs.DwordCompareRxStack
import Kernel.Proofs.SysTransitionServiceInput

namespace Kernel.Proofs.Direct.SlotModel.DwordCompare
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {x y : View}

structure NetCall (x : View) : Prop where
  proc : x.regs[7] = Direct.ProcessRun.entryAddr 0
  sp : x.regs[4] = 0x123ff18
  fetch : memLoad x.ram 0x123ff18 64 = 0x200cae
  cap : memLoad x.ram 0x20d4d0 32 ≠ 0

theorem NetCall.ofHandler {nr : Nat} (call : SysTransition.Caller 0 0x200cae x)
    (stack : x.regs[4] = 0x123ff18) (net : memLoad x.ram 0x20d4d0 32 ≠ 0)
    (h : SysTransition.Handler x nr 0x200cae y) :
    NetCall y ∧ memLoad y.ram 0x62a9d8 32 = memLoad x.ram 0x62a9d8 32 := by
  have sp := (h.keep 4 (by decide) (by decide)).trans stack
  refine ⟨⟨(h.keep 7 (by decide) (by decide)).trans call.proc,sp,?_,?_⟩,?_⟩
  · rw [← sp]
    exact h.word
  · rw [h.mem,SysTransition.pushed,stack,read_past x.ram (0x123ff18-8) x.regs[5] 0x20d4d0 32 (by decide)]
    exact net
  · rw [h.mem,SysTransition.pushed,stack,read_past x.ram (0x123ff18-8) x.regs[5] 0x62a9d8 32 (by decide)]

theorem txArea : Area 0x123ff00 32 := ⟨by decide,by decide⟩
theorem rxArea : Area 0x123fed0 80 := ⟨by decide,by decide⟩

def eio : Addr := 0xfffffffffffffffb

structure TxReady (x : View) (dest : Addr) (y : View) : Prop where
  pc : y.pc = dest
  sp : y.regs[4] = 0x123ff00
  bp : y.regs[5] = 0x123ff10
  keep : KeepsRegs [4,5] x.regs y.regs
  ram : y.ram = txStack x 0x123ff00
  saved : TxSaved x.regs 0x123ff00 0x200cae y.ram
  frame : Frame (fun p => ¬ Window 0x123ff00 24 p) x.ram y.ram

theorem txCheck (pc : x.pc = 0x2094b0) (h : NetCall x) :
    Cert 8 x (TxReady x (if memLoad x.ram 0x62a9d8 32 = 0 then 0x2095b1 else 0x2094d0)) := by
  apply Cert.bind (m := 4) (txEnter (a := 0x123ff00) (ret := 0x200cae) pc h.sp txArea h.fetch)
  intro y p
  have rdi := (p.keep 7 (by decide) (by decide)).trans h.proc
  have cap : memLoad y.ram 0x20d4d0 32 ≠ 0 := by
    rw [p.frame.load (n := 32) (a := 0x20d4d0) (by simp [Inside,Window]; omega)]
    exact h.cap
  have flag := p.frame.load (n := 32) (a := 0x62a9d8) (by simp [Inside,Window]; omega)
  apply Cert.atPc p.pc
  have test := txCap y.regs y.flags y.ram 0 rdi
  have no : memLoad y.ram (Direct.ProcessRun.fieldAddr 0 704) 32 ≠ 0 := cap
  unfold Direct.ProcessRun.tested at test
  rw [ite_eq_right no] at test
  apply Cert.bind (m := 2) test
  rintro _ rfl
  apply Cert.weaken (txOnline _ _ _)
  rintro _ rfl
  refine ⟨?_,p.sp,p.bp,p.keep,p.ram,p.saved,p.frame⟩
  simp only [Direct.ProcessRun.tested,flag]

theorem txBegin (pc : x.pc = 0x2094b0) (h : NetCall x) (up : memLoad x.ram 0x62a9d8 32 ≠ 0) :
    Cert 8 x (TxReady x 0x2094d0) := by
  have start := txCheck pc h
  rw [ite_eq_right up] at start
  exact start

theorem rxCheckBody (pc : x.pc = 0x2096d0) (h : NetCall x) :
    Cert 5 x (fun y =>
      y.pc = (if memLoad x.ram 0x62a9d8 32 = 0 then 0x2097fc else 0x2096f1) ∧
      y.regs = Vector.set x.regs 0 eio ∧ y.ram = x.ram) := by
  apply Cert.atPc pc
  have test := rxCap x.regs x.flags x.ram 0 h.proc
  have no : memLoad x.ram (Direct.ProcessRun.fieldAddr 0 704) 32 ≠ 0 := h.cap
  unfold Direct.ProcessRun.tested at test
  rw [ite_eq_right no] at test
  apply Cert.bind (m := 3) test
  rintro _ rfl
  refine Cert.issue ip2096dd rfl trivial fun _ => ?_
  change Cert 2 ⟨0x2096e4,Vector.set x.regs 0 eio,_,x.ram⟩ _
  apply Cert.weaken (rxOnline _ _ _)
  rintro _ rfl
  exact ⟨rfl,rfl,rfl⟩

def RxEntry (x : View) : Prop :=
  x.pc = 0x200a30 ∧ SysTransition.number x = 35

theorem rxCheck (entry : RxEntry x) (h : NetCall x) :
    Cert 7 x (fun y =>
      y.pc = (if memLoad x.ram 0x62a9d8 32 = 0 then 0x2097fc else 0x2096f1) ∧
      y.regs = Vector.set x.regs 0 eio ∧ y.ram = x.ram) := by
  apply Cert.bind (m := 5) (SysTransition.service_input entry.1 h.proc)
  rintro y ⟨pc,regs,ram⟩
  rw [ite_eq_left entry.2] at pc
  have call : NetCall y := by
    rcases h with ⟨a,b,c,d⟩
    constructor <;> first | rw [regs]; assumption | rw [ram]; assumption
  apply Cert.weaken (rxCheckBody pc call)
  simp only [regs,ram]
  exact fun _ h => h

structure RxReady (x y : View) : Prop where
  pc : y.pc = 0x209702
  sp : y.regs[4] = 0x123fed0
  bp : y.regs[5] = 0x123ff10
  keep : KeepsRegs [0,4,5] x.regs y.regs
  ram : y.ram = rxStack x 0x123fed0
  saved : RxSaved x.regs 0x123fed0 0x200cae y.ram
  frame : Frame (fun p => ¬ Window 0x123fed0 72 p) x.ram y.ram

theorem rxBegin (pc : RxEntry x) (h : NetCall x) (up : memLoad x.ram 0x62a9d8 32 ≠ 0) :
    Cert 15 x (RxReady x) := by
  apply Cert.bind (m := 8) (rxCheck pc h)
  rintro y ⟨ip,regs,mem⟩
  rw [ite_eq_right up] at ip
  have sp : y.regs[4] = 0x123ff18 := by simp [regs,h.sp]
  have fetch : memLoad y.ram 0x123ff18 64 = 0x200cae := by rw [mem,h.fetch]
  apply Cert.weaken (rxEnter (a := 0x123fed0) (ret := 0x200cae) ip sp rxArea fetch)
  intro z p
  have ram : z.ram = rxStack x 0x123fed0 := by simp [p.ram,rxStack,mem,regs]
  refine ⟨p.pc,p.sp,p.bp,?_,ram,?_,?_⟩
  · intro j hj keep
    simp at keep
    rw [p.keep j hj (by simp [keep.2.1,keep.2.2])]
    simp [regs,Ne.symm keep.1]
  · rw [ram]
    exact rxSaved rxArea h.fetch
  · rw [ram]
    exact rxFrame x rxArea

end Kernel.Proofs.Direct.SlotModel.DwordCompare
