import Kernel.Proofs.UserCopyDispatchBody

namespace Kernel.Proofs.Direct.CopyGuard.Dispatch
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open Direct.LoaderBoundary (AvoidCert Avoids)
open SlotModel.SysTransition
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {i : Fin 16} {x : View} {ret : Addr} {n k : Nat} {Q R : View → Prop}

def First (pc : Addr) (op : Form) : Prop :=
  pc = 0x208280 ∧ op = SlotModel.Form.push 0x55

def Begins (n : Nat) (x : View) (Q : View → Prop) : Prop :=
  ∃ m, n = 1+m ∧ ∃ F : View → Prop,
    AvoidCert Protected First 1 x F ∧ ∀ y, F y → Proof m y Q

theorem Begins.bind (h : Begins n x Q) (next : ∀ y, Q y → Proof k y R) :
    Begins (n+k) x R := by
  obtain ⟨m,rfl,F,one,tail⟩ := h
  exact ⟨m+k,Nat.add_assoc _ _ _,F,one,fun y hy => (tail y hy).bind next⟩

theorem Begins.weaken (h : Begins n x Q) (f : ∀ y, Q y → R y) : Begins n x R :=
  h.bind (k := 0) fun y hy => .done (f y hy)

theorem Begins.atPc {pc : Addr} (eq : x.pc = pc)
    (h : Begins n ⟨pc,x.regs,x.flags,x.ram⟩ Q) : Begins n x Q := by
  rw [← eq] at h
  exact h

theorem Begins.issue {pc : Addr} {op : Form} (site : First pc op) (ip : x.pc = pc)
    (guard : op.guard x) (safe : ∀ q, Avoids Protected (op.eval x q).write.journal)
    (tail : ∀ q, Proof n ((op.eval x q).apply x) Q) : Begins (n+1) x Q := by
  refine ⟨n,Nat.add_comm _ _,fun y => ∃ q, y = (op.eval x q).apply x,?_,?_⟩
  · exact .issue site ip guard safe (fun q => .done ⟨q,rfl⟩)
  rintro y ⟨q,rfl⟩
  exact tail q

theorem prologue (h : Caller i ret x) : Begins 6 x (Checked x) := by
  apply Begins.atPc h.pc
  refine Begins.issue (pc := 0x208280) (op := SlotModel.Form.push 0x55)
    ⟨rfl,rfl⟩ rfl ?_ (fun _ => ?_) fun _ => ?_
  · exact h.stack
  · exact pushLog h _
  slot_avoid_step (BodySite.mk ip208281 rfl sameMx) with []
  slot_avoid_step (BodySite.mk ip208284 rfl sameMx) with []
  · exact h.field (off := 0x270) (by decide)
  slot_avoid_step (BodySite.mk ip20828b rfl sameMx) with []
  refine AvoidCert.weaken (number_check (number x) ?_ ?_) ?_
  · rfl
  · simpa [number,pushed,bump] using h.read (off := 0x270) (by decide)
  rintro y ⟨pc,regs,ram⟩
  refine ⟨pc,?_,?_,?_,?_,?_,ram⟩
  · rw [regs]
    simpa [number,pushed,bump] using h.read (off := 0x270) (by decide)
  · simp [regs]
  · simp [regs]
  · simp [regs]
  · intro j hj keep
    simp at keep
    simp [regs,Ne.symm keep.1,Ne.symm keep.2.1,Ne.symm keep.2.2.1,Ne.symm keep.2.2.2]

theorem select {dst : Addr} {cost : Nat} (call : Caller i ret x) (valid : (number x).toNat < 37)
    (route : Route 0x2082af dst (number x) cost) :
    Begins (9+cost) x (Selected dst x) := by
  have args : Begins 9 x (Selected 0x2082af x) :=
    (prologue call).bind (k := 3) fun _ h => load_arguments call h valid
  exact args.bind fun _ h => Selected.travel h route

theorem select_raw (call : Caller i ret x) (nr : number x = 34 ∨ number x = 35) :
    Begins 19 x (Selected 0x20848e x) := by
  apply select (cost := 10) call
  · rcases nr with a|a <;> rw [a] <;> decide
  · rcases nr with a|a
    · rw [a]; exact routeNetTx
    · rw [a]; exact routeNetRx

end Kernel.Proofs.Direct.CopyGuard.Dispatch
