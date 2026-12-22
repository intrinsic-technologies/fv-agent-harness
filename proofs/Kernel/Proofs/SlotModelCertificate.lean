import Kernel.Proofs.SlotModelData
import Kernel.Proofs.SlotModelReuse
import Kernel.Proofs.ScheduleRunSwitch
import Kernel.Proofs.SlotModelWrites

namespace Kernel.Proofs.Direct.SlotModel
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware Kernel.Proofs.Direct.Schedule.SlotMem LeafMem
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

export Kernel.Proofs.Direct (Inputs Present Matches Local)
abbrev CpuInput [Bindings] (s : BusCpu) := Schedule.Input s

theorem CpuInput.readable [Bindings] {s : BusCpu} {a n} (h : CpuInput s)
    (ha : Inside Inputs a n) : DataReadable s a n :=
  ⟨ha.1,ha.2.1,fun i hi => h.present _ (ha.byte i hi)⟩

theorem CpuInput.writable [Bindings] {s : BusCpu} {a n} (h : CpuInput s)
    (ha : Inside Workspace a n) : DataWritable s a n :=
  ⟨ha.1,⟨ha.2.1,fun i hi => h.present _ (Workspace.input (ha.byte i hi))⟩,
    ha.apart fun _ => Workspace.tables⟩

theorem encodedAt [Bindings] {s : BusCpu} (h : CpuInput s) {bytes}
    (hc : Encoded s.RIP bytes) : BytesAt s s.RIP bytes :=
  hc.fetch h.code

def Verified (op : Form) : Prop :=
  ∀ [inst : Bindings] (tick : Addr), ReadsTime inst tick →
    ∀ (s : BusCpu), CpuInput s → s.VMX_Operation_Mode = .Outside_VMX_Operation →
    Encoded s.RIP op.bytes → op.guard (project s) →
    let d := op.eval (project s) (sampleAt s op.bytes.length tick)
    Allowed d.write ∧ ∃ t : BusCpu, X86.Machine.step s = some (.next t) ∧
      residue t = op.book (eraseBus s) ∧ Realizes s t d

structure Site (pc : Addr) (op : Form) : Prop where
  checked : Verified op
  stable : Local op
  bytes : Encoded pc op.bytes
  trace : BootPair.TraceStable op

inductive Cert : Nat → View → (View → Prop) → Prop
  | done {x Q} : Q x → Cert 0 x Q
  | issue {n x Q pc op} : Site pc op → x.pc = pc → op.guard x →
      (∀ sample, Cert n ((op.eval x sample).apply x) Q) → Cert (n+1) x Q

variable {x : View} {Q R : View → Prop} {n m : Nat}

theorem Cert.bind (h : Cert n x Q) (next : ∀ y, Q y → Cert m y R) : Cert (n+m) x R := by
  induction h with
  | done h => rw [Nat.zero_add]; exact next _ h
  | @issue n x Q pc op site hx g cont ih =>
    rw [Nat.succ_add]
    exact .issue site hx g fun sample => ih sample next

theorem Cert.weaken (h : Cert n x Q) (f : ∀ y, Q y → R y) : Cert n x R :=
  h.bind (m := 0) fun y hy => .done (f y hy)

end Kernel.Proofs.Direct.SlotModel
