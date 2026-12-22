import Kernel.Proofs.SlotModelTrapRule
import Kernel.Proofs.UserRunBacking
import Kernel.Proofs.SlotModelContext

namespace Kernel.Proofs.Direct.SlotModel.Trap
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Runtime.Syntax X86.Machine.Hardware Kernel.Proofs.Direct.Schedule.SlotMem
  Kernel.Proofs.Direct.SlotModel.LeafMem
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1700000

def Ist (p : Addr) := 0x121ffd0 ≤ p.toNat ∧ p.toNat < 0x1220000
def Workspace (p : Addr) := SlotModel.Workspace p ∨ Ist p
def Inputs (p : Addr) := Direct.Inputs p ∨ Ist p
def Present (m : Ram) := ∀ p, Inputs p → (peek m p).isSome
def Support (p : Addr) := imm p ∨ BootPT.area p ∨ Inputs p

theorem Ist.trap {p : Addr} (h : Ist p) : TrapFrameBytes Kernel.Spec.Layout.c6iMetalLayout p := .inr h

theorem Workspace.input {p : Addr} (h : Workspace p) : Inputs p :=
  h.imp_left SlotModel.Workspace.input

theorem Workspace.tables {p : Addr} (h : Protected p) : ¬ Workspace p := by
  rintro (reg | ist)
  · exact SlotModel.Workspace.tables h reg
  have := h.1
  unfold Ist at ist
  unfold BootPT.area at this
  omega

theorem Support.workspace {p : Addr} (h : Workspace p) : Support p :=
  .inr (.inr h.input)

theorem Present.ofTrap {m : Ram} (h : Direct.Present m) (b : UserRun.TrapBacked m) :
    Present m :=
  fun p hp => hp.elim (h p) fun ist => b p ist.trap

theorem Present.ordinary {m : Ram} (h : Present m) : Direct.Present m :=
  fun p hp => h p (.inl hp)

theorem Present.trap {m : Ram} (h : Present m) : UserRun.TrapBacked m := by
  intro p hp
  rcases hp with sp | db
  · change 0x123ffd0 ≤ p.toNat ∧ p.toNat < 0x1240000 at sp
    exact h p (.inl (.inr (.inl (.inr (by omega)))))
  · exact h p (.inr db)

structure CpuInput [Bindings] (s : BusCpu) : Prop where
  armed : IRQ.Armed s
  code : CodeImage s.external.ram
  present : Present s.external.ram

theorem CpuInput.ordinary [Bindings] {s : BusCpu} (h : CpuInput s) :
    SlotModel.CpuInput s := ⟨h.armed,h.code,h.present.ordinary⟩

def Allowed : Write → Prop
  | .none => True
  | .store (n := n) a _ => Inside Workspace a (n / 8)

theorem Allowed.ofSlot {d : Write} (h : SlotModel.Allowed d) : Allowed d := by
  cases d with
  | none => trivial
  | @store n a v =>
    change Inside SlotModel.Workspace a (n / 8) at h
    exact h.mono fun _ hp => .inl hp

structure Matches (x y : View) : Prop where
  pc : y.pc = x.pc
  regs : y.regs = x.regs
  flags : y.flags = x.flags
  mem : Frame Inputs x.ram y.ram

def Local (op : Form) : Prop :=
  ∀ {x y}, Matches x y → op.guard x → op.guard y ∧ ∀ sample, op.eval y sample = op.eval x sample

theorem Matches.ordinary {x y : View} (h : Matches x y) : Direct.Matches x y :=
  ⟨h.pc,h.regs,h.flags,h.mem.mono fun _ hp => .inl hp⟩

trap_rule Matches.refl
trap_rule Matches.trans
trap_rule Matches.apply
trap_rule Form.local_of_mem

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

theorem Site.ofSlot {pc : Addr} {op : Form} (h : SlotModel.Site pc op) : Site pc op := by
  refine ⟨?_,fun eq g => h.stable eq.ordinary g,h.bytes,h.trace⟩
  intro inst tick time s cpu vmx enc g
  obtain ⟨write,result⟩ := h.checked tick time s cpu.ordinary vmx enc g
  exact ⟨Allowed.ofSlot write,result⟩

theorem Cert.ordinary {pc : Addr} {op : Form} (site : SlotModel.Site pc op)
    (ip : x.pc = pc) (g : op.guard x)
    (next : ∀ sample, Cert n ((op.eval x sample).apply x) Q) : Cert (n+1) x Q :=
  .issue (.ofSlot site) ip g next

theorem Cert.ofSlot (h : SlotModel.Cert n x Q) : Cert n x Q := by
  induction h with
  | done post => exact .done post
  | issue site ip g _ ih => exact .ordinary site ip g ih

theorem Cert.jcc {n : Nat} {Q : View → Prop} {x : View} {pc : Addr} {c : BitVec 4} {d : BitVec 8}
    (site : SlotModel.Site pc (Form.jcc c d)) (dest fall : Addr)
    (hd : pc+2+d.signExtend 64 = dest) (hf : pc+2 = fall) (low : dest.toNat < 2^30)
    (ip : x.pc = pc)
    (cont : Cert n {x with pc := if condHolds c (StatusFlags.ofRFLAGS x.flags) then dest else fall} Q) :
    Cert (n+1) x Q := by
  refine .ordinary site ip ?_ fun _ => ?_
  · change _ → (x.pc + 2 + d.signExtend 64).toNat < 2^30
    rw [ip,hd]; exact fun _ => low
  · change Cert n {x with pc := if condHolds c (StatusFlags.ofRFLAGS x.flags) then
        x.pc + 2 + d.signExtend 64 else x.pc+2} Q
    rw [ip,hd,hf]; exact cont

theorem Cert.jcc32 {n : Nat} {Q : View → Prop} {x : View} {pc : Addr} {c : BitVec 4} {d : BitVec 32}
    (site : SlotModel.Site pc (Form.jcc32 c d)) (dest fall : Addr)
    (hd : pc+6+d.signExtend 64 = dest) (hf : pc+6 = fall) (low : dest.toNat < 2^30)
    (ip : x.pc = pc)
    (cont : Cert n {x with pc := if condHolds c (StatusFlags.ofRFLAGS x.flags) then dest else fall} Q) :
    Cert (n+1) x Q := by
  refine .ordinary site ip ?_ fun _ => ?_
  · change _ → (x.pc + 6 + d.signExtend 64).toNat < 2^30
    rw [ip,hd]; exact fun _ => low
  · change Cert n {x with pc := if condHolds c (StatusFlags.ofRFLAGS x.flags) then
        x.pc + 6 + d.signExtend 64 else x.pc+6} Q
    rw [ip,hd,hf]; exact cont

theorem Cert.jump {n : Nat} {Q : View → Prop} {x : View} {pc : Addr}
    {len : Nat} {bs : List UInt8} {delta : Addr}
    (site : SlotModel.Site pc (Form.jump len bs delta)) (dest : Addr)
    (hd : pc + BitVec.ofNat 64 len + delta = dest) (low : dest.toNat < 2^30)
    (ip : x.pc = pc) (cont : Cert n {x with pc := dest} Q) : Cert (n+1) x Q := by
  refine .ordinary site ip ?_ fun _ => ?_
  · change (x.pc + BitVec.ofNat 64 len + delta).toNat < 2^30
    rw [ip,hd]; exact low
  · change Cert n {x with pc := x.pc + BitVec.ofNat 64 len + delta} Q
    rw [ip,hd]; exact cont

def Segments (b : PlatformState) : Prop :=
  SlotModel.Segments b ∨ (b.cpu.CS = kcs ∧ ∃ old, b.cpu.SS = nullDataSegment old)

end Kernel.Proofs.Direct.SlotModel.Trap
