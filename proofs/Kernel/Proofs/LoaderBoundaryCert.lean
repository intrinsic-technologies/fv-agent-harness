import Kernel.Proofs.LoaderBoundary
import Kernel.Proofs.HighCert

namespace Kernel.Proofs.Direct.LoaderBoundary
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

def Allowed : Write → Prop
  | .none => True
  | .store (n := n) a _ => Inside Workspace a (n/8)

variable {d : Write} {p : Addr} {b : UInt8} {x y z : View} {op : Form}
  {pc : Addr} {Q R : View → Prop} {n k : Nat} {s : BusCpu}

theorem Allowed.ofDirect (h : d.allowed) : Allowed d := by
  cases d with
  | none => exact h
  | @store n a v =>
    change Inside Direct.Workspace a (n/8) at h
    exact h.mono fun _ => Or.inl

theorem Allowed.keep (h : Allowed d) (m : Ram) :
    Frame (fun p => ¬ Workspace p) m (d.ram m) := by
  cases d with
  | none => exact .refl _
  | @store n a v =>
    change Inside Workspace a (n/8) at h
    exact fun q hq => memStore_getElem?_of_ne m a v q (fun i hi he => hq (he ▸ h.byte i hi))

theorem Allowed.log (h : Allowed d) (m : Uart.Bus) :
    (d.bus m).storesRev = d.journal.reverse ++ m.storesRev ∧
    (d.bus m).writesRev = m.writesRev := by
  cases d with
  | none => exact ⟨rfl,rfl⟩
  | @store n a v =>
    change Inside Workspace a (n/8) at h
    exact BusMemory.exact_log _ _ _ h.1

theorem Allowed.dest (h : Allowed d) (hx : (p,b) ∈ d.journal) : Workspace p := by
  cases d with
  | none => cases hx
  | @store n a v =>
    change Inside Workspace a (n/8) at h
    obtain ⟨i,hi,rfl,_⟩ := (BusMemory.entry_iff a p v b).mp hx
    exact h.byte i hi

structure CpuInput [Bindings] (s : BusCpu) : Prop where
  armed : IRQ.Armed s
  code : CodeImage s.external.ram
  present : Present s.external.ram

theorem CpuInput.direct [Bindings] (h : CpuInput s) : Direct.CpuInput s :=
  ⟨h.armed,h.code,h.present.direct⟩

theorem CpuInput.readable [Bindings] {a n} (h : CpuInput s) (ha : Inside Inputs a n) :
    DataReadable s a n :=
  ⟨ha.1,ha.2.1,fun i hi => h.present _ (ha.byte i hi)⟩

theorem CpuInput.writable [Bindings] {a n} (h : CpuInput s) (ha : Inside Workspace a n) :
    DataWritable s a n :=
  ⟨ha.1,⟨ha.2.1,fun i hi => h.direct.present _ (Workspace.input (ha.byte i hi))⟩,
    ha.apart fun _ => Workspace.tables⟩

def Verified (op : Form) : Prop :=
  ∀ [inst : Bindings] (tick : Addr), ReadsTime inst tick →
    ∀ (s : BusCpu), CpuInput s → s.VMX_Operation_Mode = .Outside_VMX_Operation →
    Encoded s.RIP op.bytes → op.guard (project s) →
    let d := op.eval (project s) (sampleAt s op.bytes.length tick)
    Allowed d.write ∧ ∃ t : BusCpu, X86.Machine.step s = some (.next t) ∧
      residue t = op.book (eraseBus s) ∧ Realizes s t d

structure Matches (x y : View) : Prop where
  pc : y.pc = x.pc
  regs : y.regs = x.regs
  flags : y.flags = x.flags
  mem : Frame Inputs x.ram y.ram

theorem Matches.refl (x : View) : Matches x x := ⟨rfl,rfl,rfl,Frame.refl _⟩

theorem Matches.direct (h : Matches x y) : Direct.Matches x y :=
  ⟨h.pc,h.regs,h.flags,h.mem.mono fun _ => Or.inl⟩

theorem Matches.trans (h : Matches x y) (g : Matches y z) : Matches x z :=
  ⟨g.pc.trans h.pc,g.regs.trans h.regs,g.flags.trans h.flags,h.mem.trans g.mem⟩

theorem Matches.apply (h : Matches x y) (d : Effect) :
    Matches (d.apply x) (d.apply y) := by
  refine ⟨rfl,rfl,rfl,?_⟩
  change Frame Inputs (d.write.ram x.ram) (d.write.ram y.ram)
  cases d.write with
  | none => exact h.mem
  | store a v => exact h.mem.storeBoth a v

def Local (op : Form) : Prop :=
  ∀ {x y}, Matches x y → op.guard x → op.guard y ∧ ∀ sample, op.eval y sample = op.eval x sample

structure Site (pc : Addr) (op : Form) : Prop where
  checked : Verified op
  stable : Local op
  bytes : Encoded pc op.bytes
  trace : BootPair.TraceStable op

theorem Site.ofDirect (site : Direct.Site pc op) : Site pc op := by
  refine ⟨?_,fun {_ _} mt => site.stable mt.direct,site.bytes,site.trace⟩
  intro inst tick time s cpu vmx bytes guard
  obtain ⟨allowed,step⟩ := site.checked tick time s cpu.direct vmx bytes guard
  exact ⟨.ofDirect allowed,step⟩

inductive Cert : Nat → View → (View → Prop) → Prop
  | done {x : View} {Q : View → Prop} : Q x → Cert 0 x Q
  | issue {n : Nat} {x : View} {Q : View → Prop} {pc : Addr} {op : Form} : Site pc op → x.pc = pc → op.guard x →
      (∀ sample, Cert n ((op.eval x sample).apply x) Q) → Cert (n+1) x Q

theorem Cert.ofDirect (h : Direct.Cert n x Q) : Cert n x Q := by
  induction h with
  | done p => exact .done p
  | issue site ip g _ ih => exact .issue (.ofDirect site) ip g ih

theorem Cert.bind (h : Cert n x Q) (next : ∀ y, Q y → Cert k y R) : Cert (n+k) x R := by
  induction h with
  | done h => rw [Nat.zero_add]; exact next _ h
  | issue site ip g _ ih =>
    rw [Nat.succ_add]
    exact .issue site ip g fun sample => ih sample next

theorem Cert.weaken (h : Cert n x Q) (f : ∀ y, Q y → R y) : Cert n x R :=
  h.bind (k := 0) fun y hy => .done (f y hy)

theorem Cert.atPc (eq : x.pc = pc) (p : Cert n ⟨pc,x.regs,x.flags,x.ram⟩ Q) :
    Cert n x Q := by
  rw [← eq] at p
  exact p

end Kernel.Proofs.Direct.LoaderBoundary
