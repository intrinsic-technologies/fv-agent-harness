import Kernel.Proofs.DirectBytes
import Kernel.Proofs.BusMemoryHigh
import Kernel.Proofs.PrepPlan

namespace Kernel.Proofs.Direct.PrepCert
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.GrubBoot
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def project (s : X86.State Ram) : View := ⟨s.RIP,s.GPR,s.RFLAGS,s.external⟩

def Scratch (p : Addr) : Prop := 0x1208fd8 ≤ p.toNat ∧ p.toNat < 0x1209000

def Protected (p : Addr) : Prop :=
  imm p ∨ BootPT.used p ∨ (0x1200000 ≤ p.toNat ∧ p.toNat < 0x1204069)

def Read (m : Ram) (a : Addr) (n : Nat) : Prop :=
  a.toNat+n ≤ 2^30 ∧ (4096 ≤ a.toNat ∧ (a.toNat+n ≤ 0xa0000 ∨ 0x100000 ≤ a.toNat)) ∧
    (∀ i, i < n → (peek m (a + BitVec.ofNat 64 i)).isSome) ∧ Apart Scratch a n

def Store (m : Ram) (a : Addr) (n : Nat) : Prop := Read m a n ∧ Apart Protected a n

def Allowed : Write → Prop
  | .none => True
  | .store (n := n) a _ => Apart Protected a (n/8) ∧ Apart Scratch a (n/8)

def Permit (w : InitialWorld) (l : Loader) : Write → Prop
  | .none => True
  | .store (n := n) a v =>
    ∀ p : Addr, a.toNat ≤ p.toNat → p.toNat < a.toNat + n/8 →
      DeclaredMemory Kernel.Spec.PinnedKernel.pinnedKernel w p ∨ (ScrubSourceByte w l p ∧ v = 0)

variable {x y z : View} {m r : Ram} {a : Addr} {n k : Nat} {w : InitialWorld} {l : Loader}

theorem Read.byte (h : Read m a n) (i : Nat) (hi : i < n) :
    ¬ Scratch (a + BitVec.ofNat 64 i) :=
  (h.2.2.2.sub i 1 (by decide) hi).not_mem (by decide)

theorem Read.frame (h : Read m a n) (fr : Frame (fun p => ¬ Scratch p) m r) :
    Read r a n := by
  refine ⟨h.1,h.2.1,fun i hi => ?_,h.2.2.2⟩
  rw [fr _ (h.byte i hi)]
  exact h.2.2.1 i hi

theorem Read.load (h : Read m a (n/8)) (fr : Frame (fun p => ¬ Scratch p) m r) :
    memLoad r a n = memLoad m a n := by
  apply memLoad_congr
  intro i hi
  exact congrArg (fun b => b.getD 0) (fr _ (h.byte i hi))

theorem Store.frame (h : Store m a n) (fr : Frame (fun p => ¬ Scratch p) m r) :
    Store r a n := ⟨h.1.frame fr,h.2⟩

structure Matches (x y : View) : Prop where
  pc : y.pc = x.pc
  regs : y.regs = x.regs
  flags : y.flags = x.flags
  mem : Frame (fun p => ¬ Scratch p) x.ram y.ram

theorem Matches.refl (x : View) : Matches x x := ⟨rfl,rfl,rfl,Frame.refl _⟩

theorem Matches.trans (h : Matches x y) (g : Matches y z) : Matches x z :=
  ⟨g.pc.trans h.pc,g.regs.trans h.regs,g.flags.trans h.flags,h.mem.trans g.mem⟩

theorem Matches.apply (h : Matches x y) (d : Effect) : Matches (d.apply x) (d.apply y) := by
  refine ⟨rfl,rfl,rfl,?_⟩
  change Frame (fun p => ¬ Scratch p) (d.write.ram x.ram) (d.write.ram y.ram)
  cases d.write with
  | none => exact h.mem
  | store a v => exact h.mem.storeBoth a v

def Local (op : Form) : Prop :=
  ∀ {x y}, Matches x y → op.guard x → op.guard y ∧ ∀ sample, op.eval y sample = op.eval x sample

theorem Form.local_of_mem {op : Form} (h : ∀ (x : View) (m : Ram),
    Frame (fun p => ¬ Scratch p) x.ram m → op.guard x →
    op.guard {x with ram := m} ∧ ∀ sample, op.eval {x with ram := m} sample = op.eval x sample) :
    Local op := by
  intro x y eq g
  have ey : y = {x with ram := y.ram} := by
    cases x
    cases y
    obtain ⟨rfl,rfl,rfl,_⟩ := eq
    rfl
  rw [ey]
  exact h x _ eq.mem g

def HighMov [Bindings] [mm : MemoryModel Ram] (s : X86.State Ram) : Prop :=
  ∀ (pre : List UInt8), (∀ p ∈ pre, ScanPrefix p) → pre.length ≤ 8 →
    (scanContext s.DS (PrefixSegments.ofState s) pre).address_size = 64 →
    (scanContext s.DS (PrefixSegments.ofState s) pre).rex2_prefix_present = false →
    (scanContext s.DS (PrefixSegments.ofState s) pre).lock_prefix_present = false →
    ∀ (reg : BitVec 3) (am : AddrMode), am.Valid →
    SegAddrContext (scanContext s.DS (PrefixSegments.ofState s) pre) am →
    ((scanContext s.DS (PrefixSegments.ofState s) pre).rex_prefix_present = true ∨
      (gprNumber (scanContext s.DS (PrefixSegments.ofState s) pre).rex_r4
        (scanContext s.DS (PrefixSegments.ofState s) pre).rex_r3 reg).toNat < 4) →
    BytesAt s s.RIP (pre ++ 0x88 :: am.modrm reg :: am.tail) →
    s.RIP.toNat + (pre.length + 2 + am.tail.length) ≤ mm.limit →
    ∀ {p : Addr}, BusMemory.High (segAddr (scanContext s.DS (PrefixSegments.ofState s) pre)
      (am.addrAt s (pre.length + 2 + am.tail.length))) p 1 →
    (∀ i, i < 1 → (peek s.external (p + BitVec.ofNat 64 i)).isSome) →
    let ctx := scanContext s.DS (PrefixSegments.ofState s) pre
    let src : Operand 8 := .reg (gprNumber ctx.rex_r4 ctx.rex_r3 reg)
    X86.Machine.step s = some (.next (afterStep s (pre.length + 2 + am.tail.length) fun t =>
      writeResult (dataAccess t "store") (.mem p : Operand 8) (movSpec (src.read s))
        (BitVec.add s.RIP (BitVec.ofNat 64 (pre.length + 2 + am.tail.length)))))

structure CpuInput [Bindings] [mm : MemoryModel Ram] [DataModel Ram] (s : X86.State Ram) : Prop where
  armed : IRQ.Armed s
  code : CodeImage s.external
  encodedAt : ∀ {bs}, Encoded s.RIP bs → BytesAt s s.RIP bs
  limit : mm.limit = 2^30
  readable : ∀ {a n}, Read s.external a n → DataReadable s a n
  writable : ∀ {a n}, Store s.external a n → DataWritable s a n
  high : HighMov s

theorem CpuInput.low [Bindings] [mm : MemoryModel Ram] [DataModel Ram] {s : X86.State Ram}
    (h : CpuInput s) {bs} (hc : Encoded s.RIP bs) : s.RIP.toNat + bs.length ≤ mm.limit := by
  rw [h.limit]
  exact Nat.le_trans hc.2.1 (by decide)

theorem CpuInput.bounded [Bindings] [mm : MemoryModel Ram] [DataModel Ram] {s : X86.State Ram}
    (h : CpuInput s) {i : Nat} (hi : i < 2^30) : i < mm.limit := by
  rw [h.limit]
  exact hi

def erase (s : X86.State Ram) : X86.State Unit := {s with external := ()}

structure Realizes (s t : X86.State Ram) (d : Effect) : Prop where
  fixed : fixedPart t = fixedPart s
  pc : t.RIP = d.pc
  regs : t.GPR = d.regs
  flags : t.RFLAGS = d.flags
  ram : t.external = d.write.ram s.external
  port : NoPort s.traceEventsRev t.traceEventsRev

def sampleAt (s : X86.State Ram) (n : Nat) (tick : Addr) : Sample :=
  ⟨oracleSkip s.oracle (464 * (n + 1)),tick⟩

def Verified (op : Form) : Prop :=
  ∀ [Bindings] [MemoryModel Ram] [DataModel Ram] [StackModel Ram] (tick : Addr)
    (s : X86.State Ram), CpuInput s → s.VMX_Operation_Mode = .Outside_VMX_Operation →
    Encoded s.RIP op.bytes → op.guard (project s) →
    let d := op.eval (project s) (sampleAt s op.bytes.length tick)
    Allowed d.write ∧ ∃ t : X86.State Ram, X86.Machine.step s = some (.next t) ∧
      residue t = op.book (erase s) ∧ Realizes s t d

structure Site (pc : Addr) (op : Form) : Prop where
  checked : Verified op
  stable : Local op
  bytes : Encoded pc op.bytes
  running : pc ≠ 0x208000 ∧ pc ≠ 0x2074a0
  book : ∃ n use f, op.book = record n use f
  upper : ∀ (x : View) (sample : Sample) (i : Fin 32), 16 ≤ i.val →
    (op.eval x sample).regs[i] = x.regs[i]
  df : ∀ (x : View) (sample : Sample), dfBit (op.eval x sample).flags = dfBit x.flags

macro "prep_df" : tactic => `(tactic|
  (intro x sample
   first | rfl | exact dfBit_store _ x.flags))

theorem upper_set {i j : Fin 32} {regs orig : Runtime.Array 32 Addr} {v : Addr}
    (hi : 16 ≤ i.val) (hj : j.val < 16) (eq : regs[i] = orig[i]) :
    (Vector.set regs j v)[i] = orig[i] := by
  have ne : j.val ≠ i.val := by omega
  simpa [Vector.getElem_set,ne] using eq

macro "prep_upper" : tactic => `(tactic|
  (intro x sample i hi
   repeat first | rfl | (refine upper_set hi ?_ ?_
                         · decide)))

inductive Cert (w : InitialWorld) (l : Loader) : Nat → View → (View → Prop) → Prop
  | done {x Q} : Q x → Cert w l 0 x Q
  | step {n x Q pc op} : Site pc op → x.pc = pc → op.guard x →
      (∀ sample, inText (op.eval x sample).pc ∧ Permit w l (op.eval x sample).write) →
      (∀ sample, Cert w l n ((op.eval x sample).apply x) Q) → Cert w l (n+1) x Q

variable {Q R : View → Prop}

theorem Cert.issue {pc : Addr} {op : Form} (site : Site pc op) (hx : x.pc = pc) (g : op.guard x)
    (cont : ∀ sample, inText (op.eval x sample).pc ∧ Permit w l (op.eval x sample).write ∧
      Cert w l n ((op.eval x sample).apply x) Q) : Cert w l (n+1) x Q :=
  .step site hx g (fun s => ⟨(cont s).1,(cont s).2.1⟩) (fun s => (cont s).2.2)

theorem Cert.bind (h : Cert w l n x Q) (next : ∀ y, Q y → Cert w l k y R) :
    Cert w l (n+k) x R := by
  induction h with
  | done h => rw [Nat.zero_add]; exact next _ h
  | step site hx g valid _ ih =>
    rw [Nat.succ_add]
    exact .step site hx g valid fun sample => ih sample next

theorem Cert.weaken (h : Cert w l n x Q) (f : ∀ y, Q y → R y) : Cert w l n x R :=
  h.bind (k := 0) fun y hy => .done (f y hy)

end Kernel.Proofs.Direct.PrepCert
