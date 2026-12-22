import Kernel.Proofs.Instruction

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

structure Matches (x y : View) : Prop where
  pc : y.pc = x.pc
  regs : y.regs = x.regs
  flags : y.flags = x.flags
  mem : Frame Inputs x.ram y.ram

omit [Kernel.Proofs.NetworkConfig] in
theorem Matches.refl (x : View) : Matches x x := ⟨rfl,rfl,rfl,Frame.refl _⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem Matches.trans {x y z : View} (h : Matches x y) (g : Matches y z) : Matches x z :=
  ⟨g.pc.trans h.pc,g.regs.trans h.regs,g.flags.trans h.flags,h.mem.trans g.mem⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem Frame.storeBoth {P : Addr → Prop} {m m' : Ram} (h : Frame P m m') (a : Addr)
    {n : Nat} (v : BitVec n) : Frame P (memStore m a v) (memStore m' a v) := by
  unfold memStore
  generalize List.range (n/8) = is
  induction is generalizing m m' with
  | nil => exact h
  | cons i is ih =>
    apply ih
    intro p hp
    rw [peek_write,peek_write,h p hp]

omit [Kernel.Proofs.NetworkConfig] in
theorem Frame.load {P : Addr → Prop} {m m' : Ram} (h : Frame P m m') {a : Addr}
    {n : Nat} (g : Inside P a (n/8)) : memLoad m' a n = memLoad m a n := by
  apply memLoad_congr
  intro i hi
  exact congrArg (fun b => b.getD 0) (h _ (g.byte i hi))

omit [Kernel.Proofs.NetworkConfig] in
theorem Matches.apply {x y : View} (h : Matches x y) (d : Effect) :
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

inductive Cert : Nat → View → (View → Prop) → Prop
  | done {x Q} : Q x → Cert 0 x Q
  | issue {n x Q pc op} : Site pc op → x.pc = pc → op.guard x →
      (∀ sample, Cert n ((op.eval x sample).apply x) Q) → Cert (n+1) x Q

variable {x y : View} {Q R : View → Prop} {n m i : Nat}
variable {w : InitialWorld} {e : PlatformEnv} {b c : PlatformState} {sig : SignalSchedule}

omit [Kernel.Proofs.NetworkConfig] in
theorem Cert.bind (h : Cert n x Q) (next : ∀ y, Q y → Cert m y R) : Cert (n+m) x R := by
  induction h with
  | done h => rw [Nat.zero_add]; exact next _ h
  | @issue n x Q pc op site hx g cont ih =>
    rw [Nat.succ_add]
    exact .issue site hx g fun sample => ih sample next

omit [Kernel.Proofs.NetworkConfig] in
theorem Cert.weaken (h : Cert n x Q) (f : ∀ y, Q y → R y) : Cert n x R :=
  h.bind (m := 0) fun y hy => .done (f y hy)

def NoNmi (sig : SignalSchedule) (i n : Nat) := ∀ k, i ≤ k → k < i+n → sig k ≠ some .nmi

structure ProofAt (w : InitialWorld) (e : PlatformEnv) (b : PlatformState) : Prop where
  boundary : Boundary w e b
  clear : ¬ Resume.Pending b
  site : ∃ op, Site b.cpu.RIP op ∧ op.guard (view b)

def Ordinary (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun k x y o => o = {} ∧ inText x.cpu.RIP ∧
    ∃ d, Retired w e (raiseSignal (sig k) x) y d ∧ ProofAt w e (raiseSignal (sig k) x)

theorem Ordinary.carry {o} (h : Ordinary w e sig i b c o) : Resume.Carries sig i b c := by
  obtain ⟨_,_,d,r,_⟩ := h
  exact fun hc => r.pending.symm.trans hc

theorem Site.proofAt {op : Form} {pc : Addr} (s : Site pc op) (hb : Boundary w e b)
    (clear : ¬ Resume.Pending (raiseSignal (sig i) b))
    (eq : (view b).pc = pc) (g : op.guard (view b)) :
    ProofAt w e (raiseSignal (sig i) b) := by
  have hx := view_raise (sig i) b
  have ip : (raiseSignal (sig i) b).cpu.RIP = pc := (congrArg View.pc hx).trans eq
  exact ⟨hb.raise _,clear,op,ip.symm ▸ s,hx.symm ▸ g⟩

theorem Site.step {op : Form} {pc : Addr} (s : Site pc op) (hb : Boundary w e b)
    (clear : ¬ Resume.Pending (raiseSignal (sig i) b))
    (eq : (view b).pc = pc) (g : op.guard (view b)) :
    ∃ c sample, Edge e sig i b c {} ∧ Retired w e (raiseSignal (sig i) b) c (op.eval (view b) sample) := by
  have hr := hb.raise (sig i)
  have hx := view_raise (sig i) b
  have iv : (raiseSignal (sig i) b).cpu.RIP = pc := (congrArg View.pc hx).trans eq
  have raw := Verified.issue s.checked hr clear (iv.symm ▸ s.bytes) (hx.symm ▸ g)
  rw [hx] at raw
  obtain ⟨c,hc,rt⟩ := raw.retire hr
  exact ⟨_,_,hc,rt⟩

theorem Cert.execute (h : Cert n x Q) (hb : Boundary w e b) (clear : ¬ Resume.Pending b)
    (hx : view b = x) (ns : NoNmi sig i n) :
    ∃ c, Span e sig (Ordinary w e sig) i b (i+n) c ∧ Boundary w e c ∧
      ¬ Resume.Pending c ∧ Q (view c) := by
  induction h generalizing i b with
  | done h => exact ⟨b,.zero _ _,hb,clear,hx.symm ▸ h⟩
  | @issue n x Q pc op site eq g _ ih =>
    have text : inText b.cpu.RIP := by
      have here : b.cpu.RIP = pc := (congrArg View.pc hx).trans eq
      rw [here]; exact site.bytes.1
    have hn : ¬ Resume.Pending (raiseSignal (sig i) b) := by
      intro hp
      rcases (Resume.pending_raised _ _).mp hp with a|⟨_,a⟩
      · exact ns i (Nat.le_refl _) (by omega) a
      · exact clear a
    obtain ⟨c,sample,edge,rt⟩ := site.step hb hn ((congrArg View.pc hx).trans eq) (hx.symm ▸ g)
    have nc : ¬ Resume.Pending c := fun hp => hn (rt.pending.symm.trans hp)
    have res := rt.result
    rw [view_raise,hx] at res
    obtain ⟨d,sp,hb',nd,post⟩ := ih sample rt.post nc res
      (show NoNmi sig (i+1) n from fun k lo hi => ns k (by omega) (by omega))
    rw [show i+(n+1) = i+1+n by omega]
    have fst : Span e sig (Ordinary w e sig) i b (i+1) c :=
      .snoc (.zero _ _) edge ⟨rfl,text,_,rt,
        site.proofAt hb hn ((congrArg View.pc hx).trans eq) (hx.symm ▸ g)⟩
    exact ⟨_,fst.trans sp,hb',nd,post⟩

end Kernel.Proofs.Direct
