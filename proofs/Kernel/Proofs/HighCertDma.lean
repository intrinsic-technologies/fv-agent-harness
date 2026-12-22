import Kernel.Proofs.HighCert
import Kernel.Proofs.FlowCertDma

namespace Kernel.Proofs.Direct.HighCert
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

def Journal (J : Addr → UInt8 → Prop) (d : Write) : Prop :=
  ∀ p v, (p,v) ∈ d.journal → ¬ Workspace p → J p v

def Recorded (J : Addr → UInt8 → Prop) (x : View) (op : Form) : Prop :=
  ∀ sample, Journal J (op.eval x sample).write

inductive Origin (D : Addr → Prop) (J : Addr → UInt8 → Prop)
    (x : View) (pc : Addr) (op : Form) : Prop
  | direct : Direct.Site pc op → Origin D J x pc op
  | memory : Site D pc op → Recorded J x op → Origin D J x pc op
  | dma : FlowCert.DmaSite pc op → Recorded J x op → Origin D J x pc op

inductive DmaTrack (D : Addr → Prop) (J : Addr → UInt8 → Prop) :
    Nat → View → (View → Prop) → Prop
  | done {x Q} : Q x → DmaTrack D J 0 x Q
  | step {n x Q pc op} : Origin D J x pc op → x.pc = pc → op.guard x →
      (∀ sample, DmaTrack D J n ((op.eval x sample).apply x) Q) → DmaTrack D J (n+1) x Q

variable {D : Addr → Prop} {J : Addr → UInt8 → Prop} {n k : Nat} {x y : View}
variable {Q R : View → Prop} {pc : Addr} {op : Form} {m : Ram} {d : Write}

theorem Allowed.direct (h : d.allowed) (back : Present m) : Allowed m d := by
  cases d with
  | none => trivial
  | @store n a v =>
    change Inside Workspace a (n/8) at h
    exact ⟨a,.inr ⟨rfl,h.mono (fun _ hp => .inl hp)⟩,
      fun i hi => back _ (.inl (h.byte i hi))⟩

theorem Allowed.dma (h : FlowCert.DmaWrite d) (back : FlowCert.DmaBacked m) : Allowed m d := by
  cases d with
  | none => contradiction
  | @store n a v =>
    change Inside FlowCert.Dma a (n/8) at h
    exact ⟨a,.inr ⟨rfl,h.mono (fun _ hp => .inr hp.bounds)⟩,
      fun i hi => back _ (h.byte i hi)⟩

theorem Origin.bytes (h : Origin D J x pc op) : Encoded pc op.bytes := by
  cases h with
  | direct s => exact s.bytes
  | memory s _ => exact s.bytes
  | dma s _ => exact s.bytes

theorem Origin.trace (h : Origin D J x pc op) : BootPair.TraceStable op := by
  cases h with
  | direct s => exact s.trace
  | memory s _ => exact s.trace
  | dma s _ => exact s.trace

theorem Origin.stable (h : Origin D J x pc op) : Local D op := by
  cases h with
  | direct s => exact fun hx => s.stable hx.direct
  | memory s _ => exact s.stable
  | dma s _ => exact fun hx => s.stable hx.direct

theorem Origin.checked [inst : Bindings] (site : Origin D J x pc op)
    (tick : Addr) (time : ReadsTime inst tick) (s : BusCpu) (h : Input s)
    (back : FlowCert.DmaBacked s.external.ram)
    (vmx : s.VMX_Operation_Mode = .Outside_VMX_Operation)
    (ip : x.pc = pc) (same : Matches D x (project s)) (g : op.guard x) :
    let eff := op.eval x (sampleAt s op.bytes.length tick)
    Allowed s.external.ram eff.write ∧ Journal J eff.write ∧
      ∃ t : BusCpu, X86.Machine.step s = some (.next t) ∧
      residue t = op.book (eraseBus s) ∧ Realizes s t eff := by
  have loc : s.RIP = pc := same.pc.trans ip
  have code : Encoded s.RIP op.bytes := loc.symm ▸ site.bytes
  obtain ⟨guard,eq⟩ := site.stable same g
  cases site with
  | direct site =>
    have raw := site.checked tick time s h.toCpuInput vmx code guard
    rw [eq] at raw
    exact ⟨.direct raw.1 h.present,fun _ _ e ne => (ne (Write.dest raw.1 e)).elim,raw.2⟩
  | memory site log =>
    have raw := site.checked tick time s h vmx code guard
    rw [eq] at raw
    exact ⟨raw.1,log _,raw.2⟩
  | dma site log =>
    have raw := site.checked s h.toCpuInput back code guard (sampleAt s op.bytes.length tick)
    rw [eq] at raw
    exact ⟨.dma raw.1 back,log _,raw.2⟩

namespace DmaTrack

theorem issue (site : Direct.Site pc op) (ip : x.pc = pc) (g : op.guard x)
    (next : ∀ sample, DmaTrack D J n ((op.eval x sample).apply x) Q) :
    DmaTrack D J (n+1) x Q := .step (.direct site) ip g next

theorem memory (site : Site D pc op) (ip : x.pc = pc) (g : op.guard x)
    (log : ∀ sample p v, (p,v) ∈ (op.eval x sample).write.journal → ¬ Workspace p → J p v)
    (next : ∀ sample, DmaTrack D J n ((op.eval x sample).apply x) Q) :
    DmaTrack D J (n+1) x Q := .step (.memory site log) ip g next

theorem dma (site : FlowCert.DmaSite pc op) (ip : x.pc = pc) (g : op.guard x)
    (log : ∀ sample p v, (p,v) ∈ (op.eval x sample).write.journal → ¬ Workspace p → J p v)
    (next : ∀ sample, DmaTrack D J n ((op.eval x sample).apply x) Q) :
    DmaTrack D J (n+1) x Q := .step (.dma site log) ip g next

theorem ofTrack (h : Track D J n x Q) : DmaTrack D J n x Q := by
  induction h with
  | done p => exact .done p
  | issue s eq g _ ih => exact .issue s eq g ih
  | memory s eq g log _ ih => exact .memory s eq g log ih

theorem ofDirect (h : Direct.Cert n x Q) : DmaTrack D J n x Q := .ofTrack (.ofDirect h)

theorem bind (h : DmaTrack D J n x Q) (next : ∀ y, Q y → DmaTrack D J k y R) :
    DmaTrack D J (n+k) x R := by
  induction h with
  | done h => rw [Nat.zero_add]; exact next _ h
  | step s eq g _ ih =>
    rw [Nat.succ_add]
    exact .step s eq g fun sample => ih sample next

theorem weaken (h : DmaTrack D J n x Q) (f : ∀ y, Q y → R y) : DmaTrack D J n x R :=
  h.bind (k := 0) fun y hy => .done (f y hy)

theorem iterate {cost limit : Nat} (I : Nat → View → Prop)
    (body : ∀ {i x}, i < limit → I i x → DmaTrack D J cost x (I (i+1)))
    {i x} (left : Nat) (count : i + left = limit) (h : I i x) :
    DmaTrack D J (cost * left) x (I limit) := by
  induction left generalizing i x with
  | zero =>
    have eq : i = limit := by omega
    exact .done (eq ▸ h)
  | succ k ih =>
    rw [Nat.mul_succ,Nat.add_comm]
    exact (body (by omega) h).bind fun _ next => ih (by omega) next

theorem atPc (eq : x.pc = pc) (p : DmaTrack D J n ⟨pc,x.regs,x.flags,x.ram⟩ Q) :
    DmaTrack D J n x Q := by
  rw [← eq] at p
  exact p

end DmaTrack

end Kernel.Proofs.Direct.HighCert
